import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s37976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 9002893890470824935436) (lf 57349)) (node (lf 1319055) (lf 112161125695564) (lf 1319055) (lf 1319055)) (node (lf 8634058124478226456770) (lf 819754091852234798) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 1004396186532397094) (lf 7584211023) (lf 7584211023))) (node (node (lf 9740205138888510980100) (lf 3260777) (lf 9002902902068126203924) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 117653515911184) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 8043708256622689763380) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 909834883244310596) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 123158389325840) (lf 945849386410852394) (lf 1812111379)) (node (lf 1405154423445291032) (lf 6862891440528599253016) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332555702301) (lf 9298276015816687157320) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224653501) (lf 9002641686692668473352) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330428900450345598984) (lf 113260637044782) (lf 8707746011679214305340) (lf 10330428900450345598984)) (node (lf 11953940559313576148996) (lf 837755296490569756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008067021611204) (lf 1004411577682149384) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440913) (lf 945830694713180168) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3424585) (lf 1098955282677727244) (lf 1335435)) (node (lf 1319069) (lf 1008926176385433690) (lf 1319069) (lf 1319069)) (node (lf 12249124504285601153036) (lf 1116994970222805038) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679219) (lf 1099000915765919782) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 3277173) (lf 765703199876530214) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 1135006070465789968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672326) (lf 8043708257722201391158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259515448) (lf 1004418178912763974) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 918823944382414872) (lf 7453367409167124955186) (lf 1220629)) (node (lf 138001260109979) (lf 1008889885857529880) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 9298276018015710412876) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 765686707202113544) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 878301994975412276) (lf 7453376426261984362564) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 810733702350274588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 801717705861644300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 8559955859918876213260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 801722101290909716) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1135043456478969976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197523471) (lf 1117010363385823278) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867123) (lf 1004418177570586674) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5167521805) (lf 3473789) (lf 7231925411090868355114) (lf 5167521805)) (node (lf 7852171285) (lf 927851479636181008) (lf 7852171285) (lf 7852171285)) (node (lf 15101255833) (lf 9150512904345811009594) (lf 15101255833) (lf 15101255833)) (node (lf 8255266907) (lf 1098989367538212938) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537345173) (lf 878300893853155356) (lf 1062952873400696888) (lf 10537345173)) (node (lf 8389107741) (lf 7379535382582227583000) (lf 8389107741) (lf 8389107741)) (node (lf 13060808272824844976194) (lf 1117010363386036310) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067569) (lf 882780298319167496) (lf 8658067569) (lf 8658067569))) (node (node (lf 85835946946058649289785356) (lf 963877534855512118) (lf 945864779573641286) (lf 85835946946058649289785356)) (node (lf 13490512069) (lf 8043681221830785957916) (lf 13490512069) (lf 13490512069)) (node (lf 7449960523) (lf 122604942491660) (lf 7449960523) (lf 7449960523)) (node (lf 3162407) (lf 8560054939110678544396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 7453331363877431509012) (lf 10134560903)) (node (lf 892971) (lf 85764994203664) (lf 892971) (lf 892971)) (node (lf 13826097352) (lf 7600896326860307644468) (lf 13826097352) (lf 13826097352)) (node (lf 16712114405) (lf 127550328922168) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239499) (lf 98966985670672) (lf 846770194608521258) (lf 3154239499)) (node (lf 30239992635415) (lf 981902372551442448) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 8043708267617806041160) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558109) (lf 1062977070374420584) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12282175639) (lf 89620667564060) (lf 1062960569982206008) (lf 12282175639)) (node (lf 2105533) (lf 927825093638864920) (lf 2105533) (lf 2105533)) (node (lf 1876069) (lf 122609640030271) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 7305793433487435923464) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228684) (lf 102265521045562) (lf 9003074068540780544074) (lf 846764701413228684)) (node (lf 1646729) (lf 9150512887853136592924) (lf 1646729) (lf 1646729)) (node (lf 68727060930637) (lf 882786897200971796) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309875) (lf 76971988418572) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 9002902897670079692812) (lf 155659)) (node (lf 1826971) (lf 1135019269370642508) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 927840484519739438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 882796792805621798) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490004103) (lf 3178861) (lf 8707773011286746021908) (lf 13490004103)) (node (lf 11289920813158069854226) (lf 136347495284752) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1728661) (lf 8265123228703135580212) (lf 1728661) (lf 1728661)) (node (lf 16577781943) (lf 107758515617860) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 136347495456784) (lf 1098971775352143914) (lf 3422773267)) (node (lf 67623924949035) (lf 8043483061248158040088) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839366271999406604316) (lf 8265105227498765598796) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153060609606975676) (lf 7231790284410349322248) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88520954912905) (lf 119857706909742) (lf 909830484996472892) (lf 88520954912905)) (node (lf 15369609413) (lf 981870486713909276) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 1004418174752014344) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 1062924286098636808) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 6936723450620822208532) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1135026963804553306) (lf 1368227) (lf 1368227)) (node (lf 13758980237) (lf 1008916274136809518) (lf 13758980237) (lf 13758980237)) (node (lf 7718199347) (lf 882798991828877354) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 3375481) (lf 765703202292449318) (lf 11476787339)) (node (lf 64325255864371) (lf 1008906378532012048) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134471) (lf 9298140897932261146678) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 1044957722384859206) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182728842672787832836) (lf 963877532842246168) (lf 9002893911361545863218) (lf 10182728842672787832836)) (node (lf 1126003273486385306) (lf 6862999526919656341528) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1585320401457348640) (lf 9150566958536455831630) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105591) (lf 765686709618032648) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 918841538447507508) (lf 909834883042984004) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 8264961085922410414108) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 846753702135431180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 6936723446222775697420) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 801722103706828820) (lf 13221601413)) (node (lf 1908873) (lf 810731499300257808) (lf 1908873) (lf 1908873)) (node (lf 16040714443) (lf 123152819290158) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250681396) (lf 1099000916571226162) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 112710479093893) (lf 3383707) (lf 9002812842170206535722) (lf 112710479093893)) (node (lf 134702322573461) (lf 109958679560208) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040009) (lf 981886980865081402) (lf 2040009) (lf 2040009)) (node (lf 16980599003) (lf 1044950569250971730) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 900809546141335580) (lf 107758314094648) (lf 10537312389)) (node (lf 103916399665309) (lf 837753101091291160) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876163) (lf 9298167939321234718810) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 74772965163016) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663780156267462668) (lf 107214598438966) (lf 1044943972181180486) (lf 85837127663780156267462668)) (node (lf 1646791) (lf 9298059818845317169180) (lf 1646791) (lf 1646791)) (node (lf 16040960235) (lf 1062926485121916940) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 6936777489418304241676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8707709960891962720276) (lf 13355835527)) (node (lf 499725) (lf 918820090991050768) (lf 499725) (lf 499725)) (node (lf 1728595) (lf 9150422829054728552500) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 134148203995192) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301985295) (lf 102265520603152) (lf 7305793452179133595690) (lf 5301985295)) (node (lf 135801968418983) (lf 1008926169741606928) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868874) (lf 8265105225299742343240) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329235005) (lf 5460866824533992112136) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 1134996726765027356) (lf 1098993765584617528) (lf 12282159239)) (node (lf 565315) (lf 9298122867041077215256) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1004379691844468744) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 8560172030501967134728) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 1135014320964337722) (lf 8707908153360427843666) (lf 270359)) (node (lf 58829979639883) (lf 9150548916650155622428) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 909808494965243924) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424567) (lf 7231970430594467725324) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8707773006888699510796) (lf 1204357)) (node (lf 1318945) (lf 113262784806990) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 98963563118638) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 945847187588923430) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 3408241) (lf 9002956945263654748180) (lf 1138699)) (node (lf 133602945179827) (lf 900818886352863248) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007237) (lf 9150593965840568942644) (lf 2007237) (lf 2007237)) (node (lf 66528440393833) (lf 1062957271447273535) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 878287699444989976) (lf 846774590507515954) (lf 10403094675)) (node (lf 103916399648939) (lf 9297861658262689251352) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 981896876469731404) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 8559955857719852957704) (lf 1056891) (lf 1056891))) (node (node (lf 720660063086346376) (lf 10939662382) (lf 8707809062073997606972) (lf 720660063086346376)) (node (lf 1630279) (lf 1134992876326207516) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1044957718224109576) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 9003074032256896827400) (lf 3375385) (lf 3375385)))) (node (node (node (lf 73733) (lf 3457357) (lf 765693304271880212) (lf 73733)) (node (lf 827445) (lf 1117015863829921888) (lf 827445) (lf 827445)) (node (lf 15906480325) (lf 1117004865827602478) (lf 15906480325) (lf 15906480325)) (node (lf 16443662515) (lf 1044928579018416170) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 3473785) (lf 7453367402570055188518) (lf 13624500363)) (node (lf 64324987412501) (lf 927843783054671888) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430036119) (lf 7896107285733515526202) (lf 14430036119) (lf 14430036119)) (node (lf 17249018101) (lf 1099000917913403462) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182836931263069331460) (lf 83570400452632) (lf 9002920932959310135346) (lf 10182836931263069331460)) (node (lf 33539064504349) (lf 7896017195049270280216) (lf 33539064504349) (lf 33539064504349)) (node (lf 2105569) (lf 9298167932724164952142) (lf 2105569) (lf 2105569)) (node (lf 2056431) (lf 801715504221143048) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 1008913530995081268) (lf 8707809066472044118084) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 7527109337371195686940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 891789698409218060) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 9002758782482003574796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 846758097833099284) (lf 1006706695)) (node (lf 3154468875) (lf 918817891967762448) (lf 3154468875) (lf 3154468875)) (node (lf 16040714383) (lf 138546787516462) (lf 16040714383) (lf 16040714383)) (node (lf 139104933028083) (lf 108858027065400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112160656171146) (lf 3506559) (lf 909820588183715882) (lf 112160656171146)) (node (lf 1098981675319574676) (lf 1008918473160097808) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101141145) (lf 1116994970223247418) (lf 15101141145) (lf 15101141145)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 927831143905607708) (lf 945864778902454328) (lf 1237015)) (node (lf 16980091061) (lf 7600959361861928157208) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 1117015860944175200) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 7231970428395444469768) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 900827140340645946) (lf 9003056051943247773766) (lf 103914386186381)) (node (lf 13490512009) (lf 8265060165114212745244) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1004393986301149204) (lf 16040943819) (lf 16040943819)) (node (lf 3408175) (lf 8560090967907697573900) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 882786896999645204) (lf 7305658333200028598407)) (node (lf 1351139265865924620) (lf 1116978477548142608) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12470404365078690807826) (lf 8043681235024925491252) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023543) (lf 1004411581171810364) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 112161125400592) (lf 8560172049193664806954) (lf 9346855575561)) (node (lf 135252212596902) (lf 123152819290128) (lf 135252212596902) (lf 135252212596902)) (node (lf 9224371956382669815962) (lf 981894677446475848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 630578718380752904) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 100066497314862) (lf 1062977062656868408) (lf 1253401)) (node (lf 1614019) (lf 9298140881439586730008) (lf 1614019) (lf 1614019)) (node (lf 958565) (lf 1004396184519131144) (lf 958565) (lf 958565)) (node (lf 3260681) (lf 7748524298456525225992) (lf 3260681) (lf 3260681))) (node (node (lf 221199) (lf 1008916280780783688) (lf 1099008059235991644) (lf 221199)) (node (lf 99740291233316286277107722) (lf 9150566931048665137180) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817700) (lf 81370236551188) (lf 138554371817700) (lf 138554371817700)) (node (lf 3211577) (lf 8560136003903971360780) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 8707809035685718540300) (lf 1204359)) (node (lf 2214797329) (lf 117658683834454) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 1116992771199516718) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 1044926379995160614) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885804043) (lf 3506545) (lf 8707908119275567382548) (lf 2885804043)) (node (lf 6863008549520194945170) (lf 981883680853491728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134154513055892) (lf 9298276004821570879540) (lf 134154513055892) (lf 134154513055892)) (node (lf 70926621122617) (lf 1099000917779185732) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013756563) (lf 878300893584719896) (lf 1098976173398360114) (lf 12013756563)) (node (lf 138001394393259) (lf 900803493190025240) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 9150593979034708475980) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 7231871349203642138632) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 136352529055790) (lf 1098981670956793916) (lf 3959644179)) (node (lf 98531217821735768226848834) (lf 7600869292068403839004) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 666609717040283660) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 7453250299084138692628) (lf 4630618117)) (node (lf 1324114369164140550) (lf 136350381572208) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1062962225558880396) (lf 1117005965339246638) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315699) (lf 1098971775352168490) (lf 16846315699) (lf 16846315699))) (node (node (lf 42333143932939) (lf 3375485) (lf 8707809049979369701414) (lf 42333143932939)) (node (lf 64325255864341) (lf 102262098051088) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761481) (lf 9150485882748046737466) (lf 1761481) (lf 1761481)) (node (lf 2056315) (lf 122609103241290) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 1135014318682636312) (lf 9003074055346641010738) (lf 10537312403)) (node (lf 68723570860061) (lf 9150395792063801491480) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 8265123247394833252438) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 8560090965708674318344) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 1135006073083625524) (lf 8707908145663846449220) (lf 33537050976269)) (node (lf 57729259986953) (lf 837755300114546716) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 945832893937762316) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227941) (lf 7231889365801174908940) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 1062930883168108564) (lf 4764852231)) (node (lf 1053944578863022218) (lf 1008889885857349648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190349) (lf 8264961099116549947444) (lf 15101190349) (lf 15101190349)) (node (lf 16443662517) (lf 115455096930360) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140973579) (lf 89620666875920) (lf 1062942977796014122) (lf 1140973579)) (node (lf 1499191) (lf 1008919572671741968) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 918844282663174216) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 129757338239068) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 981874339434151964) (lf 1098987168514752568) (lf 5838659603)) (node (lf 516155) (lf 8265060162915189489688) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 122604673818632) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 846751502910849032) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 963872585778118714) (lf 9002956974950468698186) (lf 103914386137229)) (node (lf 15638012101) (lf 7896134290838605381660) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 81370236256276) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 882782497342423052) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 7748524305053594992660) (lf 13745036271621)) (node (lf 11142328850567594852390) (lf 102258474074128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 8043699249423435006004) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 1044957721713770556) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 117660831105040) (lf 891806190882308138) (lf 1224996691971784716)) (node (lf 31339772813337) (lf 138546787516432) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 9150593976835685220424) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 7748263089678137262088) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31337759285257) (lf 109962102112302) (lf 7453367414664683094076) (lf 31337759285257)) (node (lf 1613893) (lf 1116976278525575192) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1004406080123928584) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 7748542312855034740744) (lf 3244301) (lf 3244301))) (node (node (lf 778255) (lf 1135017070347386952) (lf 778255) (lf 778255)) (node (lf 113813212455051) (lf 9298167905236374257692) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554371768524) (lf 1062930883168165908) (lf 138554371768524) (lf 138554371768524)) (node (lf 3359035) (lf 7453367388276404027404) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7748524300655548481548) (lf 90117)) (node (lf 1826977) (lf 112163273179212) (lf 1826977) (lf 1826977)) (node (lf 8043708269824413548682) (lf 837768490630152238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 1004400584578973734) (lf 7584210991) (lf 7584210991))) (node (node (lf 9740205143286557491204) (lf 3309929) (lf 7748542319452104507412) (lf 9740205143286557491204)) (node (lf 63225610018867) (lf 119852807602192) (lf 63225610018867) (lf 63225610018867)) (node (lf 8929206034056095482002) (lf 927840486801653812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 1004413780731969604) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 10939662352) (lf 8707809052178392956970) (lf 3422724115)) (node (lf 1405189058262908980) (lf 7379400274593406222360) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725987057693) (lf 8043708269816829296716) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 6272559592575707807752) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84122774184073) (lf 113262784528430) (lf 9002893916859104002108) (lf 84122774184073)) (node (lf 11953940561512599404548) (lf 900805692213280796) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 909801897895477256) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 8560235080896750436360) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3490121) (lf 8707908114877520871436) (lf 1597579)) (node (lf 15100813469) (lf 119857707090010) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601103884) (lf 918844280247222318) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986896979) (lf 93462716678186) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403029131) (lf 3309941) (lf 6936741474914936373286) (lf 10403029131)) (node (lf 1482805) (lf 900819985864507408) (lf 1482805) (lf 1482805)) (node (lf 12617996332616565440534) (lf 8265105215404137693238) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872496543863466164280) (lf 108858027245638) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15944596496403) (lf 918841536568459288) (lf 882803389674061874) (lf 15944596496403)) (node (lf 846779546229620890) (lf 83570400280600) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 8265105228598277226574) (lf 1843297) (lf 1843297)) (node (lf 909407) (lf 6936741458422261956616) (lf 909407) (lf 909407))) (node (node (lf 12550643867) (lf 837768497676632116) (lf 891820484533469252) (lf 12550643867)) (node (lf 127008023060679) (lf 9150395794262824747036) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1004400582834143244) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 8707529812508821061644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 6936777493816350752788) (lf 10000343173)) (node (lf 1368201) (lf 1135043458626453624) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339945998) (lf 1008926169741606958) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867061) (lf 122607492628530) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5167620109) (lf 3506557) (lf 7305712387385840779306) (lf 5167620109)) (node (lf 93091568025198314593337364) (lf 963880277192015888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843401) (lf 8265105217603160948794) (lf 1843401) (lf 1843401)) (node (lf 8255135803) (lf 1099000918181838922) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516071190661) (lf 878301993364799516) (lf 1098981670956531768) (lf 99516071190661)) (node (lf 12685107381) (lf 7527109335172172431384) (lf 12685107381) (lf 12685107381)) (node (lf 1892581) (lf 1135024762163953750) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 891787497708126216) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 981891933365026870) (lf 8560235114981610897478) (lf 85837127537679366701088780)) (node (lf 13490512069) (lf 8265042150715703230492) (lf 13490512069) (lf 13490512069)) (node (lf 8255266891) (lf 1044912086343999500) (lf 8255266891) (lf 8255266891)) (node (lf 3211559) (lf 8707628891700623392780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3293533) (lf 7748479269057321205780) (lf 11208302727)) (node (lf 4093992973) (lf 810733698323546128) (lf 4093992973) (lf 4093992973)) (node (lf 15034073292) (lf 8043618184630142189620) (lf 15034073292) (lf 15034073292)) (node (lf 136905641205941) (lf 127558314950712) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301723147) (lf 107214463729680) (lf 8560136020396645777450) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 1008923970718318608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 927851481917931592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492573) (lf 1099005860212703327) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429659287) (lf 107212853608476) (lf 1098989367538040888) (lf 14429659287)) (node (lf 2105505) (lf 8043744270026546003992) (lf 2105505) (lf 2105505)) (node (lf 7852597349) (lf 14966030399) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 7453367386077380771848) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 107214866874426) (lf 1044950569250947154) (lf 846763051944411276)) (node (lf 15638012041) (lf 9298086840443081441308) (lf 15638012041) (lf 15638012041)) (node (lf 8389533805) (lf 1004410478975811604) (lf 8389533805) (lf 8389533805)) (node (lf 3326259) (lf 1044912086343680012) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227973) (lf 7748542315054057996300) (lf 9518817189505810874372)) (node (lf 1237135) (lf 963883583041880142) (lf 1237135) (lf 1237135)) (node (lf 1679437) (lf 963869282075574318) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1004410480183771174) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268778629) (lf 3244397) (lf 9002920916466635718676) (lf 10268778629)) (node (lf 11289920815357093109778) (lf 138546786975760) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16443400389) (lf 981883682330198068) (lf 16443400389) (lf 16443400389)) (node (lf 16577650871) (lf 122608700588100) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 136352529055760) (lf 8707908131370195288106) (lf 5570256915)) (node (lf 94902964506261946789871642) (lf 8264843990133075312664) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839492374438441861148) (lf 963882477960216652) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606910140) (lf 7305577260705321746440) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10805780629) (lf 119859854393390) (lf 9002920938456868274236) (lf 10805780629)) (node (lf 13758931077) (lf 1008892084880785436) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 74773166784520) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 1098953083654471688) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3293515) (lf 8707610881700160389140) (lf 1089541)) (node (lf 1400995) (lf 1135026965952036954) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 109958679560238) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 1004410480452206634) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 3408249) (lf 8707628905994274553894) (lf 13624270987)) (node (lf 4094074931) (lf 1116992771199516688) (lf 4094074931) (lf 4094074931)) (node (lf 16577650899) (lf 9298167919530025418806) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 1062958370959122502) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182836931263069331474) (lf 981891931351760920) (lf 8560181060790966075442) (lf 10182836931263069331474)) (node (lf 1126002723126591642) (lf 7379508360984463310872) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976450695200) (lf 9298140911126400680014) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 8560054936911655288840) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 963877534721294388) (lf 8560199085085080240196) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 819740901605031964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960349040712) (lf 1004406080392364044) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 7231871351402665394188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 8560090972305744085012) (lf 13221666949)) (node (lf 15570616456) (lf 819738698689216528) (lf 15570616456) (lf 15570616456)) (node (lf 13893197967) (lf 1117015860944044078) (lf 13893197967) (lf 13893197967)) (node (lf 13724918087124272316468) (lf 122608163455032) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 85771370446980) (lf 3408255) (lf 846770192461004842) (lf 85771370446980)) (node (lf 134702859460757) (lf 1117002666804314128) (lf 134702859460757) (lf 134702859460757)) (node (lf 1646745) (lf 1008908578629353530) (lf 1646745) (lf 1646745)) (node (lf 16980598971) (lf 1044957723190165586) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147990677) (lf 900827138327379996) (lf 1044942872669356088) (lf 12147990677)) (node (lf 139100906021045) (lf 9150422813661565763608) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876131) (lf 1117012562409291866) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 1044909887320424456) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736230924) (lf 1135007172595253302) (lf 1062958370959097926) (lf 85837127663781805736230924)) (node (lf 15638012103) (lf 7600977378459460927516) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 1098955282677751820) (lf 16846266603) (lf 16846266603)) (node (lf 3375405) (lf 7231925394598193938444) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 9002857866071852417044) (lf 11208417415)) (node (lf 892989) (lf 981870486713761808) (lf 892989) (lf 892989)) (node (lf 50033618214931) (lf 9297996781644673400884) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549813) (lf 134155384815672) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 107214866432016) (lf 7453367404769078444074) (lf 13892706443)) (node (lf 135801968418967) (lf 119854284357648) (lf 135801968418967) (lf 135801968418967)) (node (lf 999919527894007962) (lf 963880278936961096) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68726792364093) (lf 6124949611188743929864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 127550328897592) (lf 14429642887)) (node (lf 581699) (lf 8265123213309972791320) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 666607518017028104) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8707745983091911983112) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 918844288233209928) (lf 9003074072938827055186) (lf 270351)) (node (lf 99740291233317385855918146) (lf 9298122869240100470812) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104127639757) (lf 1004413777510744084) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473719) (lf 7453331359479384997900) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 9002920912068589207564) (lf 1335429)) (node (lf 2214830105) (lf 1135020368882270286) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 1116991671687872558) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 1004418176765280294) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812045835) (lf 3441009) (lf 1044916484390486036) (lf 1812045835)) (node (lf 133603213615283) (lf 918833285130780688) (lf 133603213615283) (lf 133603213615283)) (node (lf 1613973) (lf 9298167918430513791028) (lf 1613973) (lf 1613973)) (node (lf 66528440393785) (lf 1062957271447494724) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013707411) (lf 89620398587928) (lf 97862709346354) (lf 12013707411)) (node (lf 103916399648923) (lf 810731499300438040) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 9150566957436944203852) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 8707529810309797806088) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 13087146030) (lf 9002956967253887303740) (lf 1269787)) (node (lf 47834058006599) (lf 6862999529118679597084) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 1062924286098661384) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 6272559594774731063308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 6936741465019331723284) (lf 4630585349)) (node (lf 160535408967684) (lf 1117015865977405536) (lf 160535408967684) (lf 160535408967684)) (node (lf 13758931085) (lf 981897974504865838) (lf 13758931085) (lf 13758931085)) (node (lf 16577880275) (lf 1044957720505810986) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 882796792604295206) (lf 7453250302387237781643)) (node (lf 4094107701) (lf 963872580610506768) (lf 4094107701) (lf 4094107701)) (node (lf 135804116066455) (lf 8043681238323460374586) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114409) (lf 945866978798223434) (lf 16712114409) (lf 16712114409))) (node (node (lf 86321931657363) (lf 107212585173016) (lf 8707809056576439468082) (lf 86321931657363)) (node (lf 68723570860085) (lf 8043591147639215128600) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843361) (lf 1117005965339525198) (lf 1843361) (lf 1843361)) (node (lf 2056415) (lf 7231925392399170682888) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 98966986162228) (lf 1044942872669552708) (lf 1286173)) (node (lf 1646665) (lf 7600896313666168111132) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1004411577950584844) (lf 15638257865) (lf 15638257865)) (node (lf 3522847) (lf 6567806579146423091212) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 882786895388934164) (lf 2617319431)) (node (lf 102266058326154) (lf 927825091356721168) (lf 102266058326154) (lf 102266058326154)) (node (lf 131405532717255) (lf 1135043453861691438) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114419) (lf 122608834625592) (lf 16712114419) (lf 16712114419))) (node (node (lf 918820095354028164) (lf 3539327) (lf 945849385739550762) (lf 918820095354028164)) (node (lf 134152566751380) (lf 112157702848528) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711950489) (lf 9298276008120105762874) (lf 16711950489) (lf 16711950489)) (node (lf 16846250171) (lf 127550328922204) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 927848736091652124) (lf 108857825738808) (lf 3691192343)) (node (lf 16980091037) (lf 900803495874592792) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 1135030259722092640) (lf 1892515) (lf 1892515)) (node (lf 2105593) (lf 7305757404690416893960) (lf 2105593) (lf 2105593))) (node (node (lf 88521223348365) (lf 918836589504331834) (lf 9003074066341757288518) (lf 88521223348365)) (node (lf 1646789) (lf 918820093407363100) (lf 1646789) (lf 1646789)) (node (lf 16040943787) (lf 765693306889125908) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 8707664920497642422284) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122313) (lf 3539297) (lf 8560172037099036901396) (lf 1122313)) (node (lf 25841409253391) (lf 1134992876326060048) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 8265042163909842763828) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147495) (lf 1004418178241675324) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143082815497) (lf 112163272884240) (lf 8707746001783609655338) (lf 18143082815497)) (node (lf 135252212596886) (lf 1117015860944044048) (lf 135252212596886) (lf 135252212596886)) (node (lf 53332555817037) (lf 9150566955237920948296) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672121417788) (lf 6936606350433440595976) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 107214597963822) (lf 1099005860212703288) (lf 13745439023113)) (node (lf 1630403) (lf 1008889886931681304) (lf 1630403) (lf 1630403)) (node (lf 827461) (lf 1004400582565707784) (lf 827461) (lf 827461)) (node (lf 3293449) (lf 891787499184635912) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 109962102440008) (lf 9003074085033454960744) (lf 778267)) (node (lf 99740291233317385788735498) (lf 9298140883638609985564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307833233612) (lf 122605479362580) (lf 130307833233612) (lf 130307833233612)) (node (lf 3277113) (lf 8707709956493916209164) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 9002956940865608237068) (lf 1335431)) (node (lf 6509830169) (lf 117660831318102) (lf 6509830169) (lf 6509830169)) (node (lf 51132458639373) (lf 900822184887795758) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 1044957720237375526) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033287691) (lf 3539313) (lf 9003056024455457079316) (lf 5033287691)) (node (lf 8929061901273753084066) (lf 1008905279020367888) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 8265042165009354391606) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 909835982755938374) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 837759151089598488) (lf 8560136024794692288562) (lf 14161240211)) (node (lf 138001394393243) (lf 918817891967942680) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843423) (lf 9298167931624653324364) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 7748380183268449107976) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 138549404860462) (lf 8707908141265799938108) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 7896017197248293535772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 1004384090159480844) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 7453151215494289850380) (lf 3522841) (lf 3522841)))) (node (node (node (lf 172037) (lf 3539279) (lf 765693306687799316) (lf 172037)) (node (lf 10847144912193109417990) (lf 136352529055856) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 1135020364117164078) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 122607492333618) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957189) (lf 3391869) (lf 1062940778773053478) (lf 1140957189)) (node (lf 4094074901) (lf 1116994970222805008) (lf 4094074901) (lf 4094074901)) (node (lf 2040023) (lf 9298059835337991585850) (lf 2040023) (lf 2040023)) (node (lf 8389615731) (lf 1044946171204460618) (lf 8389615731) (lf 8389615731))) (node (node (lf 12147925139) (lf 89620667023388) (lf 882808885621522488) (lf 12147925139)) (node (lf 4094074909) (lf 9297969744653746339864) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 9150566962934502342742) (lf 876647) (lf 876647)) (node (lf 1153058960071049438) (lf 8707664918298619166728) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 51129237020685) (lf 1135014320561684532) (lf 9003056050843736145988) (lf 51129237020685)) (node (lf 57729259970569) (lf 9150422815860589019164) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1004418175020449804) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 7305676342096147333132) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 1098959680723943444) (lf 4764917767)) (node (lf 1053944578863022218) (lf 83570400100368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190345) (lf 819754095744565300) (lf 15101190345) (lf 15101190345)) (node (lf 139104933028069) (lf 122609640030264) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 107212852920336) (lf 1098971775351849002) (lf 1140973575)) (node (lf 31339772796967) (lf 113257214492688) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278171) (lf 9150503904843137646664) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 134148203995228) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 945866977925742648) (lf 5838921751)) (node (lf 516151) (lf 918817894384107544) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 122605479125012) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 8560136001704948105224) (lf 3195139) (lf 3195139))) (node (node (lf 6936696433977169445004) (lf 981891933633462330) (lf 1044946171204436042) (lf 6936696433977169445004)) (node (lf 13490495625) (lf 8043708243428550230044) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 122605479067668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 891789696731381772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852209157) (lf 3342691) (lf 891794096254402580) (lf 40133852209157)) (node (lf 11142328850567594852366) (lf 109955994992656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134419) (lf 8265060178308352278580) (lf 14430134419) (lf 14430134419)) (node (lf 16712130803) (lf 1099000917242314812) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784712) (lf 119857706909712) (lf 8560181056392919564330) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 1135043453861691408) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 9298167929425630068808) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180221) (lf 630578720796672008) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31338296188937) (lf 109964249595950) (lf 7748515319844572790844) (lf 31338296188937)) (node (lf 11953940561512800755778) (lf 1134990677303492632) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 882780300131205128) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 8560199052099731406856) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 963882483530252364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314784459) (lf 1116978477548830748) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 1062930883168428052) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 882782498953134092) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8560181039900245147660) (lf 155653)) (node (lf 1269911) (lf 1117004868713644108) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 900818886352863278) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960527) (lf 122606687027238) (lf 7449960527) (lf 7449960527))) (node (node (lf 9740205143287027277828) (lf 3342697) (lf 909808494763917332) (lf 9740205143287027277828)) (node (lf 63225878454323) (lf 123151745138704) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728709) (lf 9298086853637220974644) (lf 1728709) (lf 1728709)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 13087146000) (lf 1044928579018391594) (lf 5570207763)) (node (lf 1405189058262892568) (lf 7526974227183351070744) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 68725718491165) (lf 8265069198701746569292) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975724) (lf 6567707497755597504520) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268893333) (lf 117658683621422) (lf 8560181066288524214332) (lf 10268893333)) (node (lf 13758963909) (lf 918820090991198236) (lf 13758963909) (lf 13758963909)) (node (lf 7449944167) (lf 1004413776705437704) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 8707809033486695284744) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3162443) (lf 9003056020057410568204) (lf 1335443)) (node (lf 1319065) (lf 119859854573658) (lf 1319065) (lf 1319065)) (node (lf 13758980293) (lf 927851479636181038) (lf 13758980293) (lf 13758980293)) (node (lf 8255332435) (lf 93464864161834) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 3342709) (lf 7231889380094826070054) (lf 11476770955)) (node (lf 3825639475) (lf 963870381587218448) (lf 3825639475) (lf 3825639475)) (node (lf 12618104422856248672278) (lf 963870383332311094) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 122608834805830) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29139004497941) (lf 927848735823216664) (lf 8560172053591711318066) (lf 29139004497941)) (node (lf 1126003273486450858) (lf 1116976278525034520) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 70925010313249) (lf 963883577471844430) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138689183988937637950) (lf 7231889363602151653384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 878304193998700596) (lf 8707755023276515573828) (lf 14698127515)) (node (lf 127008023109831) (lf 9297969746852769595420) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 76972189745164) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490077) (lf 9002677717688710758412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3293523) (lf 7231925398996240449556) (lf 13221568645)) (node (lf 1908903) (lf 702645106632753168) (lf 1908903) (lf 1908903)) (node (lf 12322920488879339913230) (lf 119854284357678) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681444) (lf 1044957721042681906) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 801734198334734378) (lf 81000833945388945089052676)) (node (lf 103915996995733) (lf 981894675969933328) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040033) (lf 963872582355566650) (lf 2040033) (lf 2040033)) (node (lf 16980599027) (lf 115455097012306) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876933) (lf 837759151358033948) (lf 891820483057057848) (lf 10268876933)) (node (lf 12685107357) (lf 8043618169236979400728) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 1008926170815397978) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 909801896486043656) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 1008913531129298998) (lf 8707809067571555745862) (lf 85837127663781805736280084)) (node (lf 128106595147973) (lf 900805694897848348) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 1044957718492545036) (lf 7181262891) (lf 7181262891)) (node (lf 3260711) (lf 9002776796880513089548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 846758099980615700) (lf 13355786375)) (node (lf 7315365931) (lf 837755296490422288) (lf 7315365931) (lf 7315365931)) (node (lf 15034073288) (lf 8264979113515059462196) (lf 15034073288) (lf 15034073288)) (node (lf 16712114357) (lf 129749620613176) (lf 16712114357) (lf 16712114357))) (node (node (lf 3154239495) (lf 100066497314832) (lf 8707709972986590625834) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 1117010363385823248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 9150512912042392404040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 1099005867393450088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 1116982328255512604) (lf 115454895603768) (lf 12282159251)) (node (lf 17181409440) (lf 8265105198911463276568) (lf 17181409440) (lf 17181409440)) (node (lf 7047258181) (lf 127558314950719) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 7748515291257270468616) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413179532) (lf 1116994973108994106) (lf 1062964968028864594) (lf 846764701413179532)) (node (lf 1663051) (lf 8043744272225569259548) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 891794096455729172) (lf 7584194637) (lf 7584194637)) (node (lf 3391797) (lf 1062926485121597452) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 909804096717406220) (lf 1106053)) (node (lf 1826967) (lf 1008919579315667022) (lf 1826967) (lf 1826967)) (node (lf 51132458688581) (lf 981883680853491758) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407344877774) (lf 1004411579695415334) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13490004101) (lf 3285391) (lf 945837291782946836) (lf 13490004101)) (node (lf 102816619602099) (lf 819754091852234768) (lf 102816619602099) (lf 102816619602099)) (node (lf 14161584277) (lf 9298140896832749518900) (lf 14161584277) (lf 14161584277)) (node (lf 9150697582724241866934) (lf 1044942872669577284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 138549404860432) (lf 9003056036550084984874) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 702645112269930520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788972978204) (lf 9298122895628379537484) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1139548161054703804) (lf 7453151213295266594824) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268876937) (lf 123156241842222) (lf 945859282015502396) (lf 10268876937)) (node (lf 15369543813) (lf 85769423536156) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 122604674056200) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 8707908112678497615880) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3342667) (lf 9002758786880050085908) (lf 872488965)) (node (lf 1466531) (lf 123156241973344) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 1117002666804314158) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 1004411579963850794) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 3424633) (lf 9002812839971183280166) (lf 11476885643)) (node (lf 3557187605) (lf 1135007169977434128) (lf 3557187605) (lf 3557187605)) (node (lf 14430134423) (lf 1116992771199991862) (lf 14430134423) (lf 14430134423)) (node (lf 16712130793) (lf 1062972120894373958) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182836929063844724740) (lf 1008913529116033048) (lf 8707755013380910923826) (lf 10182836929063844724740)) (node (lf 1548349) (lf 7527082313574408159256) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 1008919573745631310) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 8707628889501600137224) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 981891933230809140) (lf 8707773037675025088580) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 9150404801462079504412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 882782499154460684) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 8560036924712169029644) (lf 3440927) (lf 3440927)))) (node (node (node (lf 882786900221427845) (lf 3424599) (lf 8707664924895688933396) (lf 882786900221427845)) (node (lf 1400875) (lf 837753097467133968) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1135030259721961518) (lf 16040714439) (lf 16040714439)) (node (lf 13724936101522781798452) (lf 107758515421240) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918820095354028164) (lf 3441023) (lf 882798990016839722) (lf 918820095354028164)) (node (lf 103366241173652) (lf 1135017065582231568) (lf 103366241173652) (lf 103366241173652)) (node (lf 2039961) (lf 9150593969139103825978) (lf 2039961) (lf 2039961)) (node (lf 16846315739) (lf 1062964968028889170) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925125) (lf 918823944650850332) (lf 1062957271447273528) (lf 12147925125)) (node (lf 139100906021021) (lf 9297996766251510611992) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1135026961187209306) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 1062924286098341896) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 1135014320695902262) (lf 1098987168514932806) (lf 86322065875085)) (node (lf 13490512009) (lf 7896125283639350624284) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1099000914021089292) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 7453286323483111211020) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 7305793440084505690132) (lf 13355901063)) (node (lf 892941) (lf 1008892084880637968) (lf 892941) (lf 892941)) (node (lf 63228026183699) (lf 7527172400960118521908) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443547829) (lf 882808887433527356) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892706439) (lf 109962102112272) (lf 7748515309948968140842) (lf 13892706439)) (node (lf 135801968320663) (lf 1117012562409111568) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868826) (lf 9298122893429356281928) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658419804) (lf 6272523563778688778248) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 98966985670702) (lf 129749620588600) (lf 14429905047)) (node (lf 614467) (lf 981868289167409176) (lf 614467) (lf 614467)) (node (lf 893029) (lf 1004384089891045384) (lf 893029) (lf 893029)) (node (lf 3211529) (lf 9002893888271801679880) (lf 3211529) (lf 3211529))) (node (node (lf 516129) (lf 963880284506996808) (lf 1062977062656868444) (lf 516129)) (node (lf 99739700883462732043010058) (lf 8265123215508996046876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104127590605) (lf 945837291984273428) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506487) (lf 7748479264659274694668) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 945832893736435724) (lf 1597573)) (node (lf 2214830097) (lf 981902379597906006) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 1135006070465789998) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 91265841201190) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885787659) (lf 3457393) (lf 1062930883168403476) (lf 2885787659)) (node (lf 102816619585683) (lf 927840484519739408) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007189) (lf 1116991671688364084) (lf 2007189) (lf 2007189)) (node (lf 66528440295481) (lf 1062972120760156228) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013723795) (lf 83567380381720) (lf 1044932977064607794) (lf 12013723795)) (node (lf 138001394393267) (lf 819738698689396760) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 9298140910026889052236) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 9002677715489687502856) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 136350381572142) (lf 1044938474623041596) (lf 3959660571)) (node (lf 47834057990151) (lf 7379508363183486566428) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1098953083654496264) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 666609714423037964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3440975) (lf 7231889370199221420052) (lf 1409392645)) (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 1008919572671741998) (lf 15906480269) (lf 15906480269)) (node (lf 16577880243) (lf 1062942977796333610) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 3187075) (lf 8707745999584586399782) (lf 1155085)) (node (lf 3825639445) (lf 981886979388424208) (lf 3825639445) (lf 3825639445)) (node (lf 9076798001593970114710) (lf 8265042167208377647162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018089) (lf 1004418179181199434) (lf 17249018089) (lf 17249018089))) (node (node (lf 99516071190675) (lf 1116999920173121560) (lf 1098976173398655026) (lf 99516071190675)) (node (lf 4094124061) (lf 8264952076524132401176) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 1135020364117442638) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 7305712368694143107080) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069845) (lf 98963563241524) (lf 1062957271447470148) (lf 51129237069845)) (node (lf 57729259987013) (lf 7896044218846057807900) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 909804096918732812) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 765688906225369100) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 81370034929684) (lf 4764803079)) (node (lf 128655344099490) (lf 963853888912556048) (lf 128655344099490) (lf 128655344099490)) (node (lf 8781650092016033906830) (lf 6863008549512073887796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 111057050353720) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112160656171140) (lf 10939662403) (lf 93464662835242) (lf 112160656171140)) (node (lf 1098981675319574676) (lf 1117004865827602448) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867253129368) (lf 8043699260418551283784) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846119099) (lf 127558314950748) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 963859940924637212) (lf 1044943972181000248) (lf 5838675991)) (node (lf 139100905971869) (lf 9298059816646293913624) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990891) (lf 9298276029010826690656) (lf 1990891) (lf 1990891)) (node (lf 2105569) (lf 7453331357280361742344) (lf 2105569) (lf 2105569))) (node (node (lf 103914654638229) (lf 918841538850160698) (lf 945866978596896842) (lf 103914654638229)) (node (lf 15638012101) (lf 9150503880653881835548) (lf 15638012101) (lf 15638012101)) (node (lf 16846250187) (lf 1004396185324437524) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 9002812825677532119052) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 8707745989688981749780) (lf 13745036271623)) (node (lf 61026049810471) (lf 98959536537616) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 900818889037381684) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 103360267542588) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 113260637044752) (lf 9002893906963499352106) (lf 10035172900632860393480)) (node (lf 135252212498582) (lf 1135030259721961488) (lf 135252212498582) (lf 135252212498582)) (node (lf 68725987057755) (lf 9298140907827865796680) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 7231754255613330292744) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759301653) (lf 102265520603182) (lf 1099008059235991608) (lf 31337759301653)) (node (lf 1663171) (lf 9150593950447406153752) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 74773166489608) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 8707754990291166740488) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 109964249923656) (lf 188431) (lf 188431)) (node (lf 120410416455883) (lf 1008892085954936860) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554371817676) (lf 1044916484390510612) (lf 138554371817676) (lf 138554371817676)) (node (lf 3309881) (lf 9002857861673805905932) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1044912086343974924) (lf 1597575)) (node (lf 6509830161) (lf 1117010368419266646) (lf 6509830161) (lf 6509830161)) (node (lf 59928551661581) (lf 981886979388424238) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 1062940778773078054) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 3178869) (lf 9003074038853966594068) (lf 5033385995)) (node (lf 8929043885775664726162) (lf 98963563118608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 9298059833138968330294) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 1004413780866187334) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 878304192119652376) (lf 9002857882564526833714) (lf 14161436819)) (node (lf 102816351084699) (lf 927825091356901400) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 1117004865827897420) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 9002758780282980319240) (lf 1007711) (lf 1007711))) (node (node (lf 85232590957988797898440714) (lf 138551552344110) (lf 9003056046445689634876) (lf 85232590957988797898440714)) (node (lf 98531217785703672605851654) (lf 8043591149838238384156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 1004393985764278284) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 7748299120674179547148) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 8707628896098669903892) (lf 4630683653)) (node (lf 12282290311) (lf 138549404860528) (lf 12282290311) (lf 12282290311)) (node (lf 61028197556295) (lf 1008923970718318638) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 1004410480989077554) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946296333) (lf 3416479) (lf 801734195918815274) (lf 1946296333)) (node (lf 7852236853) (lf 1135009369000722448) (lf 7852236853) (lf 7852236853)) (node (lf 1761433) (lf 9150503897146556252218) (lf 1761433) (lf 1761433)) (node (lf 8389615707) (lf 1044957722653294666) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657349) (lf 107212853067804) (lf 103360267518008) (lf 86321931657349)) (node (lf 8389107765) (lf 8264961083723387158552) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 1008923971792142422) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 9002812823478508863496) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569877) (lf 878304194132918326) (lf 9003074065242245660740) (lf 51131384569877)) (node (lf 1477237857281687560) (lf 7527172387765978988572) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7315742795) (lf 76971988475916) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 7453250294686092181516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 7231970434992514236436) (lf 4765048839)) (node (lf 499755) (lf 1116976278524854288) (lf 499755) (lf 499755)) (node (lf 15101173961) (lf 7379535397975390371892) (lf 15101173961) (lf 15101173961)) (node (lf 16980582645) (lf 6376095800) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154255887) (lf 10939121680) (lf 7231970447087142141994) (lf 3154255887)) (node (lf 31339772796951) (lf 1117005965339246608) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 9298077857433082495048) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084829) (lf 134155384815708) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10268893331) (lf 1008895937198424092) (lf 111056849027128) (lf 10268893331)) (node (lf 516143) (lf 9150503878454858579992) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 122608700391487) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 8707709954294892953608) (lf 3219847) (lf 3219847))) (node (node (lf 720662262378037388) (lf 1008908582051905594) (lf 1062960569982353482) (lf 720662262378037388)) (node (lf 128106595131529) (lf 8265069172313467502620) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 846758098034458644) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 909804095509299212) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852274697) (lf 3178857) (lf 8560181044298291658772) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 112155286683664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309248211) (lf 918833287546896436) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 891820484734795844) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971768328) (lf 119859854393360) (lf 8707755008982864412714) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 702645107840745496) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 1117002666804641864) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 8559919828922833928200) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330320810210796666888) (lf 112161125400622) (lf 882808887232200764) (lf 10330320810210796666888)) (node (lf 11953832472922519257092) (lf 9298275989428408090648) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676933) (lf 1004410478170505224) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 8707773004689676255240) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 981896879892283468) (lf 1319067) (lf 1319067)) (node (lf 120410282221707) (lf 1134992876326748188) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211051) (lf 1062972117538930708) (lf 7584211051) (lf 7584211051)) (node (lf 3473723) (lf 8560172032700990390284) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 8707754992490189996044) (lf 155655)) (node (lf 1269903) (lf 1117004870861127756) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 918833285130780718) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 1004406082137194534) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268778631) (lf 3506539) (lf 8560199058696801173524) (lf 10268778631)) (node (lf 11289920815357227335731) (lf 7516569616) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 2007251) (lf 963869283820683316) (lf 2007251) (lf 2007251)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 136350381572112) (lf 1062942977796309034) (lf 5570224147)) (node (lf 1531963) (lf 7895909108658213191704) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861196) (lf 8043744298613848326220) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445872513900345131196) (lf 6936642379230459625480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893321) (lf 117660831105070) (lf 7748542341442337062972) (lf 10268893321)) (node (lf 13490495621) (lf 927827290380156956) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 945830694914506760) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 1044909887320719368) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3244363) (lf 9003074034455920082956) (lf 1597587)) (node (lf 1843361) (lf 1117012567442522202) (lf 1843361) (lf 1843361)) (node (lf 15906480331) (lf 963880277192015918) (lf 15906480331) (lf 15906480331)) (node (lf 8255332403) (lf 122606955462698) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 3252619) (lf 7305676356389798494246) (lf 13624254603)) (node (lf 31339638579221) (lf 981884780365135888) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248573974) (lf 8265123229802647207990) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 1044943972181205062) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 29138736029701) (lf 963859940656201752) (lf 8707746006181656166450) (lf 29138736029701)) (node (lf 1126003273486450842) (lf 1134990677302951960) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585337444088922204) (lf 8265123242996786741326) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105595) (lf 7305676339897124077576) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 900827139937992756) (lf 9002902928456405270596) (lf 12550627475)) (node (lf 118211393151111) (lf 7527091322972686172188) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129454227529) (lf 122604942196748) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522845) (lf 6272640659568023879692) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 7305712375291212873748) (lf 10000375941)) (node (lf 15637733513) (lf 83565970915344) (lf 15637733513) (lf 15637733513)) (node (lf 13893198023) (lf 1117012562409111598) (lf 13893198023) (lf 13893198023)) (node (lf 112434676557187077582389300) (lf 1062972119552196658) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112710479093899) (lf 3359103) (lf 8707664936990316838954) (lf 112710479093899)) (node (lf 134702859460787) (lf 1008916274136809488) (lf 134702859460787) (lf 134702859460787)) (node (lf 1843353) (lf 8265123232001670463546) (lf 1843353) (lf 1843353)) (node (lf 16980599019) (lf 122609640112210) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147957909) (lf 878304192388087836) (lf 909834881834975288) (lf 12147957909)) (node (lf 16980091067) (lf 8264979098121896673304) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 9150593986731289870426) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 945830694041878536) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 100066497790006) (lf 9002956972751445442630) (lf 85837127663781805736280076)) (node (lf 110514274869385) (lf 9150485866255372320796) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 1062926485121654796) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309863) (lf 801717703244398604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 8560136008302017871892) (lf 11208351879)) (node (lf 7315218445) (lf 900805692213133328) (lf 7315218445) (lf 7315218445)) (node (lf 15034056904) (lf 837768494254080052) (lf 15034056904) (lf 15034056904)) (node (lf 16980549861) (lf 129757338239032) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723143) (lf 107214597963792) (lf 9002857878166480322602) (lf 5301723143)) (node (lf 100617327796375) (lf 1135024762163740688) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 8043744296414825070664) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 1099008059235991647) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 1062964968028782648) (lf 14429642899)) (node (lf 1597507) (lf 963853890657894424) (lf 1597507) (lf 1597507)) (node (lf 860261) (lf 630578720997998600) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 882780299929878536) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 1135009371618508858) (lf 1098993765584699474) (lf 270363)) (node (lf 58829174317131) (lf 963856089681149980) (lf 58829174317131) (lf 58829174317131)) (node (lf 8389501005) (lf 1004411578487455764) (lf 8389501005) (lf 8389501005)) (node (lf 3359031) (lf 1098955282677432332) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8560199054298754662412) (lf 1138821)) (node (lf 999887088542466190) (lf 113260637323342) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59928551710789) (lf 1008905279020367918) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 1004413778718703654) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 900803497552822404) (lf 3375473) (lf 8707809040083765051412) (lf 900803497552822404)) (node (lf 100617462112403) (lf 837768490630152208) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400341) (lf 1008905280094470196) (lf 16443400341) (lf 16443400341)) (node (lf 2039929) (lf 1044957722250641476) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 138551552344080) (lf 9003074050948594499626) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 9150287705672744402968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441746460) (lf 8265123241897275113548) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153060609204256956) (lf 666607517815701512) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10805780617) (lf 123158389325870) (lf 8560235109484052758588) (lf 10805780617)) (node (lf 8412634141899923931268) (lf 1116978477548290076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1044909887320743944) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 9003056017858387312648) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 6567806583544469602324) (lf 1409359877)) (node (lf 434181) (lf 123158389456992) (lf 434181) (lf 434181)) (node (lf 130305886871693) (lf 1135017065582231598) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662547) (lf 122606955757610) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 3449251) (lf 8560136018197622521894) (lf 13624369291)) (node (lf 7852171315) (lf 900822184887795728) (lf 7852171315) (lf 7852171315)) (node (lf 16577650887) (lf 7527172404258653405242) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283625) (lf 1098987168514957382) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182836931262867980292) (lf 89620399128600) (lf 9002902918560800620594) (lf 10182836931262867980292)) (node (lf 4094124085) (lf 7600869289869380583448) (lf 4094124085) (lf 4094124085)) (node (lf 1585337444088922144) (lf 9150593980134220103758) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 9002776794681489833992) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1008905283517022260) (lf 945863680062013508) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 7379535384781250838556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1004410478438940684) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473695) (lf 8707610877302113878028) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3473751) (lf 9002812830075578630164) (lf 1105927)) (node (lf 3959808043) (lf 900803493189845008) (lf 3959808043) (lf 3959808043)) (node (lf 13893165199) (lf 136347495825454) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250566708) (lf 122608700391480) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112159649513604) (lf 3473791) (lf 891806189405798442) (lf 112159649513604)) (node (lf 134153036538034) (lf 981896874993221648) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711950537) (lf 9298167921729048674362) (lf 16711950537) (lf 16711950537)) (node (lf 16846315707) (lf 1062972121699680338) (lf 16846315707) (lf 16846315707))) (node (node (lf 6641530511650192507012) (lf 918841536836894748) (lf 1098986069003108408) (lf 6641530511650192507012)) (node (lf 12685058205) (lf 7527172385566955733016) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 9298276025712291807322) (lf 1990887) (lf 1990887)) (node (lf 2105597) (lf 1098953083654176776) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186389) (lf 900822190994817082) (lf 8707908146763358076998) (lf 103914386186389)) (node (lf 15638012103) (lf 8043699236229295472668) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 747678908379611156) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 801717705660317708) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 7453367392674450538516) (lf 13356032135)) (node (lf 7315365901) (lf 85769423388688) (lf 7315365901) (lf 7315365901)) (node (lf 12470512453668972421186) (lf 7600959377255090946100) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9298276040563618513076) (lf 1004410481660166204) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113259295359110) (lf 109964249595920) (lf 882798991627550762) (lf 113259295359110)) (node (lf 100617260679318) (lf 1135026961187029008) (lf 100617260679318) (lf 100617260679318)) (node (lf 1126021967331803290) (lf 8265123239698251857992) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672658419772) (lf 6567671468958578475016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7896026202252887867526) (lf 107214463729710) (lf 134148203970616) (lf 7896026202252887867526)) (node (lf 680003) (lf 9150566928849641881624) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1004393985495842824) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 7453376393276635529224) (lf 3227913) (lf 3227913))) (node (node (lf 221207) (lf 981894683016511560) (lf 1099005860212703324) (lf 221207)) (node (lf 99740291179273090748661770) (lf 981870488190664732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930598604) (lf 1004418175557320724) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3522871) (lf 846753701934104588) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 8560235083095773691916) (lf 1138823)) (node (lf 6509830173) (lf 1008923977362178134) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710733) (lf 900819985864507438) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 122606687322150) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033271307) (lf 3482023) (lf 1098959680724238356) (lf 5033271307)) (node (lf 133603213631667) (lf 963869282075574288) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 1135006070466281524) (lf 16443285653) (lf 16443285653)) (node (lf 70926621122665) (lf 1098986069003329604) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161207443) (lf 107212584632344) (lf 1062947375842525234) (lf 14161207443)) (node (lf 103916399583387) (lf 837753097467314200) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 1008918474234003532) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 6272640657369000624136) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 136347495456814) (lf 1062952873400959036) (lf 6107144219)) (node (lf 56630687883271) (lf 7527082315773431414812) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 1099000913752653832) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 6936642381429482881036) (lf 3473689) (lf 3473689)))) (node (node (node (lf 106501) (lf 3457359) (lf 7305676346494193844244) (lf 106501)) (node (lf 1324114368627269638) (lf 1135030264486920288) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 130305886822541) (lf 113257214492718) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315731) (lf 1062972119015325738) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957195) (lf 3219847) (lf 8707755006783841157158) (lf 1140957195)) (node (lf 7852204085) (lf 1008908577555300368) (lf 7852204085) (lf 7852204085)) (node (lf 1843415) (lf 900822187572265018) (lf 1843415) (lf 1843415)) (node (lf 1153058410315284712) (lf 111057050501194) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268876947) (lf 1134996726496591896) (lf 9003056040948131495986) (lf 10268876947)) (node (lf 8389107771) (lf 810731503327019032) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 9298276019115222040654) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 801715506637062152) (lf 2023647) (lf 2023647))) (node (node (lf 51129505521677) (lf 107214464221236) (lf 1098986069003305028) (lf 51129505521677)) (node (lf 40136939708425) (lf 8264979100320919928860) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 1004413776973873164) (lf 16712016073) (lf 16712016073)) (node (lf 3195173) (lf 6936741460621285212172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 1044916484390191124) (lf 2617368583)) (node (lf 128654337392778) (lf 981868287690473488) (lf 128654337392778) (lf 128654337392778)) (node (lf 13893214409) (lf 7896026217641687826484) (lf 13893214409) (lf 13893214409)) (node (lf 16980549875) (lf 122609103093816) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 107212584452112) (lf 1044928579018096682) (lf 1171471)) (node (lf 134153036538004) (lf 1135019264605519888) (lf 134153036538004) (lf 134153036538004)) (node (lf 1794139) (lf 8265060189303468556360) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 129749620613212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 963877533110681628) (lf 1062958370958917688) (lf 3691175955)) (node (lf 1135011022429913244) (lf 8043699234030272217112) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925315) (lf 1135043453861691504) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 7748479262460251439112) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 927843788759089210) (lf 8560235117180634153034) (lf 103914654638221)) (node (lf 13490495625) (lf 9298077833243826683932) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 1004400583371014164) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 846753699786588172) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133852209159) (lf 3195235) (lf 9002893894868871446548) (lf 40133852209159)) (node (lf 11142112669538808283150) (lf 100059182383120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14698602707) (lf 9298059832039456702516) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 122608163717180) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224988445433233416) (lf 113262784528400) (lf 7748524317148222898218) (lf 1224988445433233416)) (node (lf 1107986125593821334) (lf 136347495825424) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555816989) (lf 1008916275210747976) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 7305541231908302716936) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759301641) (lf 107214866432046) (lf 7305793462074738245692) (lf 31337759301641)) (node (lf 1728707) (lf 9298167903037351002136) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 122604673761288) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 9002902895471056437256) (lf 3178765) (lf 3178765))) (node (node (lf 516111) (lf 1117002671837872200) (lf 516111) (lf 516111)) (node (lf 129206509478091) (lf 9150593952646429409308) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135037413930598604) (lf 1044957719029415956) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3326265) (lf 7305793435686459179020) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1062926485121892364) (lf 1204363)) (node (lf 10805813401) (lf 1135024766928781398) (lf 10805813401) (lf 10805813401)) (node (lf 59929625468941) (lf 102262098051118) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 1062972118746890278) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 3195253) (lf 6567806593440074252326) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 1116991671687872528) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 47834326425623) (lf 7896134305132256542774) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 945864779774967878) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 900827138058944536) (lf 7305793456577180106802) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 981868287690653720) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 1135019264605814860) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 6567806576947399835656) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 819754099167117364) (lf 9003074060844199149628) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 8264952078723155656732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 765688908842614796) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 666609716838957068) (lf 3375389) (lf 3375389)))) (node (node (node (lf 565253) (lf 3195219) (lf 9002776801278559600660) (lf 565253)) (node (lf 15503646887) (lf 138551552344176) (lf 15503646887) (lf 15503646887)) (node (lf 43435743043599) (lf 117655261069358) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 1004411580500721714) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 3441021) (lf 6936777505910978658346) (lf 42333143965709)) (node (lf 64325524299797) (lf 918844280247222288) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101255881) (lf 927843785336537146) (lf 15101255881) (lf 15101255881)) (node (lf 8389615675) (lf 1062960569982378058) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339658901) (lf 810737553593761820) (lf 1044938474622779448) (lf 99516339658901)) (node (lf 68723570810909) (lf 819738702581776408) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 9298167937122211463254) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 846751500763332616) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 900827140072210486) (lf 8560199086184591867974) (lf 51131384569869)) (node (lf 1477237857281671176) (lf 7896107269240841109532) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315742763) (lf 76972190040076) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 765688908641288204) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3244381) (lf 7305757411287486660628) (lf 9597689991)) (node (lf 352269) (lf 1134990677302771728) (lf 352269) (lf 352269)) (node (lf 123159128408264) (lf 7527109350565335220276) (lf 123159128408264) (lf 123159128408264)) (node (lf 139104933028021) (lf 14966030392) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301739535) (lf 13086605328) (lf 7305757423382114566186) (lf 5301739535)) (node (lf 31339772698647) (lf 1135020364117164048) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 7896134315027861192776) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558125) (lf 1062977062656868447) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893319) (lf 1008913529384468508) (lf 1044946171204288568) (lf 10268893319)) (node (lf 1548449) (lf 9298077831044803428376) (lf 1548449) (lf 1548449)) (node (lf 8929278100447367282850) (lf 122609103093823) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 9002857859474782650376) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413228692) (lf 1008913531397734458) (lf 9003056054142271029322) (lf 846764701413228692)) (node (lf 1908937) (lf 927827292662120476) (lf 1908937) (lf 1908937)) (node (lf 7584194667) (lf 1004406080929234964) (lf 7584194667) (lf 7584194667)) (node (lf 3277107) (lf 945832893065134092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 8707754996888236507156) (lf 9739988966106397196292)) (node (lf 1466419) (lf 113254932529168) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 9298077846437966217268) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 1004411581708681284) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 123156241842192) (lf 9002902914162754109482) (lf 1204243)) (node (lf 66524279119897) (lf 6641530511643681980440) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057741) (lf 1135017065582559304) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719037) (lf 8707493781512778776584) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330428900450345598996) (lf 112163272884270) (lf 8560172059089269456956) (lf 10330428900450345598996)) (node (lf 97926681079912863791333380) (lf 810733698323693596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 891787499385962504) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 9002920909869565952008) (lf 3408145) (lf 3408145))) (node (node (lf 1319063) (lf 1008918477656555596) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 9298275991627431346204) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 1099000914557960212) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 8707745985290935238668) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p37976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e3af800a8eb71d6c00547578eae002a185c35906150c361ac830c861f0d6418744e38a2a138a250c5170941129628b84a48947145c25144a78a2e129a222c51908890fb61b683ec87e30db41f843eb86da0faa23ac36f08e914ae289852a8a4f144c29345298a2614a2987c22b261d48e628e9238a5e308ac9785327843a14b294bc375252d4a7631d929ca5070dd4941524f86d2493a934c06524d14936116924ca4f70d6493d528b86ea4a2a938c36b24e149e61b89278a47f0dc491f52818a3a4a0290fc049243d1156290845484a708ac12942578456095a992c22b04a90e3e1b8838e89d31474274440986ea1022201c375080510061ba8400848308a4120520b8152482a14cc22d05310a76116829c89070ddc24143af86e60eba25ac51f09690a8611682a0853708b414d429f845a0a7a12dc22b04b50ec61b983b0875b0dcc1d643a986e60ea21d5c373075510161ba8404880f0dd420344f18a3a13c2276c51d09d913ae28e84ea89df1474277530986e64c2212cc22b04b1079611681e4a42f012490b53238aee19ba990c17f263f21ac3cac8af0f291eae3d581faa63b00f41c0478d90ca1e34096531b8a9e19ba98cc89d0c95214643888508fd322bc3f4531780ce083a98ac64b26270e04988c80f11454c3e0548256a61b4afc451530b8b3a165435b530980de167c1d8438186d20e02983c16105e54c163648708a60706540e25301842e21cc0e287a7900a1e9a97fc1c504de070a97ec6cb064914be289852ea5f7058417752f98d3a4bde43588ad915e22b2787d2f71e1e06f40df8ee89e1f3c3c0dc8efaa5ef3c1c77981bb1eb14bd6394872f0e094bce1b4803d025a4aec1c052f186ea17642af52ef808e48da976c1fd040a0642975c203041a0642974d2e5043e08140ef52e78b3a166439d52e5843e0642971c6cb064d4b863a78364a5bf162402a85ad0106220c3b9c8650ee54b761b983cf0b260eb296dc22524470d441b247cfa4461f3a96cc0dd04f94b5e3658328a5ab068c0f042598bb202c412c52d38e7e190c37852d18aca16b2967cabf017a2ef2965caf3017a2fda808d01125963fec207901ea5974044965840d1ffd4b361dd856507014b2e2099010a59311242045011a022403420c8ff89a23344468f84f51a2d4b1e3a086f0a58b18b4318832aa587105420891b4a58300e41c1c56b0705203e432880ea57f21943c652bd8af61c0c33752bb90221e3e401878ea573106420d8efea56f15342a786d6a56b15142a386d6a5671d541138364a563145c41988371192225c3be884f01f207a425352af8e9e1c2a956c60306ba037413d52ab8e821af42f084f90de6185c954c8bb117a2242953c6030bc6185a296c5130e9214b2952d28d0e961cea951c3730a42147c1d847db916a1f6a950c5e30bca346a94fc5710ada46f294ec11d09050b8e1ad82e2a5371db4404529980660dfa94bc0a708054a5646487cea527144c29681c3252321a43d0c8bd0f414a3e9118832a51b1b1c362855e81ab174430640d181a2003c06a528b814e1012944c1f101f14a1e364870a89cb065c27252858c061862941c0a7080d4a06366847d09d949fe2ba927d8b9a17ca437c87110dd49ee361819b061949e6025838ea4ef197438441e58c76047414e41e383c607f40f252758562040c09752738ace08ca938c58d00ba0e7a937c081245f1edc3b6c8b70ed921fe40383808ebb20243ae887f245d49b642488c90f2149ae3ac880686f70da41bd52698a92150c1e683aca4cf1b9432652658082033a931c369070549860ec80caa4bf032c0e681d3041d497618b820e9117229c445525b83ae032a92cc42d019d1d8e3b188a10c99495e345816d05e5494e0519252904b209445a8806a4ab10ec2305253802e003c050808f24a306240c1820ea49f15bc01e8382a49b18e436a829ea49704140975249842e07ec29587a91192219a923c36f0c3e041423a5245825e490e3dd878b911a1e2a920c6a90d5e1cea91fc049071d48f6352923b8f3221c445952398d9213b291bc0a5019548d61ef85b924671ab435a873aa4630dd42ec80b108091d9e2b1876d0ee61d743b3889f1106192c917c53d0b59487e1b88433243d48b60528256a457053c00f80caa4530444087820e8e1f01cc125470d8e1a1c9c387520780da00a23e4c22d0592481a3b5c76b0f91489e3e3881b90ca206a912c7250c32231c911c8c9111d204e45a88248eb31d644095221902622d443e4831912e20c290fc3d3071d1fde3b587f690871d8c421521d8b120e7290dc5ad24331d7443f52178af2485a3efc7630fbd20563ae88148f8722dc3e1521786e20f54219838e90571d9c41547c1916a1f0290ac0fd242721b43c1c8970f0517e60b3816b005117d62fc85450be948460b48165005105760af815d0051483e06e80fa83ef07dc0f886bf061e1bcc906c7f9119222e2905c22904a548261d784570761481e0898631053948160ff820503c1480e901914908224572901c4150836451a900c72d0e560dcc1ba8454a3ff47fc8b0841d228d47fe20b8411229947ee100820703c10a5e114854f052e09028fcd1fb23f20adc152911ca3f70acc8fd51fd8e4e068c19351f9a3f247ee15e82ab223147e688882af228547de033806b041d0df61b4837ca3eb00c401d80371dd1) (ReplayFast.packedGroup 6 0x50f6397924d05e550ee021808e82cb0594177543981ba1e1c4645437888620dc4365435833e04e40ee5433850249eaa18c113053150be45087d0a85b14aca15d2cd0de150a606f80dd1871509e1c5804ca84b120c24c5423849e07da96cc74325b150861bb837509d5507e0d2813908fe077421484eaa80f093c9569407061d507612792aca837068c0ef541983ea03eaa0bc3fd282b06b42775413811e504600c814ea67f4cfc0e0540f8e8208542f193a5817a226a41ad3a5106920ee3d4883aa81b056c33c9266a81723140e354098f4a1ffaa03c7fb0fa14dc60ca86bf26e2071aa02c7950f394d662f19358a807011c065540185f24e7a9ffc5ad27fb486440453fb80864a2401453f9a59a14aa9fbc59b075d4d8e3649362a7eb1e840e3537584ae094c2ec9374a7e74b7c46444a382aa14bc25193f1909a21aa9f7c6cb27db093419453eba4264ee29f4c0df01f14f9e9c98380a7cb180406f889aa7c72124433852ea75f06549d753e18f9e185a9efc19f034200a29d7c339275d4f760a98180a7b706940f053d985ce0a729ebc7830f592e8e4478616953f2e8c54f4c91a72e03ea54fca9f192132560cf813903bd304e4128380953f325454f8c1327ab1d2410e93d38a5e4f0e30180dd10ce21b494a8783112a4ab49e180f8a7a31ca4397870aa79f1a0c39d53cd8c0e110a9e5c6cf064e4f2631a873aa78f181c13d53c584424b529e1c2670c2d4f062d692190f6d4efe437852ea77b1b4c1944ba397464aca9ddc0dd0c06226a9dcc0dd01f14ede3a1852aa76b093495653b38d964aba9d8c195275f1afc18753ad8b9e4c929d5c6c926cd04f609e813300514ea6127830ea74f21dc9d2c84d094d31a603e80fa97472e8c1a98c68a7471b2499ec1a526c5326699e861698d332646348c94a743177421c4c6997460cb41a28c692676304a9cfc21d00fa4e76297931f03014e6e064814903b92e8e5d18c94a707121c3824ba3953e2e8c10a938317460d1c6098c69273302f49c653978f2a1e029cac23327271efc408539180fa03f49c7d2130a5d4e3606e824f01f24ab49c5d2950ef94e261058190a70f484417a538581d211129c1cba319322a7c6098c952703085405e80dd0c061d049bfc5e311354df62819352a6f71b542785353842e02f4993935310da07c43c180f8a6a318049a85379808e03329bbc1e506554dd60d784eea6e71e843d553718de623163d388c4a6df066c361830ea65b071c99680f8a6db058417a536b87ea13aa9b4c74309fe179c96c5367834a13ba9b2c59f075d208e41188c2a6c70fd42775353842e4d4a9b0c21f028207729afc3f901654d663a09359264d4cee35f88c90c06093c44792950ff24cec13d41f78d7e1bcc0fb88b9252a09ea9aec3f50c3706bc36a84ee8c2b186c38a8614a6b7085c295535990d221b4450889526af1bcc38d8616a6ab17b43338704a6a74c9c94881c6a6a3037c221534f8f0603ea9a6c195038d4d2e05380d2a693071c9a3d2910a554d1636484eea68718041c98444a6831d5c403533f8f421e4a99ed3370a5d0ef61c983bca67707c418753398a564cde43788988f0f1e1c07d533590661df2999c60704f94cc60e3932f81fa4cb63c187a2a657210c4065319907a4c62994c6bd09c54b7e95486f2a5b314ac37992cd914221a2964d3272587484c07d52c191421bca953c86f0a554a6643a8866a5271da44335215843a030490a852aa513017c030820ea4ef4a240e35275a42a4c9a933c1fb10f1226e07c86170f0f1e1c44d525f8ade4c5292dc0df01f549263a1922d8a0614aa90ec80110e5482608e863b053d21fe2b7887e91a7011c92f48d186ea4b22467c513249123361dc92de9197085c94948c98e824a9a463c56924cd22f620b92c29177107496048b780664b3212ac22904a922d61ae92d887070da41c148af86d24a62272c51509c9229e1b5921c912f010492d4871807a49d2432c74b24ed2166115922c84f70d7413d43f386da0fca1ccc36b07310e7e1b5839e85cb0d6c172427d86ba09f213bc35d04ed0fbe1b683ee84f30d7413c480586e648221bfc36906fd11ce1b7847287370dac1cd439d86d60e721d0c36b074111be1b7846e88e30dbc23844438a32110a3d4c8050f51200640288008fdf20143f747d9900a1f623cdc8050f351e1e402878683f721c40fd47a590e21e9241cc8711071208e43888588f0b21c43c2480390e2208a3ccc8710f31002e401800a8f7f200c3df477b90061dea3bac8030ee91f8e40187e28ecb21943b2486390ca218a422c8651089225644b8894906f225c41b47d5912e1f52426c8af109920864578820914322f445d482f917a20ba3fdc8bd0ff51f9645e87e48f9b22f43e64875919221d23b4c8c90ed121564648854909323244244833919220ca3fcc8c90ff11f9e46487e6911b22344504861911a21823f9c88d0fe50676453819c90bf229c42f4827914e209a3bcc8a70ef11fc645b87f08f6722d43d94757916a1d5a41ec8b510791c964678724910f234c392487b91961c9243cc8d10e4921de466872490eb231c39245c7910e171a2a0c8770a811ece43a85408f6321ec2a047af90f215020fdc7b103f51eb63d781fa8f531ecc0fd479d8f5a07ea3b4c7a903f506763ce819c80171da400547658eca002a3b0c7610015)) (q (ReplayFast.packedGroup 6 0x563e13682c10ae2187c0dd958f025e17dc95f86d91146193279bcf371e52096c183828b0fb6227432686d90bee3e22a7dc05d046d3df61c3838b071a0114025826d0be63c4a1cbc387001e012c0228105021a3c14134825f1e0e565c7814387808a012c1c38105072d0e1e022804b070e0e5e1368f1304be173c78143879efe53ec2b882c1008a09b4ad485bb0c3e0e1c015836f108e22943d884730c961a3cad38589072e08cc2a687b50eae025c7be95591ef5569e1c3800d0a9a126c1d782c12b5201140158f6f2b4e3dcaa7dc02b0ae20b04a7d554f812e1054aa755a9808a17342ec95a384da568612f8f2cab3f0abc1608f049eff01147bf826d1f213dfe02295a31efe0e2c00785cd080e135cad0883d2ada3cf4134959eab4301140258f15020a00acad082b51e9d56863c495a1025d568e022804b1e2a00acad18f8b2b4f025c08281bb082a13640978789102620f41f895a58a7e11d2ad1c00f008a012c78a82ad1e7a0aecacfd59f1ebd56860dd8f8aab3f09b412f8f911e5e173cacb5545aa8a0a7aacec31104b1566e41e8788908b55b43f0c8450fc156662398007073d543ea87846eab2f0c4412d55958d9213a2ac9c5cf0bed56462e785f2880b1734202558f8582187c08281bb24961e2441e847509ae136412f8f7d1e5a56362ec840681270dbc08580930ead562e1a6829eab1316241dc80550739561e3658706ab0b162ca2655838ed61ec2ac0c589077216b2abfc8472afb1e3c09654898d165222abdc5450a86111c1d69579802e1012abbc03700623bd2abad32b24c555ce3e187b6aae315ccab7c03f046555b6086862908e95426a848878aad715ec21794ee8fc70a2c3f187b0aad310641c140578132015c00555678eae1e22ab2c17907764bcaab1c011003e033aab0c041011e557e00b80ceaabb102c06854ff808253faaadc5930b7155662ba85b8aaaf53ec45255558d36192aaa9c0110032023aaa8c011003e0332a80c42f2a01553e26c83f0aa9b0ee4a94554b8b1216aaaa4c0632a61551e119939306fd55162aa825aaa871acc2dc554189aa187c347864aaa7f0adc119553d80660e0494d8080aa77201c1c055398066204440487752432020c17e92d0aa074c94a818252aa6f1dcca9455358a9a17ba41bc837109d54ce2a1854d0be554c6021818d07c2023aa97c155290654b691d817e916b531c3e788b4aa5717349455523807e548c119552980aa020aa93c69b153d48be01d8179245d54962aa866eaa471edc90c94d6aa4300fca8fd3e70465547602a81790105546e14d82990a9e0064120551990a221e2a8bc031055e49caa8ac00d071d544e2e283eeaa231ed411953bf8a9a10123f6d3bf0fd9543e4218818a783159c9e09272aa1b00c4939550b8ae20abc11955098a3203a40fd54e182060ab4a7055078b3e01bc120550580760ad40bc94e0aa07153400b8240aa03173494154ff811e53f600b80cca9f71efc11954f9888e48c21ccc589073153de25494f580ca0ebaa79c09f0b8a0fc2323c7bb111a191aa78c11d0c760a82a77c5cd0bdd0f761ee94ed808a0e3aa75c57907b248faa74c437071d539e096930d0c955396318829aa9c7029412954e1825a490c93954df8772162402a839ea9bb00ec09694dba48608caa6cc4910d6d535e1da858925a1526601f9498a9ab12a41e794d38b260ebaa68c629021a11caa67cb35299b2ccc27a8b3aa99722343dd54c9a426529aa63c6030c2d53161ac86bf10e9120624084b4a79318e49e454c38d7e1bcaa60c0bf042a071aa5fc6750d394f3607493cca8574fe4376524989ea1af43a1821724920cfca155437843a037ca1b852ea97b00c42b882b7245f020c9178232a977014c019808325360df2903c20f022e481aa5cc1550e8e52de10d94b582fe1e54435852ea96706bc36a84eca85b1d0ca1654b1832a52be35f830ca95b1a2417b54ab8e8613d429553e9843a4fa2a54c3850931529e10e852ea94b0d0412793b0a947140c0e354a182aa19d4252549f886a17d2a4ec27f0c7e0b52a4dc611112a1c92a4cc57307014dc619c9370a92f21ac43688ad112a1a9438f8610a92b1fbc4395493a42200a414782f2a923180430b548f842e065c27b9348a9030bf4a4042e585fa054c33b82e4a91b4a846a985e71a2d522e2f186f4a91305b425a548789ea2c42a42c6bd25b1520e33a86a0a903054ca3f51a9a02222f48d4841d23b9045e08d8117041d2fce27f850109e62fcaa3fc747273b086c9ce4cc98d7e1af4664547d8346083aa3dc1a3065151e60d283fb09dd4f7603e93dca8ef2df427a8b6ea7b30a5c9ec5475a73650d401454738e92178c35e84f50de551c611092e0a8df06849afc0eb26bd51b6127936ea8d716e41255469814a519a9ffd3ff06fd519e2e78256a8cb1fe4187546383464b8aa30d417035e4dd4194545f8d86501a5d1c875174549de10a87850f4a49daa2dc0bf28b5517606f945b842a51669249457a42603e2a2ac3af08a94f963a4821d27c9514e09b8145005151464218474a7af4f5c07c538f843a4e3c07d544f8082032a997d32f03814a4e2898155252614baa1fd43f03520a62a26c0530471512e03e8180a87f0794a1f829aa893175c12d5447824a084c0e25445842e4922a21c6bd0de5510614f924d0c7613b2a1fc63909d9) (q (ReplayFast.packedGroup 6 0x187c23a81051bee042c07f8009160e11bc0aa880d10c220443bd8d650a36144428e8521056e514437086e90c8639e4ad884c91a8e34a410d850302fe2fc43c881d90ed2371406f80c4ab630a8c6fb8b0702e2146c28f851d0a4252dc2848cef03660edc0a78ea9001a0eaaa28c861111a15bc28394b90c892c1ead88ebd160e16f4a288e8f081e3b54ae48ecb09b2000cae88ee50c3e11d4004800507e220941c155d1ab923b2c76a95b11d7a1364a288e8f160e000cab68e452ba237dc16495d28007103c2de88411086209c40683f100060e0aae9d5d11bee51447478ed52b923b2cad88ebd09b22c1c20785bd007e0e0c4038813107a0fc4ab6809f1c8a38cc3188113053e0c441358e78aba3514474795c91d9656c475e8b07081e00f4082838310221e3c09682b51cc5572658395b11d7a5144747840f0a3e14741bb929d1c8a12246fb803d020657241c1545189223b942428ecb0c3e56c475e84932ba23b546fb882909b20414a2855d1890a3b2c2488ee52b623af458385bd0bba1ccc396851d1daa1c1420984d92a9e1b946e284331a29536e2de841309b20faa599c51f0a425742583cb07166612447474b33960e56c475e84951bee3b5401e840d166615cc9314b33960e121c76595b11d7a3b5426c84951bee00f40828b33099a3b844038811107a1e3c23a812d0252187415181bd257a39e2583cb071da91d8e3b1880c960f2c1c6e28ee11666574ca6d8e8f0afa132c91f54dbaba656c475e8b330a3614741bc840d29b6051c0a095d52baf31ec5cb84f718f15756aea8ee4aba73b945838dc51dc2102c21b8e8f0ade536c01f9263101a2234ae995d5856e398aae9cee1160e37145998147028256c475e851b0a3a574c72295b71d96187c26c864d173a140c64455d38e66082413f86210c9a1b643748e7906ae51a419554db9d1e3b9428f851d1bee126401e924f06ee4a744088e450f1e040c158812c960f536c58384871d952c1e24884951daa56c475e84d9166602d410493611d1e00e404b836d160e147c28e85211bee06ec08284cb17b604a45e0878907261d5c754804f0755574603283c70755536ea6d8ed4ab9f104493155c387ae53b2a6dd4db006a00e4ae18df6a9b73b94a6d84932b9e122476555cf9dca3a3c2b7949b10221dd4403883d102656c475e8415012e2ccc583861f09b20fb423a956d01fe39140a3818d09963644ae68ea9072654a2ae6c20d0a3e1cdc290930907520bd42a7829ca9b737dc0dd85710582536c09855cb8aaa120aabed57d10215726408878f055a04b2ad8c51d0a4256c46e295c788524a5aad8d5c52b6238caae2c51d0a4202c42ec8408ab6356f4ad855c389263a3aae0c631053d56fe77095bd884e569a24ec49f093a10fc21e926681cf005c06540e381c6039c3ab55bb886a3b82adcc5cf0be156de28f851d1b6d56be28f851d0a420ea41d5854d002e1022a4dc41b24c551de0078408a61b19ac3844b63a61a1932599c7330e5a2d8ca3b870906a22cca59cc2f305ea0a4411f855e96672d8c399872d28ee1c2438287370d6e3b947318ed51aca146c15b8b390d262cd43a385dd0a2214742908b33165e13dc57f834d16522cdc3618601293551de396873716c61adc7728ed50a361474ad795b728ee56e427a8643166556e673182b7167556de5bb8b350c862dd2ad7ced50a361474ad78b0896cb0d3c0ef4b639daa146c28e8b6316ca56dc3358b09961256e45b5850316e156e627b84fd16ed56de5b18b652b5f080c104834f0296077a5b2ced50a36147c10182090a3a2cd459984f509ee2cec57f865d092a124424384d51bee077c7478ecb07661c0c08292f30ada3b825b1ce63056a12546fb4b078e5a146c28f82030a3a56bc5b18b651daa13dc27a8b0716d20d4c1b255b59b663af2918c51d0a424a5c91895a71b8a56ce71995b184ce3b829e3c0e9278d56be26595aaab5b10c46db8498ab57146c2908464ab530f44ad15597842e36ac295558fa57604a26d9c51d0a424a5cad38dc5083a3b823bccee1083e3b523b7c7790edd36ae99b86189ad337146b485651b6636acac78d9b007a0e04408878f1b4637040de82bb025d368e28f851d01fe04140818dbb1b4618ec241558f9b8a36cc6d58d690aca12542448dc11b9a36ec374861f007e0e04406888d057a19326dbc377253936ceac7803f1ad215941bf88071022202441e87bf2432565c3478db32b52366c6db8dcd258b0b041194db78406082428e85210e064af42aa862f0c6237040ee8dbb1b4655b426c8db7081202c49628356ab530a8c1194db39ad200fc2b2837f102212546e687bf04660adc6d34d9d9b664c246ce558f8816569cac78dc0ab4f147429085cd080135a628f852107660eec1da8d691b66568e03283aaab2f159428f852129ae36cc9848d9d0b1616b41d983bb075601946b4558f881a106c6db46f58e861bd2a43c6d5035e0ca2313c6270d7e0a2a9b2c06f26c93dfe97b86a09efb0d2c9714b099612521c5854f378a6611921cbd3fd0b550e3628685090dc24e721c3c26d04be3cdc01583971efe3df413482c1070e187c1c5838d00920114025800f2b1e565c95f924b1e52096c1888f0eab2f15c4451864d0db217dcad195971eb93cde01583971efe15c47be82c1070e187c1c5838d008a003c136825f1e6e) (ReplayFast.packedGroup 6 0x1cb428d851f0e6e025c26c846f08ea001c6ac838d1b2e06341f08d718d6e13521c6c809243220443df8775083600e42b283bb194249cc2d5838d01061d1417f952e9ab314fc3bc8be51a52106c01c80570aca498c403883d09b211d4085846f02b203fc0038813012e0fb43b085c5101248644068861111a20443bd85bb0a7637dc6ac86450c961ba415b8e1b194235cc6bc8d711c160c44007825a994315946504e1b80ae1cb439b851d09961adc6bb83bb19e535662b29263101a218440887bf0eea1a6c6ac81711aee0eec0414d598d2e1a6c347851b0a3e13546ac85070c8649ca6acc3b30a221474a5c8a5701be0874297808310ce35643b44df7812e146c28f8073008606346fb8e0b8c8a192c37082a3029e06cc062850901be4e3a6fbc68f1ac934a602b8e831d3234a434d8e4e90570db4aa7882b0f5d357628f85210b16162469dce0b261239fa1c6c1b701e60e340624d299d321224743861f00ae158c6ae85111a5234ec29d8df7113f486c44f4df78c960adc7274d3b89b2187c2b1836d2a9e20a4415888d10861ebc322846f08ea16142c385890dba1b840ac93a69a533a642448e8709b21cb439b86b71a5101661b68761021a0162694c3b30a36147c28e85211a5234ec26a8393028e04dc73f8a9f1c9e57341548e3c89bf137c26e92669b8b147c2908e2126123ac26d9c113053d2f965f284c92b5532861dd85ac97cb1de475c80571dba2f942498e8b0822158c93188092432328434d8e5e9b23146c29084629943015c7458ca11796158c2d64d6587c21352650c51b0a3e0ecc1dd84d5031a3632599cd8d16663a925f2c03909263a2a5e5c51f0a42162c2c48e1726123a925b1c7031ced2c1e381959290e31d2464c485ba66e185a2e3c4431072171a3bcc49504da1de46fe4857899211923bcc77904d2377a3bcc57b0e06097cadc8dd48ec31364ab646e38922378a031c63102260b2414f405780c6371402b826904be09b473c8e331dc219ce2e786238af609ce38185f080c7015c28e8521090e3b2c76a827300c613643bc427380ae12546fb8b0702e209cc1d98e6302f23644200c041011d018e02b84951bee2c1c28d851f02e209cc1d984d51cc605e46c886650ec2083439b851d0a4201940318ea905ea0e4c65082f9190109ce02b8ed5090e3b2c3128ebd09b2189475e84011d1e015c24a8df7007a3b54339837d100e20f44098b070ec205542438ecb020a0da46b2851b0a22147423a853f0c46215c07183f1013a09cc75484a70792214c677821b0f51189628e85212b8d09ce02b84871d96100474784951bee00f476a867306fa201c41e810508ea0da4408876110ae0e5400586250a7214fc5838d650a22027c04e8e3304e63b842bd84352b2109ce405888b101a218413985090a0e084c371849c84e7086c139849c90af015c2438ecb08023a3c24a8df7007a3b54339837d100e20f408284750a7e204c28e85211a060fac2148ebc8ec3147429087610ef3571c75e476f8d3a22b443b476188023a3c02b84951bee3b5433984871d96041428f851d09b211c468380032b7519ce2008e8f08161034ada44018922015a1c6c76f010109ce3a487430bd108ee02e858d073901de30f8b632495015e03b8e8f00ae102c6d98ebd081a3b5203bc05700ee06d46e2407780ee3af420a8ed480ef102cad3877880af015c7478077036b10cc28d852107a6117a03bc0571d1e01dc5998ea91b8a147c10182090a3a14841ed848509263b547658df703ba06ec0da8ebd09b22f6c5f28393178106d61ed851d0a4206d4200854529d906d6ae2842b2b6501de02b8e8f00ee3af476a8dc5040608242498df703ba06ec28f8521084a0f4c5e58bcd2b5e2ef41c98ea880ef37146c8802d00ae3a3c7728b070406082428e836d012e3b541e9848509263b2c6fb81dd0c3e136408281bb178211d403b805990861d8202bc03f00ae0164090846906f2126204cd2f70d49016677280570c3e06d42b79263101a223402c838d0c99016642b8df71dca015c30f81b50ade498c4068861100e20f43e0875906d22c1c0b88d650e661cb428d851f0a22147429082a305fe190c76a84d909b63af4ae292311c6608ec28781b3042601642398d3f01fe1c142f59477029d01660aa867508d605fc3c888490ed2129c04c80590ead08ee58394b90a36147c58381710d1e13541d9874704363594288852108e6001c083817f0f221e643b488b30d4a19cc33b839f1d524c2470d82730475215e77280570c3e06d42b79263101a2234322838d9daa136437295bf1d79015e0da8ee50ade498c406888d100e1f6c4088b071aca147c288851d1d960ddc94e8e4500ae12246fb40578c421e3c2b78369056221c4081864d0c96084c0cb862705160a2427e84e30672054c42b885b0fd220043d482e500ae4ec20dacee50ade498c406888d10221e3c40387db06d22c1c6b2851f0a3a0e347658377253a39143108ed5091237dc15888710206192c10981b505125144281864ca8a3146c28f85110a3a148469c8d2702b65284071884d0f390e361c68ed4a643055410d8743264214aa1c6cb071dca15bc931880d0c3e201c41e846f08ea04146fb80ff02aa218440887bf02e25144039804304660a8c15b814f03660e32a28c56f24c620443df82331b2215bc9318807107a)))) (q (q (ReplayFast.packedGroup 6 0x8ca5f2c7a92b6e16246ac8ea10f5e10f401d81050b161b8c29a851b0a4205c4096878b257e20344518be51b8a12446ae838124c60ecc205845e97cb14d429e95548f5f06343bd47a98f5e10f401d87a897b305e42c4858b0a6a14f4ab2812d1aba4afc24888a32aaa37123d4c7af087a162c2c486e30a6a160c28f852104661ef43b98bd9261235646b781790f512f662c585890dc61ebc21e8e3f02062f64a82879a97b3162c2c48853848638323d7c20d0e6e0bcc2c585890a6a160c2d1812100a21b043bd8171031a1e6c01882330f7a1dcc3d48e0d0f5e0eec0da8d5c8f5f020c02782408f53147c29083a925460ecc02780828f37147c2908d81261235ba3bdc4950b46162c2c486e30a6a14f4396851b0a3e1cdc6e286b70d36135424983b31aba00fc98a4779856e1b8e28f85211ca64c2470246c18a3e14846ce46258c9a00fc98945c38a3e1484ad145bf892a016a2d5c7751039137602d80510a76137202dc0511b36016c6fe853b886a3642292c57d009253a20abc6d90be9016e0288d9b0b56015c0288d9b02ae016c0da8de282af16fc0ab8dff0a4a015c21e856706da1ebc407853b1bc600fc207837e8a7701440da8d9a82af01446cd80570b8614ec37185c30ace1474290803f02ae1ef4407837f0816103c94b8dea8a7716fc0288d9b0a76151413088591ba9171e28e8521014e10222dfc5bd0b7e37acae28dd48b87016c371453b80ae147c28e853b1bde0ddc94e848b1bae378c2b38df308320dec40887bf007e08cc1528dda8a7701446cd80570dc614ec2d5c6251bd514ee01f836f0ace10f4207837f100e1ecc30e86291bae16ac29d45c1814a033a2d5c011053e09841358dd50622377a29dc567087a0dbc01f840f06fe201c3d9861d10124864968826104d61a3c6ea8ddf0cde02941a980ca8a4b147c28e861f0c4237bc6db8dd689bf087493a443f887e2ff226ecd69092e36ba250d3fd25a10fc6372864487d3187c325405180a257141f483f088db007c0a7405b80b60ed46f3443f9a9a13dc6a943f184da097c71b43e9ab7a01421cac113029d0e36086828a84130eec45741b7877654e20acc53d0c95055e15192728213173c12d40e38eae11b43d9405b8a3e14841d983bb075601946b64051816a015c28f820304121444290877900a237cc6f58d5b03ba37fc1b68097082a158c0718de30072526c403881110121f0440987750ef6486421e805b07e217042e181091bce4c246ac8dd11ada014c1dd86c10eae4b44041823902ae1a4434d86970f3605fa084cdff1be6378c2b180392936201c4098415012e02d4101820903ba016c1f885c30b820fb421e875906da147c28e83b5087e0564084839f19ce01541f08d6c82130ed42b180392936201c1ca81090ead056623484988213056421e85630072526c4049219101a21846ad851f0a2214746f78377253a375c08481b70cea4b420dbc4a510a621343d48877036e1494284405b887a158c01c949b101a2234403875906da356c28f85110a3a136426e8def06ee4a746eb8621071a1a4434b87b30b820fa443c885109be128425283b500b60e7226fc51b0a3e148469184f717b110f628f85210b1616246e893091bcd0e3631082af0c95038e6ff80e300ad08de5ea84f71a31038e2b184150a3e147429084851bde136430f83d301c6379c2c4882b0b7a37f42188d071a060e4c66a40e38a3e14841d483ab0a86160c006838f105610c42de8dfc80a3124c5f2877900ae122469483690aca00e420d80e300a23ad4761861f24c6201c3d9851f0a42162c2c48e0f26123a72028c41b0072015c2b283690912147c2888521012e171c6b08ed10a760eec45b8051100e204440487590f82204c3ba877b24320fc41f786c109ba0e3475093091c26162c0299585046e52ec2d685ab0cee180c0a9869709bd0e362c48055087a0e322e3c41b0072553c41292628a77015c2b284890a36147c6c4818d1ab2498c750880924320f8426a868f29ad038e5f287791a52015c244853b01c63ad476885c10b86171c6bc8d888b8f106c01c856524c6202490c88110eea201c3ac84891ac2146c2888521077611941e48ea100aa0e361cf85ad01061a4434b9519294101461dd856500a2335a071c53f17ca1de4694841b0072015c2b2851124c6201c4088759107a1dec1c68d5f1d8638846c283bb01c611d40048007020e042c2e386050d8220ec66bc0f12a7920ee41d84428d83106c01c81b701e603122e3c51d0a4256246fb8ce081c70eec6af841b0072159493188092432201c3e087590a76147c28885210d82136c07195891d3a4c2470780532b0a08dca5d85ad2a7a16ac33b860302a61a5c07880f324cd038e36083bb1abe106c01c856524c6201c41e875910220da42888e3319d211ac66b80e3012a171a674c51b0a3e382c6748df787923a7266bc51f0a4211ac6fb800b1d3a014c9848e0e8b8f18146af80b50a3614442e38cd70992346434886971c3621e2719c6050d82106c01c856524c62034446853f09ea1914348869710ea21e44338e1b03d614ba710c7791af1171e30284390bba171a70dc83908851e6e3cd88869c1714fc29d95989bef11ac1ca87569af30f840c6872d0a36147c39b8d709ab3147c29095a8871b2f943bc8d29083600e402b856524c6201c41e853f0a76) (q (ReplayFast.packedGroup 6 0x2a7c17c8a5ca9370f7c232548ba9162a7c62d82fd166d522ea4582ff05f62cfaa45ccad05f22de2a42ca4f05fe2b2aa3bcb6707262d829bec0a326f951c6022808ea8c3018425a54518bc6179466e529b835e0caa042d29b010948f633b923d1cf13e3e3218cfc9eff05540a98ca48ebf190c7bf852e833b190ca4141279eee3e3c1da8f6c8203190c39f80df0a32086435088b311521e6441c81fb298a21d40bf81810886040404e86bd024a049c03a819d0ebd50060d781a506ad4ff603684b1075d4f8e189829ea7bb054ca0053d98e7e190c35053b18cee054c93353a78e8e4e4610d852e81cf0034073537d83a2032a9a5c40f115d48ae023922aa4e31f1c40d9270a677113403783ac9e6f003c79b481f87260ef42538849103d4c5639587350cc616d435b5313824a52d2975c393094d4b6e089829ca58b48a40a752a387720eec8d24857898a215a94cc6c3253148ae0ec922aa53b045c2415297828e0b5a04cc0990a5d4a4e33b86a4a4eb00cc0409245a53622ba918c8ad112548be43688950c21486eab3812e9e6f005c0474ee588924a2a770c15527393b5603283ac9d971884081828a9d870e5c1bf4ebd815a095a43fc36910fd3ad610d92929d6308649c848d18ba22342756c5632aa90fc62b483f09d5313d4a424ea18076538245ac60311693a762b295229d2b01ac9ec4e8f8e82522a741c217294539e610c93dc9ce31b54a304e6f866e4cea700c58f1c0124a610b89289b3708746cd4d6f89ee35ba429c03b10a5398e01c95ce9abb15946ae4e4587c23cda720c039293538fe1a0937c9c6f15cc1bd4deb82d237aa341c03f2aed120634184809c670ce4a584e2d869e51c245dc369117522de1b488b69c571d3c96d42098aca0822710c049085a4d2a70fc5652add386e2c785910e750f762bc83dc9c2715e491f42e38cee0b8a707c4771c1b06942764e0b8aa215242dc4e0780da0eaa702c20503fe0772701c5d1081138062e485750abd37f62cb83ac9bef01a41074deb847a0bd26f3cde7055e0ab48404de7a08e0b048974de39bc644dc160904a9bc70abc156909a9bab46948d386e5234537469e4829e925313dc2954927924e24a42af4daf90be21026cec6090abd366e06e9457264d36262f187410c2d3616052825a9b031cac39887049af308841b24d6f832e35b610b81c69ad31d1ca41407780760b0403b4d618c420a226afc74704364f8ca504d5d876a4c726adc4f516bd353641e84729a7704140818e4099d3147c28e862f09051e6e08294dc86d7168c2df84910f36159c2438e87020a0dac6d78ce90ece0ad472747e38c6219ba3b3c03b248a08ca1b5c79b09220dac29d8e9486d71e6c2488567090e3a1c26e836b087a1d9c082826d04c209ac6d78e2b1cde029442c82530b760c1c1888e3d0c520ab43f14d0383b24bba674c1bb1d151e6e2d185bf0f3613741da8565007a0e0440887bf10a51e6e3cd8da704d2392c136825f1cce19cc71342738b9e09ca5ecd483109222a2429c2b504651e6e2d185bf10a61e6c01e84dd076a15941c08809243220443df843d0b5a1a3c5ec82331796335e15a82bb1c952f6626e83b50aca00f41c088110f7e08cc15a8e66979715ec95e87030aaa17c2429c4dd076a15941518767007a547a2e3c7b30b76171a3d7c747291d1e6e26e83b50aca168c24a805b007a0e0440887bf04660aec15a82ad04c238ec7138e4b0ef70c44a71477986220d5a399c4d92b4a553a360c01f0022032a29ac02f2a390afe15f8bca89bb168c674805b09ba12243bd44dd8b4633a402886c110a61e6c0188567087a0dbc26e8dc50c3e14d439987b30ef11cce2dd85c719ae3a7229ac4dd1b8a187c1b78ce90b46016c02886c1008e159c429879b087a1ccc396851f0a3a14849848d3b2a02383c5ec87b30b76171470080a504b614d43de880f116e34a42be84370bee034c1a687088a6b214c3cd80310ace08cca8b82bd0a6a0c443d74bd990a61e6c01885670ef31ed43bc823289bb0dbc67485a300b6137424b8d2889bb33a42d180510d82016c429879b0062159c28f8521116e137440887bf046634ec9848d031d5a1ebc13081d917b134ee2d18ce900b6014436080471c3e09841358e010f5e076491b4d298a3e148469d4ce99a5204140818ce90ef618ec29a4d2990a61e6ca8286e28f5f147c29087ae9a33159c15a9505000e48ba429cd5910a5340e15986e299d3147c28e80ff020a120c3bd4ce183b2500a66bc5c510b238b25f2c03b25892f669778e2c8a6b147c2908534887b16242c585a30dc62f646e285bf0b12162c37182b508792f6615b843c979706f43748076911700ec09647af9ce24c2470347a9911617a229ace3f2612380a21ec58b0b121b8c3d495b7087a1e6c29a802f0ef604145ec477b8a3e148470993091d4114d629a87678b4616fa29ac58b0b121b8c39687370b46371435b869b153e14d402d81470ef514d62c585890dc6371434d872d0e6e168c35b843d0f36146c28f8121005e05e497584d517b20ecc0038767010510f62c585890dc614d429e872d0a36147c39b85a30f5e10f401d8be51796371435b869b09aa0ecc1ed93151ab92f2e3d495b70b12356475087af087a00ec08285350a7a12446ae8cd70f6a1ef441e92bf101e11d4097926309f62f2a66bc03b0a6a) (ReplayFast.packedGroup 6 0x481e1b992069077146441d56979fc63f6c1da8fd8a8c30194a305667acce567a6fec44d1bf95a5667b8cf109ee2f1298fc7470a55344e10d931e846f08dc6894ff3ad223fcab49c26d1f7309847dc569184d65a42ad0d5a120455a4613682611f6d5a3e7f8825f21c55a363988735096a0814276568b8a0e202e42f880aad1302bc27381b0aa8f15cc01f9546ab2709741348fb890b71d2442d95929947054c0aa8ca2a6731d2499c8616ad0f1664306568584c2435a229c5670772015422956839fca097c86c567584da59d277ec597089a183277bcef7076a3bf28e8c3bb076e4742a89c09f2a255a0612e8eecacff15f4af353e78ae600fc9f3567d8ace47cab3dc5670ada15cc8dc530d86a24c32b3cc6210c9959de30f864c87df20941f74529842e14a2b3ac2611dd9568612f910aa4df568477f4453806249bc11940d588a60352b39d0f304ba4602042c8af00660212b38c03b1e1159be2b68232acdb3d748cd9181006608249c99272acd70984790566984c24332b33c7491b5559961ef824aacc7051c976434b86960ca2ae8d5d109a932ce0cb8195196557f617e95fc99331d2410d8c98acc31ff43ea93c6a1cb09b47f84ff39fe6097c872565f849e4f1ab2ed59f0b5236aab2dc5a90c315966ac99337a66e1852b2bc24f04f159561db9004aca7052c16b56518cbe1ada59cd5ef167157ee97e95fb25c5576623d84d4a6935764379521da88a48749d751ad8af61f8a3afc7470ebd200622880ee8fdf0d6433b82fb0502221c3f7880123530b8c0f7830ca02308749a448bda02246a445e841f083646b2969d2cd25a54d2605f85012691040617f867502aa0402b27d2092911593602e8238a477055491d9482ac97052c0f1522d8e7e48b240fc07d0b5219d40aa881eac93145c33a9266910b1e3c44247eb8faa1faab23c0410199591682882ad22214c5e45086ec8e731ce4b1b9317048102663a38675013101a603484b4ac270a34b098326aa470174a915643874e01c2552c675154953f600694fcac830a4431e438d8c420e329fcc50327f158fe2a985590c194a661ac9298ac7b104483a563b8bc24b62b1cc631053958de0359616ac6b14042798bee994b19d433b8ca4ac6737aca49563198ee31cc27a8c70ac5f165c1d456298a8658a2b16c01b002e003411e921100e158ae398872b0cae1c1aa51c217294558a62a2860cac4f141427e8d0e98af19d462b56258ad649d2b0bc7310e721cacb0b56238b523e1c8e4d1c9076e46cab10c0a30142083ab0fc0490195497639c9607261e4972b0ec11906260a62034c06907591fb633a83930fda129ab0dc5d304ad5866056820eac2f4b9c120419f843e04fc97481df0116021c0cf81a1005208b4166561584fe49eab09c20505e55846a5084692965583e27f852aa533144c94c8928918b1af427e81971189583627f84f518f135b632187471ad9233e27b8197119d582e1bb94b314554ddea59937526ed582617e8c00a68f140c9a38e82ac0f174c992560580c205bab01c5e30bca31fab00c217032a567c90e830aa677165c99d55ff8a9e155430648c5838a231496955fd82a619dca964ebd864a3af419355fb8356095aafcc469294157de23e83f509d157d6023814eabe717242f855f183460d241468326abdf08a411682f0abdb174c42c55eb8e621cac3844d6d9ada14aaaf4c58f0b71579e2e485f29b3b182c6ce41818432060298fd31f02f94c4e00a802301a546fe23e8e0ca343054c10d82f926251c4e39587350caa1ada353c22d06ee18ec2af46a38d4e1c4c3514f6f9ede46fc1dd91a0abc31d0caf055e581de083aaf1c67725260a0404c88a903d21f9c17155e189fe149a6b6c86b10d222b445086a10e324b4a294cd6d0a51577e10284b4abbb03a4308c15b0c21576e35e81970de2576646281c4abab1fec3d553f9a7f2530a308c3930cf21842ae9c1050ecd574624284b4830301f40c0552daa5a1a82ae7c3112649573606080bd170957263c287feab8f1d1c29742f7803e0064077416d82da0bdaadfc2130e7e140c37ad3f90de9378e6f18de7077252c2adec15b094956ee22e85f4a6034c042954d6da52235b22d5c05529be16ac04055b586860a8416955b3991e520462d526d8e561cd435b4835868e0d4414f4803a4e253a2308c835088906060aa95b324da06021dec7450b52184440183bcab670554ad755b1851a3df29a6c0c30a024d323b6c15305c51d6e040876d0eb54d3610b833526990b963a382e4a67f049499f55af8726569e33a84a6ab4b228445542e584360b92acfc7490a5d564e3a48526a67f084c99f817e8fdb07d422242e58fda0b92abbc5892781559e01f9262a45348a40b7522f8e9248bc29755658cda1602a02d40502fd555633683890b0148ee91d8180a3ff47fc7f28fd9081e3f72a9ec6eb0dce45baa9cc47709a9548e2c683a0aa3f103c1c1551d89261214849810523c53b962148ee4aa3305b417a480390062262a8bc031006e3bfaa7dc74729f554061db90faa39f3e348dc83b7239d53ee10e852f242603d2a74c58d29f54f8e08c93e2a9c341fc1dc9098a817065ca059442a16f42d41db90b6a963567c78a82ad1e79072e18882d2839307240f381caa947140ca2292910395292ea5194b114920bec52554b185fa0bfc54654a39556))) (q (ReplayFast.packedGroup 6 0x26c6e0827300a2025c2088ec7115e2d8c9a0409b96663ae41f18d8d1dba2c1c7458573007e0da41458d630a2202d429d8ed904d64d2c2078e77100e20443ba8b632a8e020cb1282a302e208649158df31d8e05cc3ab809d01364f5a5b1c05306d6091470b4b3385165714717826104be2d8c76c956b1b810f8e29083e31d4a147cad443e396660a2c1f1836b00ba015c21e8edd160e3a2c2b9921f1c6e551c40388090f82486411c85ad05f6397a90fd5c51d72102c2088dc1014a49921f1c3e32b5509ce145857704da097c1348ed91c5e09cc73b4edd960e3a2c1d98edd1b1a170c75283b50492015a76ec3b30a3e14841dd83b700ae5c947524b07851615fc76e8dc104da097c1348ed91c5e39dc2188b069dbb0a2c721c57f243d0a2e1458b339c5e098412f973285173b742b895c51d725cd4b3b803b05825ce46e0826d012e3b641458e8b272a398a145c5cf058200ec76393d90ae25444ae28eb906da1f6c3ab828b04aa385c02e805316650a2e18383110516390ab9ccedd2cee0b04763973527b202943bd8e432e6e1f6c145830704a55cde160803b0ae25442b3bcedd2e6a5ce402b97370aea173cae28eb90ae25cc42f986d90a7637042188e8b2cee0adc72f5677a7b21d8c73155578ae2555cb3b5737ae6a37cc76c826d2e6d5ce66f985a300a25cde6818dc0ae6b39dc134826b2e67370429d8ed8ae6315d42f84b6384c209745b18ed89d8f04140818ec6a7b3188430f8ec79c8656dc76346f58e861bd28d4c2fb050219dc35f91a911524f628d4c7e70ff246a2b97c503042e50b2b96c1a50446077ab95c0dd27ad5ca603e944b01ba3242971c34725c55c9e33086530abd53e621394f8ae4b164c1d4571d835a5c72b76c0412dd95c8e366970b09dd5c86b708e84ae3f08941b2570b86ea15ecb85571d835200a21fdc3fb09d14ed694a93b4a47b0bf491e537b835e4dea366c6cd0da2157ab8dc4771a1d5c662b886e9057a59dab8bc56f1c815c56b72971383765c46414970f90c21422b86c5cb0b9a13a2b85c5cd0abd5c2601c96e5104a0dfaa7bc3d129ed5c1e28c8515013e17141f957058a2e144c66183371a7d5c0e30d8d84adbf5b9cb6f96e8ae0312146c356ff814e4992736c26b1cd95bf61e896fb8086063404756f9adde3a12b7bc0a7008e033ab7ac0a7019d21fe1cc875910fd339e28a85170a26339ab79c2c12a19339e67384c31a715bc628c85170a26337c2618d22adcb146428a96e4ab37566c92556ef8c3e145428b846e9b5f145428b861f2dd236bc23756e98a2a144cb7456ed814e00a2b75c0a500515ba63728506adcf146428a85bd07d50e6628c851707315b9604b83eca6574cacb7056e383761422b70c5150a2e041423856df9026217221bc43701a15b7602a839aadb715f4218838e851318a4144544d805a02020dbc58b00a6201c0db87c128994fc6acf93f1094d4f3607493ccadb31a0439d558d81625632a60c06f29815b5e0098021019d47de8fb8240adab0b041579044ada7149424981dcaa030eeca8050e9a1d243c41dc8f249f9f0abc7e754c18b3e0eb2a24c319289150269e4829a8c6f06549d79409298118ce31b86330e755b461608766ad9f084c10a8a50a41b4834378462b8c5a18ac39d41c7842a0d0405e81c6abef1b34afb56cd8c4204346b087e108e54e9610a93a4a66703a499956cb8cfa19ec2af56c98b9e3612b63c7532d892216442812eab4f0554ad356c5869e35e2a25c219289559463a79650ad871d24a5356c18e961c12b5fc745294e21ac43688ad112a1a7438f8618ad7b493c405850cad770d24a3d562f875258bcb5cc59b0e755ade70d85b8984b18043018c24ad6b180cb2d4e258b52180c71294bead67180c13e87cf2cb55ac630186170f9e09f2b2dc7452cb55a66127969aa79b181c9e6969904f95aa630087450b5218644498899109a5aa2b57c5a92a315696ad286eead5b05840c8517ba2f6463c1dd8f56ad5709240c8546b8452154c2a5946aad5320e43f656a78c0621d2b52c5a90d490ef630083bcad4705040ef56a18c620a82b4ec5430a9a17c2a8cd5190c313896918861895c308541a080bd28152ad62e585f08cd31b243348aed11f623f4393872f2d3a2a0e32e86b68ffb197438647ef86a25a7a334c6c90cd22bac3f78a570e8a2a0c30186cb156a0d6435c87fd2d422b8433a88751c4a219c2d48ac52d46130c57456a38436567ab50c6c90fde295c5418603096e2ba410d965d09722b12b2ec7452cb938963a292248ffb144c28b8ae9096e2b823f7c6c91c562a6411287451506180c3658ab50d8e1ae439792e1065a0d4c9928a6b049e06541878e250ffa1fbc3ea8aa704f208d49b646698d921b2c362872f0cd2295c715822515320bec553930726da05846d98243032119a6364866905fe2a641a8870c8cd31b2447e86c70e4e1cbc37c836503fe089452b82ff05fa2a64553866916715a7e335870cad3b16d42d8928cad374f1c9e6969990721f5a1b5c36b00ad04c62b9879a825704c4002812aab2f1d24acb56879a8a354c27e8bf4aa3348c434e40778ae201da74ac1151d2951e62e9968686971b2c1a5476d85fa1db29c2c607270946fe36691be9dcb1a2ca8c44818ba23b920b3c1670901518e3689478869b0d34a3140e386de038a24ec5190939) (q (ReplayFast.packedGroup 6 0x5e52091c6271bba048a98bc37306ee25cca448986a10b259c49e895b12c642141ae86bd2d4d42161b983770cea19dcbb746bb82aa19d435d46ed865a0d92091c63f0dda048a76cc3232fa60c92376c7430a46144c1b9837506ee140cbb4891112ce4deca1084e90436251c0c98205040e1cbc35c873106b2115425a895312ae055433a893d0d77181ca8441238e86008c2ab837506ee095c09183412ea65f4448885dd26f6086c4ad852b0d7a1bb2091c37106ea0ddc84286b90d7e1af435d84e913b6289c4ad892b068656fc091917d2312463400184749bbb189c31f81211bba5d3c27a874313162d940d189db2ef60cdc76c8a249bbb04843a185272e9e1d0c43488a116ca068cbe585e32f921bc419b89e2908b068c5b246278c4e052c422974f0046155c6ee84f513160d3c5b281a313b6093c12b9032a0772854a4489c29bbb0d3c8324845ae9e1d0c31f80230aae0cdc12b8b650346276c48e86bd09ea086c81d852b04ca1bb698b88688c4f18fc29182a306ee1254376832d058e3774ad4908d2092043484286bd108a189a842d72f285a086c4884ddd8e860dcc1ba8377284213a4102872f0d7212d4179972f12ae250c488896702aa19d417e821b2a591bb63a1852306e60dd41bb86ed20c2417c6ee906320ca140cbb48911284213a410d8193040a081c39786b90e6212d422a8957093a254a376c7430c7e148c1b8801506ea5f54ad49071210a0d04488895b04361af4295886911421bb42ee840f129e099421c923720755f561ba8377284213a4be9c1fd0e4e0d92be8c341066e251abe7c83525c15f366cd88f8af971bb4be4c6bf0d7a276abe3c35d131d5f161c99384af87180c4c757c1828e0b32bdfc8072f5d5ef686d825f1fcd5eee1ae896eaf730b641205575807e15cc20695750ec15ede34082f08fbb0b6c3ee8288af6b0b6cbd9c7c12c991f763ee87c32c99398e40988071cc55ec60d18322aecb5d94b6157af8ae6398abd6c00b105a0fcabd2d7a512dd5eae2a485570be15ea692684e8af4f1d0c46757a581ba238a9a3c743268d5e8e03e88f2836f06dc10457a186e20dd421c534b8ad64d2abcfc60312fd49169228082af3b033c45e579b89b253cab26c58d2c995e6635b97978e5e1c1abcac9cd2912287abbdc50309ea5deabc9c35b06ba25cabc8c5490aae17cabc7c21d01f15e3610e9457a8ae14aaa11c33728455db62f88438ab535da4bb6896a855756a4155578b843a4ce2bc4c92b26f62472a05c9bb135a1d042f18341281546a65178a3714421d048d4578786e60ddc0a981552f0b2714bc1d489142d5e062f194c2aeff239ca4488f8aefb07f41b2577b91b65d3c47e5779aef228cc3a48a3aaef31d143a38a2eaeef08747545775947e284c5218939143e207c4fc57738bc65a0abb8c22106a64b82bb6d76d146d5dbe4a1948912ad5db627b8a2aad035a047794fcf9f9e4082bb5c60110e15da6bb484fd0a062882bb4c95f09ea256abb3c1d909315d96436878327d15d8e0a58498aec30a34167575f91325d763c280f6aeb70ce4a614f8389b23e0abacc37506ee5652babc20503fe077abaad753232e0984870575384ba09ac8835751849e5d22ba7c1a528415d368d98f672e970ee48d15749a7d25d1e9c593c6ae8b3df436582c90e115d0e14683e2a92b570490481192471520e0ca82170e8e24a4435886710d222b43fc87a124f6071415382b129052d961108b64a45b086c91694950ed9072e0e582d6ae8315ec2f9514fa29e0ad483b4405888e1012b9fc16105ea166c34594f4a5b3140c10b92d895071d2c541573d8b3619fca7a55dd884a5772b9dc5c90b961ceaaf2d6212bc95ce63318580aa4b1514a92465b8ca2196c2af4c1985f23062ac3c74f2b0d5cd612b82532e67175c19356eb845601941b980412dd55c7e0ec95f4adef00f41bf56d58aca162c76155218ae65482b52c5e50a024ce2ae3c21d2b8d20de33a81550c02037c221883709495a4e954861282db1a2c0b644a1877612841045677844a5ab2914c5a92451543ea8794deac9f167c92b8240ac4b111ca6045d98162176412b56198156112c20155e38a9e151c2dc55ddaaf6111c1c7800d001e4efc1d655c5888e0eb2a9bd5370f7956ae3ac9588ab530abc15e82c120850aae15582ad05764472155d06b0556413aab5c6752d49544610a80bf2775502e27e940aa9cf1d4cb8f542fac9e495a9ecc5750bdd4f4e1409110a79f147c9e753ab89fe4b629ccd3c905414e560ca830aa683187c08294e6a6232df42828b0e88ff06a423f84eaa50f0c4c15040fd8ae6390207bc0f703d603f2914c7492bc51f363e687d0a43f0f2422a51a98bc62b82879c33d26b13b7699b93269db3178c35f824f0dde50bc9564ec7866646a275cc7531af13a960d293ab250e077c0f0842f2ded3a2e12980a92c3139de3018dab8e9236acb614e5f8e924f4a491c215273124864918921005138be80a825f22010a2608682889c2f1a6c8044df38b9a101a308c6010c2137062d885b50abd3636914820e9ac709747e14b63adaa44a41569076966717942f38d56960f15642a585ee8a77150c1d745118a9a15142dc43e38d020bca145d69321e6097c7ff42738c0e577204ec37b26223ab204ac0950ead026e1458b071d160da401f85731dba0f8c6c68b331d72) (ReplayFast.packedGroup 6 0x19bc0a080e0805b00b42638122838b27bcba7894a8247071401684cb0246008c2ab82250d761f641b284e10e4e095c3b7974f2d765f243a194a710ce21b43fc8895109e264c4f18a2503360cdc9d4484f9cbe178c4cc8ddd0c291dbe011855704ae1d0c289837506ee1dbca53937b0652219c43495a9210a064c422c7a1038d1f6635d834f06861dbe3b789631326278c127921c8edf567c434886d114222543a185e3119224f44bb85032eb51aee10e84e1921623bcbbd89050b52178cb2c41c58246071410e890e838b00b426589f91486048c4ce8a3f0c065972091c02d0996048c4af86bb08cd070e31f8498824728dc519873f005a051c1b883772e9e288428a86bd0932132c31f89f1145e048cbe397c30b521dba091c37306ee19d433b9784805b00b40e1812312be052c0e28a2f2f8628dc519873f2f8e24b41b883772e9e126425c8a210c7e285c50486bd0cea21dc44388ad0fb21a8417e89c5131e2d94b628205040e1ca490082f5141a08d499941c5945e5f0c51b8a330e7e5f1c1b8837306ee27c42d4974f09321354510863f2912145435e876f0cee27120e1c4c3024600741b8801506ea382c04784b71422070c488894b11b6258c4ab884f0b5201f44a98f871ed23dec22c840d129d070e508801d002a023c25b81c31c16280c1b8837306ee5d3c0a581c51412138424c884512fe18fc4c18a1f0432241447788f711fa1164b1184f911e5287e1b88373123e24cc492892b0b52588c22c876f09f25e7a508c4b70386048c501837106ee24d44b3890b029608644c1849894071d0439f8a3a93075d3c270837306ea2d941038a030bf6115450886031305280eba781c5108a282431f8a03143e25fc3b78eb5120a16a44774eb581ba37764c985a912f5287e48580dd1331280eba781c516ca064c4228a091406287c0f180b512fe24d44fb8a1d1216055403e876901eb1df407a497f803a00540478e0b0ab615242ab855106ea19d449388f9143627b44ea897e943f15242ab837106ea07442f888bd0872281c33a89fa94270d24a0d484586b20d7442289769413145c28a8a14838b1ae435f86bd2f9257c40e289ef11fa289451389c30b5248f2501d74f09c22d940c9820724ce280c90096c4940724940aa8a0a89c3007400a808f1c1614644b5891f13ee27d44f688ef13de055439f86750c02037c10c86bd140621e4933885110725284270844294070d744bd496b86e20dcc1bb896b13aa0e4c5018a09143e01f44828a131215287e1b8837306ee24d44998a138b52588c26c91c294130dcc1bb8f7309b23dc2501c8fd144a24ac40f8a2693ab156c2a4855706e215441b98377124e287447c8a1b142a01f42d48f832c4525ae2ad85490aae15441ba896b0726249c50e88f9143625fe03e85a91ef525ae1b8837306ea3dba427c07d01be08640aa95af269e213a0e1c12306e20ddc521896b0296126431f84c3096e27e450f8a3f0cea1d142d4869d11622254942899c824700b40d981c3146e25fc0918a0892ff243c22e8459096e5dd20e1c02d038624b451989010dda25fcbe18a2e92ff1cfc10997872f8e0dcc1ba837712fe2884a1084e90326081439786b9096a592450b497f8e7e084cbc397c706e60ddc28a86bd032e07ec9d88879138a19d4bc146ed81ba263a35dc1b30a92008c2ab8371002a0dd4065976c88d7007400a808e838706cc01180150196070c2a485570be212dc1b883750872281c4fd873f0a2e19d44bf835d25660d0c4ea86bf294a1fec43d979f140507161ba83772f11070e0d98123881615242ab837106ea17dc98988bc81c30dc41bb8498805b070c01680e1024611ac2818743042e14ac43387f9038a289c4c586bb02421bb4a5289da8eb7037447e46ed86861bb44e1922d04fe0b42376c343051a0b4235dc5030e86085c29588690f4221ac3ca837306ee189c4ed86bb02fe4c840a9903a8d770d0c17e97611385189e19c9302838b140c3a182170a5621a43d0837106ea0ddc24c942109d204840c981fd0e4e1bb40e2446b832e140c3a182170a5621a445087a1068251cc0e3890488830dcc1bb977e838700b407085030e86085c29588690f42048c220892b0386235a220c37106ea0ddc9bd891d09320ce40ca81210389070e2818743042e14ac43487a1032e071a070c12306e20ddc07097631221038610d812301c2236c49e8e5f12c503861b883772ec500b649c89e914861d1c10d81230a46144c1b3837106e60ddc24c8121029625ac9d3886b10d21e5442687a10c4e11040e186bb02fe05f417e802d139a2674a44835d143e135446794a10766038406e80e508d61d6a4f4c37306ee05540a997948d77189c1b9837506ee28acb05942109d227a410282070e5e1ae43988359096a115450f8a130d762672220c96b0c4e4e9c435884d10ce1d1c291851306e60dd41bb84f72b52582ca1084e913d20814103872f0d721cc41ac84b508aa287c50986752b4e3ad422088748c4f064c0cb94211455048e09189391486189c0a593a710da1e0c1a78b652d8a078c1039201016a284c9f4890e8c4f048c52189390c7e25ac3a3821b0a260dcc1bb899d06ba3774459862705fa2734a448a1f02aa4e9c4339509119e0374487550986ba28aca108193121e03743b44ddd90de4e9a313c74706e60ddc3508d690cee))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c3cc83430f5a52245048015004605c4013814f065a084c42781250196221c0cb81c313d22674487835d01ba02f43b4879f0381221e011855704ae152447e80bd1f2609842f88fa28387084c016819709fa511c3cf87a110d24edc0e184c52f0d070e01684c50385213e109837706ea4dec1b9948914120d0c3c989bb135a25bcbdd89ab09fa065c0aa88e30fcf03749b981c68fcb1d0c06e88ce8f5b0cb43d687e504265e4c01689cd138626844b984fd097614540cb89c1288e05543cf876901ba239a3f2c21305f2238c4db80bd28151eb64a082f912851e661a28d788f2700b43a980230aae1b2c1a3836503fa095c1944791806649123adc37506ee23f49bd88ea8d47102c2a480230aae0dc400a83750bee5e72270d2031fc10d2e397870886633fa42068fea84630874ae380c127d5060630188de81f74884ac040e19ece3dcc1da8f86805b00b4bac80e1144e14541188935121608644cc835d01ba060451984c3096e27dc50e807d02aa03ec3be8769032e5dc44b3418181c226640c0890a8463038448580e11332131c5198181a7aa28ea070c331099603841188181066212f44f68987143616a41a5446b937e01f4473433188d6382c1b983770662522400e8015011e00742a884e088d712e4198c23103020384016855b0a92155c2a88927066213521a5ce7711f10cc650d821b2eb228543a393a710da1e0c44a833114361d1c1a585dd298e261a1a5c9fb09e6286c1b88375117a02d4be6898686630dc41ba845711f2282c06f80f9292202d49d042318aae154407084c70a92156c25b8927098627b450d85a908d600b426384c3096e27b4705975906ea23e44ea807d1ef50606070802d142e12f4496837306ee52244e282fd02a65d645108901043206043c88e79097227c20c0c9010dda1454be387e70ed2070c171819b04fe0d344ef40e181c2131c0c08231099627c2118c02d01c2131c0c08a2f2f865de4be39759144219d428b837106ee16a44c78e25244a18fc361849913be062c11741818e8e00b4070975906620874a53886d0f060604118849d017a4ee41a5896e893b258c9ea893c8697087405e833b27721ebc4c54331805a5d6447e80e10302238c11888db066223ac112822e86630cc427b9482845f0d1c970418186e20ddc335814709310386016823101c208bc496891111ae02f446b9759125624440c0886d0f06085c9dc8916845f126c070822e83031d1c49440e1805a5d640c080e10696219c47e835125662894b618a20869700b4bac823101c2256c109818102aa145c3f3834b13160d743b48193032a276cad88f7d138609fc17e82e2869700b4bac80e10eb6262a0e1c95f2f8e24040cb86ed0ed103860708181046200b40aa851706a24acc1a8884f0046155c4af97c71202263c0cb86ed0f5a1f54970825703fa28bc1a592ad049e277a070c181046200b410d87470cd6055428b837306ea038409093a71abe21ac43381c30f2a213442a819709ee232c980817d2b4e0cb43a792e103fa080438497450d721cc4272845509b6233c24e80f111ed136e1ac835d12ed038633580e0838721ac3f4886711b6070c26d876901ba24f226dc1930336251c7be95b104fe1db44a141c386ba24f20c0c155046206040169759004e0054bdd814f128226b40e189b10e8e5e9446741c386e20ddc24c84c30c7e269c4b781c3136d08c6bb8802c830306041188397925a0b0e48b88d727aa24ca118c181093608be01684c3045e007400a8027004624841b883752f225e72117c91f2eb2007400a808f1c1625ac22c8924830300b4bb8818083871d14712418182aa0bfc1518675005a009c00a814f09b6070c11782130302257a117c67505fe05541518015004e053c0e180230aae095c36c837106ee05fc3c887930f3221243f288b32942569c24c863f2a5e1a8c3a2839706e20dd4118822f058640d481c840d076a0e0426c968a858700741b88015046208bc12e82c3110e0ecc1dc83b5011e3c22443c37106ea552c43e8883107a203c3b0838120dd0e5e2c4837120e20ed42b2803f072e0e020e1c37106ee1d1c10d81c32a59136e00a82a3004e053c17f802d024a06044af821b024a136c46d41818986252c011855704ae00742a480150196236c047818100fa254cb3a926f08b217ca26dcd5f024a24f406e835d02aa0bfc28b837106ee1264bac863f12b635a4459886f03f6136c98f484f8426086446d473da05e0abc81f41f7868a5ec2091d0c5055e4422016c1f7005a1cf451b402d8046155c12b8549002a00b40fb89bb1486048c49c82ff003a28fc2f8890f098627e4705808f0b5201f4b3591708e7b28fc4ce93d5121d07de01681230ab61524337802706e200541bb81f7029e12620fbc0230aae095c016884f0a92156c33780272e9e0884443836525661cf4393947b053e47e44b789ad134a26c44db824f09ea180c2f181f6910f152401680230aae095c091855b0cde221cbd597a111e6255c4a78a0692af0dc41ba88bc929f009c00e8023002a26a417f892091e70dc41ba91ff2f7a26a43218a06910f0dc41bb9766909f008c2ab832d04ae0cf419b8341134a25043ecd47b0e4e35e23b7d5a9120246a44af41238246152426380150046155c1b88375099617c406586bb8872119a270c2410495048e2ad8549005a) (ReplayFast.packedGroup 6 0x156c4898213288e049446287a7132a13142a0898c8ab725b42ad84c71319156e1a3899b0ab6190c26689948ab70d1c4cd822d045607dc49d8063249226222a0c06313121d0c27b821710e614aa031c1af00c50f9e11181dc864f1cbc39483432efa0c9a143c39310662124222871f25d506661a2948682ff19dc0a987950fd222b40bf876d0d420484a4e417b847214f414340818c420edc2c6856f00660da402982a905b659343e387c50f86206c3b9880f0fbe150411d952901020dfc6b082870c0a0f9c06f817b02ee066441d454989524d92235c32706460e5e2eb885886ef2cdc2f18b3a86e31aac358873a8587029c9bc41c5aa62494c030805f11a5070e67d8bc309fa33ba03dc03d00f5060633e85a080f7563c1c04063845a08ac36a832a805b00b47a883b922fd00b61db83b51eb5005601684c9002a00b40c0806311de25ec9ea807a830306040e28371058506061cb8015005a134c959891911ae245cb6383431222248c48e4063838600b43a98397002a018c0e287490436567c4368783112a0ddc0c088e308d621c430c890f0bba168c1a8865f2f2e5942220c56f07010e5e01684cd03860e5c00a85490e92156c0a98155262e4f54220455b802a086cacf8063005a52d49ce81250992156c23588db2ee2243a2adc01500fa4f0c4bd4549838600b426485488aaf08749dd4549af0e27c403189010dda01f410c8c9128950dde10e807d28324e7a1b3c3b92289005600a89c906ee0d9c0318905043201f473c87970f06483c4c94377805a1334499436786ce27d21bac3b51fb5009e1a882ce80473d0c1da8f4a803b0edc1dd9154802b0074011855704ae00b43a983710d02018c01386b7002a0bcc0ff836512662414311837300fa13244fa4373acd63d32013c37106e60ddca448063005a16dc4998a1b132624144fa815504325ca200ac02d0046155c12b875306e21a041b9837729120dd44998a1b1326241428b815506ba086400a937b0f261e645128a3f12c613f40cb87e6802b005401687530d6e018c2ad80270a92008c2ab829f13c65b14b2882c7049e032c2f8969121b100760168371003a0054264808e8aa310e423044db88aa1192235c1812ef6178c42d406386e2018a0e2c02d0ea60dd41bb81c526f61e4c3cc876e80c7018c49988d7122e11ac48e89231cde2444bb8893888d7018c499802d11ae245c06e86030ea61e4c3cc8939281e24421b8c4cd0059018e0318367899200b20e2c9df1202263c51789231cde257cbb88a3683871314016406380c60dcc1bb846b05b2008c0e1855704b6007400a8171011e00b41b3837106ea071435982452f6e136c78c8f651ec23d8c7928f6d00ba163411c861f0b8a15c4ac144db8ab6070c013829f05460dcc26d8f771e3a1544b2644db8ab6070c013829f054600b4347837306ee15bc26d864b0a7a187c78d8f7100ba08e42a8d5732ae1136e45287bf2add0716016846b0d02070c2ad8027038a0f8c14f86650aa200b20e2c02d08d61a0410584db038a1ada26dc01d002a05c40478063005a11ac33284da8d4759d493744db85b2070c2ad8027053e00b435881ff0d1e155c1b8837306ca188cb3d849509b63c147888f091e160a9474e44db856a214c181849d8fe21eda0e2c02d0ea24804232406380c6237c03e897a80c7018c00e801502e2023c0e2807d0046070c2ab825b11d6093c122837106e654048744277877643ea0e2c063046a05dc0bd837306ee11aca4481c309b6274447789ed01ba145c0e281fb0fae093c13b41c5833606540e24063805a007400a8171011e018c03e897b093a092a2a8c7530d6d12762d189f51cee01ee26289f080c7070c016846b2f6e05e416c80230aae096c47588ef11be01ec2ad8027053e0a8c1b98377049e12742a8903721ee018c16290ff21be0cdcaab4551854600b4347964d0f8a1fcc181449d86e20dcc3d6446b8046070c2ab825b003a00540b8808f0ab6009c1b8855106e60a84120846b0d4623ac47788df049e12743ad82db0f5b42941db90a68eb70dc41b990c3076e4302351c1c308d60be4016801d0aa20904013855b054200540b8808f00461d6c4b7897b2d8e01f449e80cb0d451d6e0e1846b05f200b400e85510482009c2ad82a10046155c12d801502e2023c3ad807d13a2269cb63894b0196093c05e8fb305b63e9a3adc02d0ea6008c2ab825b093a1d6cb62824f13491d6e01180150196093c4a386a3817a3bac16d8eee893b3c7c16d8f1688d70074011855704b600540b8808f137a11ac4738973093a250c065824f017a3bb224ec5490aae5dc44e685f11392093c2f18f2c83870ddc1ba937b060e00b43a987930f32070c95983652b52084424e86a30f5a221c487875b12024edc434890511420d04a394887a5660374376899d1c7e264a351c02d0ea60d940ff879902e2009c2a480230aae0dc400a83752e86213c0a78243019617c426486a308723c3cbd189ea8f5b1e4c01687530f32070c1bb837526f64accad4849d2f261eb40a9888723522402443c37706ea4dec183888711e628ac4678749147d23cebd38e3f1449221e48797a70eb51eb63d689c4909f1a0417a47ad805a27344e197a7097605544e0449d91b64acc24e41c3805a1d4c3cc81c3005a236c262849d893a257a0e1c37706ea4dec1b98793005a)) (q (ReplayFast.packedGroup 6 0x238e00a928c91bf0054908415d802a05722fcc0150bf100a600a80288abf00542af48dd8b5252fa199c3332865236e130826d1f4d235e855825f1f5d233e0dd96bc8fbf085c3ef48c5842e4d1a376c3370dd922fe037964e91731d14ab5489b88225c22443c6c90e0921ce2b3953e90770464943481f8ace214a40dc75324451fc605294488fd30f04aee47df8e864fe23e9c4fd2bb51f162e9925c8b570ee42d547398b321ce2313c027049e268a0fbc19b28bd00960fb97710049155e06085e5113513963a48556865f12dc4ec41f7a56607da13ac4f709c907de313822d0456009497e8027004208a4009824f128a27740fb825f04c2032c4748fa901ba09d44f08749274907de116822b004a4bf4013824f128a085c197826304ca07dc4f2874711d24eec4f04627845a08ac01292fd0c4e2774116822b004a4bf401380210026032c47496910f862782313c22b004e008400980cb2d22189c4ae88d912c21f0e301874927c24ab2313c22d045208ac19a90a3217e3edc05e87c311ca0b6c140862711c11eb627e94468c0b087cb5143258e821eb2191c22d04525eda012c22d004a05fe167849505990096012832302fe26ca191c55d045a152c01085590456004c8fc866f0ea635e41b281fd064617c406586051fe505fe013822d045623840bf8727064a1a8673789a282ff4acc4d78d791c7e24fa012c90d0f86272c012855d045a152c51e817f0d4219bc8fc89b88f8708b411482f105de1ca43b6c1ff06c905fe49b8219004a290401380dd0eda05fc4f3476d8e8a009c301835d045a08ac0318325064628a435c81930a2a4ec20bfc937004a290417e82190e8a009c12792ad0fa61fa43b6828102fe26e2012c22d004a08a411580130ea6539c0fb8d7906ca5edc49b89b912d2053c0fe89cb024a0c8c17c860520a11eb6b4994428f4f08849ed4793845a08a497d476f844a4b82350c22d2f8107de11681f68d3f10d4b25432f8d3e0cbc19d89448d3f268c19a893e8c0b18144d183371371181619e832f13cd156e1c284388a8301cc2d1824a83ef1994167416d84561a8a09fc4c308c1009e0b68971027e244c01380210ab208a41158605132a19dc17e876f0d4225b41a8834f0a82266c39f81f711561a7c2d1824b0c462644a27977283ef1dbc350896d06a2266c0fb89750d7e156c01388a10f4d1a863b7816d0d4225c23b7c16d12e204fc4898605132a0bf42ad81f712ea08b431393d312d9189e116854b0ab208ac16790cb0cd609842f891408c0b05b44b8855b045a008411480130ea623743028d791276032c05e8fa91fae0b6c7e4460591ba08a44c8816d12e204fc489822d0a9600842ac80130c0a0be44b683512d8e266c2f8893b0196178c05e8faf05b63f4a302c16d12e207dc4ba86050c4e25b2302c9910a9600842ac822b00260d44b63899b0be2032cbb94541827e244c2ad8351069e266c2a0893a82db04fc489822d045205b44c281550ab607dc4ba80250456004cbdb82f105de2654338872903fe0d94302899b2ee20d4449d814f12da065409282ff267e097c8184605932a156c01381f712ea1afc39f89910f2e04fc4898517004e07dc4ba8359117e230c45c88ad10de21d434e86010b5226044bc93a708b6263209fc22d045204fc97d8970827f156c01381f712ea18143b7896d1c5604fc4cd893b0d7e065446e87930f4a230c3d3c9910f2f1d042f186ee8f2702f474184d313191dbe30294e70d4307dc4ba862785022644013822d0a9600842ac822b0026189c15a876f0d4217c431197712192032c12f8fd48edf08b4010822b04c2178c136902f13363eccbb894028d4308b4010822b209a431c12f8ce11fa5189e11685590456446485e86230c4d18162ad802703ee25d42ae822d04562654302896d05020bec88c9111217a4af4313c261222d18162ad899513221d1401381f712ea38ac4cd86bf0bc61bbc45c87f9117e22b42a585590be204fc33b86050d4104fe116813f069e0b32302c1f712ea00841148013127638cc9d782db04be032c7d7455b865a07dc4ba822d0ab625b416782cd0cd6266c19c8626804f009c196863f03ee25d4116860512da0b5419a8627829624ea302c0270ab707dc1978974804f156c4b680271336190c4ca81f712ea08b42a5855904525edc4b88281132217c42f182b7222d009e01397711275156e013893b0c7e08b41a7814b05a9009e31f822d0ab6266c302802712d9181631389130c0a26540d9802500260a8c17f8125029e1d6e11682af2081189e30289950ab6266c0d981f712ea08b401082290456004c715896d25f625c417d8281217a097c0658fc68c0b18fc2ad899b0c0a07dc4ba81b3004a004c2668913029e1d6a302c22d004d156e0fb89750c0a156c48982130ede04843c986270f4a230c37689908f27140c262898c8edf18fc0fb89750eb708b411497b705a625c44b682f905020494820455b8c0a1b6431f855a8ddb1d04bc0455ba9ce07dc0d98357045a156a302c63f045a2654321896d0a82244c2adc14705a515064ca85410a0614144c6897d08ba116425b88dd12f226444c0881f1309150610989950e7e07dc4ba86bf032a08b416981212692178c4c841f7845a08ac0fb83431db107de116822b1db225b4116822b03ee24ec0318989032e0cb41a3899b09fa) (q (ReplayFast.packedGroup 6 0xd0c4f3410180c60094080819505c30d3c4b44101804e093c06e8025065a0c2c080871d280e28f2080c02706ba08b411481fb02a2040417789ca820308a4115810105ba0b84850430b804e093c012832d0fae1ffc16fc27b0e364ea2080c025065a009c1ae822d045208ac185909f0ffe07ec16f90bc80c7040419780628d43179c10e93aa865f1b64197801b1366152c2ac85ef004a5b5c1a18966865f006c012802712b20cbc3c3834f0d411e1e1a28024865f006c012893f0686009c737894480c70094196802711e2240c30192ab11f6018c4b14101820211643c38903065e23fa3c3c6d90f0e087410a89548f0f009c06e801b004a1e1c4d98a2d0f260d3c4b04793817a51623c3c741004e178c46493bb111e4a5412f92ac8eb71e1407c44d39fce0abc7e3401b8036134a337c2c12081006e00d875b004e093c15b866e8eb700941b087870f32278448d875a8f0f008400980cb0eb70adc00d866f04be006c11682a51fa919be116822b054a4322269c01b004a08b4010822b0026134c88c97bd055a032c0ec905a89a7006c2698025045a0084009825f055e0b047e392610eb5134e116822b217a0abc86d432387ea119a187c1970f59006e15180250aba152c187866f06a60c3c08080270036116c269860311aa0c8c47888d9125623fa191c32312ca28c450285010f0d0c8e3a28323004e037430187930aae25323c9c7450646009c06e86030f26155c4ff4793804e1e1c28084f713fa018c49189d28f0f009c06e8603045224ec2a0959689a704044818a3912c2085401380dd145a1d1c269852b10da1e0c05e978e89a728b44b0850108ae280200dc2a30a961574187866f004e009400d8013068e51ac039808f0f26131c26989031472258451680dd017a53ea269c02709a623b44e789231291134e269890711d2239447f82fb2451134e013860301ba0c8c3c389e512462592191c21d042a2572187c65d09920c3c191893709a6240c51e89c713e61d0c9ee84cd125d134e187893712a2134a4acd381004d24de01388ff145a28d406e8603281e24da4aac9371459235622b810089a7240c197890c861f006c1148013099e134c359808f0495040618788d5020225469ea802691eb21bcb6148d591aa04041878025004e23d44868353068e23644748217049e4f1c3eb886f2b3d2356080830f11aa0cbe013832f11b25114436889511912356187821d0202009c2f187118c0621c2187c711061e040446a8937804a009c51a895d068a257a46ac13f0036004c263845d011e1314a354711804e1c4406e8101061e58fc012832d06a60d1c3a7895d12a2251428d81f7049e2564b4d92ad0d920f943eb873b09d220e4255895509864d0c4a44711861e040401288d9065e0d4c486432f804a009c1a28962861f040446a832f11ea23fc4748195004e180c012832d1cde093c486969b278e1d341f287d1252a1fec447830f0e221ae4361861711f617749c184e8865f23540808215065e02f44ad432f8202235401081b30026032c49b8215004e037405e8923277227744eb877d10664d0c1974937842a009c06e80bd01f21df494a92ad004a152c2ac83510c4e24dc20585f3045a08ac2f28fd3054a5a0a49bc027049e27744e9845d139d054e0a981551249235646a896b042a009c0318025065a02f49dc877f0f4225b451a8a290686065c4dc81c1024a131c49b496d868e00924b5c025068e243246ac10100c6009c30188d501ba503a46ac741004a0cb401388fb0d7a13f42f193f282db093cb3094a482030404481816d12c2009c5078a2d004a235451e8743068a278412793c70fae21bca5348d586a600920b6c903020228b4507816d147a0094013834713c202f4ba8416d817a5172080c16d141e25ac51e890312c208540138025065a040446a8a2300c6278435f8195017a4ea4ae493b891ab240c4b081970d7a13f4012832d004e0d0c4f080bd275249dc3ff4101920626cc51e80270c0e23541ae84c5098e12dc51c892f020228624b5c90302da258410a8a0f004a009c05e93b90efa4a549e3824f068e27820b6c16d2dae00941a28353160e240c4b3c027045628044f08a3d0bce03041278fc282db009400d854b0ab2004c263892f1206259c1a985f108ba023c4f9807d02d9259e05a8025004e246c4818a0f068a27841279749278e28b43eb84c70f0a24bc10c93b8923702d40128027068a0d4c48d890d12c739bc474491b804a0d4c1a2802712b6087410c891b098e28d44afce6f13b9246e01389371cde246a4adc02727724e343c289e7113223224abc06d1bed254e27e8ae0929f1d249ad494b817e49da4a3c74f2619250e48981dc928308843a783531d49038e071953a927b03b40144605834a181249dc21d259124e6bb885f4926b029c024925880030004003812c9267154c2ca859300e200a2496c7410bc2510a495c2172d4903d606f815500fa0a1c07a4927843201f43c3c7872cb52496938964c8cb7165cb5c4015802a196a490c0151b81247e00a9726923b0054b914919802a5bb2366c0150d99245e00a971c922700549ef4911802a5b2a487c015270d242e00a8b38920b0054b164901802a58ca0cfc015033d23f600a8d9c91f3005470048f7802a524a09ec015027923ce00a945291df0054a3a48eb802a4fea473c0152549) (ReplayFast.packedGroup 6 0x25ac727405192fa016c0908051025205c415182031b4e39ac15782bd1c7618947254203825205c428d805b09ba147c26a83b3092625f402b8567087a364420582ff0b5a220c407837b056e3a620dac5ad12fa015c2b38d910816220c440880f111a0dec7568e9880b704a40b8805b130256dc234897d0e6e1cb435b81b500ae364420588ff05a6159c54f869b090a25ac74c405b825225f402d81b502e2015c21e851b0a3e148410182f905fa00ec9e083b310ae1352101c491036a25f402b836b0252016c0bc8d910816080c4b188110f7e207a101cd7d0ace214c6ac87b52f6639fa0dacd91081625f402d8057036a393c4b188110f7e00f409481710406260473595b712c1080e6c8840b12fa016c02b81b51c9e258c404921904061594106873706d608d417a896b054625ec1568e3b0c620a6c95e83111cce098471342038d1e13240da8e4f12fa015c21e8ca11aee535c2e141b5825205c44be8d910e5a146c28f8737070a2532094c129092206d44be805702520dac2df8ea11c7604842b3851d0a3e36dc72d810529ba25ec39b820d046a0bd431882a305360c44713836f0076080c6bb8d910816393cab38d59100e204472987c100ba53a4128800a8b7f06d439b820d12fa04a41b5823505ea015c2b3843d1b22102c02d8051092e123c3e48da71c9e396c71d83692ace55d431488070b8e395a0dac97d025216fc39b820d12fa04a41b5823505ea015c2b38853056a53743de80ff257e33a469d88f30c62222a094c97d00ae159c6c8840b036a04a43718121056a3a8424c896b11d11b8e094820312fa016c02886e305460adc15982a51b2e37347248e7b031a1892371c97d00ae04a40da87370e5a1adc2b38d910816146c28e896b1d321a6c54f814702962c3c5b784f716e904a60da897d00ae159c1018d910816393c6bb8e6b007e559c40887bf0252369c371805b12aa2586a858e3a92ab3644205897d00ae159c7279567101a2234735851f0a3a36dc72d818d2e32392c3b8c2c50c491b8e6c8840b12fa015c2b381b51c9e559c408878f007e048437184992b6e38ea094cd91081625f402b8567036a393cab388110f1e04a402841b59b221dc40da8da7086209b4733477192fa124c02d8d91070a015c2b382b5103e3a84a6e87bd0f76041495f888d025606ec3b889690d36149432786e512d925362488d708ee336442198dcc8253147c28e81bb006a04a43718105129a38ea371c103025a0a9c1588e6a8b87170c729420392fa1b8c6c88771070a0ecc101805b006225544b08053297a125474c49619a520dac02a94bd1d3125564be80570dc61dc41d9843d1b22102c4aa88b7094252ec408869b13091b8e6c88771070a0ecc4be805708161b8c727477192fa080c02d80571b22102c24987711c9e0eec371c8b7006652ec40889610dc51dc64be820300b6146c26e851f09aa051c24984950ee20adc4be820300b6124c24a80571b22102c74c83bb116e00cca5d8811130b37144b0c7752a511dc64be8057153e1a6c74c85358776548226ec97d0e5a1cdc24a86b6840725f43968737024226144c384dd0406121c35b44dd824226144c395b712fa015c6c883b3070a13747278e3b0aca040c15692f289bb36441c283b3024226144c395b7005e01cc4be8057081613743b887750f1620444b08103054e04b226ec02f010614d426e42038242080c10680730322146c28f84d4930f080c1068073032225f46c8840b1302396c4aa84911d0d26160908203041a01cc0c88469130225f41b58983846a092a4c0c97d1b221cb428d851f0e6e1adca5484d48e67204c41e873292ff00c4aab4027804e140c27a8b9c92fb146c290949a9117222c07f8d3b058e0a724bdccd71bb60acc6ef48f3911604ac08288f292f30b6c144497785b659324bac573056a25aa4b9c043029d25c6ae58408920700f409792bb06f923fe28e851f11fe36dc4818dee92df15c4157967892db147c28e8e471b6e3b3a4b5d567272655c24b4cd91070a0b0401d8da3046653743dd8171111a121428d851f2a8236ea4b3c01f090525965398a6b09ea29b24b1c565007a498a4b0cd73041238f24afd24f007a55f24aec3df09a9256e1da952092b355c42b993932acd255602b81b706d52546300874926a24a3c30b494d9b6e396a4a4c0df0c024dfa4a2d5d5275124fe0a58b6492772b5c27a8ace89bb014c26e493782aa52da497cd5b16ad246e4868bd709ea2f3a486c4f70a063452483c06318fd240e1608ed091ff23fc6ff82af1bad23fe16082ad1c9123ee2aa85470be523ce0de8e7291e3009c64948ed801a557a474d5b71c79239632e92f481eb086407a48e18e864e7a46cc6792b791db6193961305e61c9c3b648d58e864b1c461886f0a4d1f5e1608fa28f5b409c12f910e8f0f17ac2f689108cc7198c32a855e8c4f03ac07688f28c4b044cb8f40fb81f6537a197c2b902f24d02185c2a926325342170c5730c490b762b784190dca1d8c1c1410185420a74163948680c7583463d84f91911009e5cf84fd1911006e00d802500c6009c486835111c1009e031801b004e0d74012822d004208a4115801301ba04044dc834706a6189c4d1893f0196065410a80bd06163ecc6cf81fb1f6a054416e82ef133d0406012835100c60094080821505c1040603180250202)))) (q (q (ReplayFast.packedGroup 6 0x15f4a764e7b84d609848714e7984c23c0a72bce571e5939ce8658261228110b6216928a9cd700fcb6a4e6784c209b47e04e5f84c209ac7914e5b858e1f8a6b1cff304d2358a197c02f065d395e12e8f5c9c2710b47094e538546551a727d0bd0512434a725d0d904ba4502724c5d72649391e25e94f49c7b09b47f04e3b9de209b47a64e3384d23f92713c26b04da3f5a712c26d2299386e2bf838e93b701444ed820e9c1746047ae83bb233538061d483ab0a8654526ffd68304da09847da4d91a64a094c2a28d9082c7058c3464df78df6172c2fb467f8cfe05ba6f7c21914d9379e4738ce09bbf1a141794ddd8b961b5a60cc311053615546c24b158e8e4be4a534a3d8c5628f24e1c9c3162a0bfc60c4b15962a2c926edc01f04a5375e2ba8d5a9ba315d42f946a58e8a1a926e6c7470e7e354a6e2cf3b225a0edc8934dc19822316c6418273190d36ee59f8b7b16f23b1c5a44da78aee1be44744da3814e11526cecde716c60edca584d978aea5564b4e87010df623a2098c17902613646007838e9047178c4114d8d8bc63aa25f7c43f0a0613d45f746d3a0fe0edc78946cf8d9e1b4c4904d7d827600a21c6c38d0fc253426a6c72f1a9935de8a68f4d076e455a50bca1711fd35ce02b95309ae3273c79b4d6d8d3643c26b0c7030af6356e4aa85f09ab34c2c35b868104812c5617d8b1499d3175c6744d4d8bb61a1269dd4f1093134a636a929a9a2b15eca9285f09a2717b42f5868499d30c649924cd7843635b264ec0bd174125ee3a9897a992301441d74a1b94362a7a5f9c5c3113d2f96100930f0a9a227a5e7cd5f15352dbe342851c960f2c1c77b83bb2ca92896512905896735544afa415f82be01c2583cff71ffa0ee477a4ae18b961b3c2af4acfa79e1a1c2af4a6b8a062e5a521cb3505fa3162520cc7716aa0be464e4a3f8e7e254a4a6c533096e253251ec633093128ee00a926c81f71a6c07d4a39a01240041db8f00946f400434d8ffc946b58f48444a339f323e8c2078f9a9463196c1d646898d1241cc78883b720f91a2634483bb076a3c2a344cf09077241b2342c6890d0a157a517c91709dd28b612d8a2b8aaa0a82514c5d50a39289e6899390944b0ab488b4a23a3d646f48f091392aea47c2185c62106152886346851c943f173c2af494d841e25340b78a1d822e126250dcb37190e357c6474a198a3a0cac39d868c942f0c5c1074a158df61c0428e418985b65b32036c06d0311284605480ee941f1a6c8c14a0da39e4a8c7b583b51ee909de8748a0d04ee3c9a506c3b5076e3caa505c9110d6d282606180c114cd27a60c2818b041d00b601689e922ed1f7e5378ab915e21f7c57c4a07a06a05e48664a05814a11ac1294a038146032a500c73b05d225542af49fd82f22c224fdc20f11be227a4fcc4bb26c927de103820103bd27d639787270d6d27ce25c942493e30ad4a6e49ef809227b621985c093d70414b6849e9a30a0eec7a949e7a2860b0482849d98b1227624f2c57d086253b24f1c9110b7d27862be84310be5277e21a846093bb299c1a08acc93b712c41d549d98aca3b0a4ebc433247d27561608ff493a70b04aab49d1abfe23e24e7c187031e083a4e6c8e7019d272e2e182409393244c10749c7822600a24e2c5670ada408a4e1ca9f2c122c4a4e0d747241d26fe48b84ec937b1b3427446eb837a1bac5d247899a9a1e224ddc84f05ea16442dc49b98c360a824dbc57117c926ce2e795ce93630b0484147d78fae409a4d7c73b053926b64d6900704be43f24d6c26104da3eea4d5c5d5081126a636684ee934f04140dd80350e661e2409749a5a412186c6db49a3922e0ff405949a187fa13aa259c50309ea2f020d3c1ab034e00a20c4c4b327ed04f602381830312239c09e80cd039a18924cfc201271126760b0820e9337180cb2b499981d611924cac66505ad1db614683430ed90fee23b83fa9047065c3a0834109fa510c4119328827b006c4738047027a03324c9c343256526462b9956692f30f242a442a9855225e24c7c06b00ce083a4c5c0550772262a4c6c0350376492a4c5c179005e020a4c4c56f2639261e0e6820e930b1034bcd49818d960d1c384497d815a083a4bdc6810d6d076e11081a3068a076a4b6d45119b2179c67f4969841e244c4b44957868e3192028c05112ad196e028865a838b01440e2437180a20dc24b5c051281125a602892c492c30144af2495580a25cea4a6c0511b19246e028923291ff014474548f380a24e62475c0511ba123a602896b691cf0144b10463380a218ca315c0510c55234e028962e913f01448fb488b80a25b62441c05124a122060288e1a8e7701449e4473780a2481a396c05128f9045e02881168dc70144475462980a24f2a312c0512511171e02888d28b87014497345bf80a2239a290c0512481147e02892348a3b014439d420f80a2083a28dc0510c664a7226ec051039a4b1221ec05112ae0eb21b5c05104521bdc37e85eb25ce157a170c563113e192a128cbf3123508362c994f68407173c99285d90c3506d630f82e0825300c49e0409baa4a188a02dc01f04b5015e006941080a3026c02d84950406014409481710a36016c26e851f09aa0ecc244849312fa015c2b3843d1b22102c4b58e991d0e1a6c30f81b48407014402d849312fa015c2b38d910816) (q (ReplayFast.packedGroup 6 0xf346fe459b8e5247dc2cd88049233006caa8891898af19dc62b4ae595122aac56e827315c93cd61da8f34a58f126425b89a48f1f1e3c09552c58d922202890cfcb082a4482961c4b728494af610c93baa1f7074c87d4d1b9a3613ec6a452b99816531c64352b78dee1bf4474407180e200a2952c71b26712f3e54b8bcf14914a8e213861aa1b343646aa529da2fa10448c44c5598aa2ca41728c64a51b4a345164b8989e61c445c4529b84322c2a947d20909314a3663e8711180d4a263a28616945b2a7c6078b9f191e31ec5168a9aa50f0d2c7685271951a29241728a9aa4df03b41205267abd6487e90f8462a46316a430a92310d49498626a8489074e12d2928d251162149763749556a4b326843a187491aad494e57484fd14d94906920851ca4a32ffc5f594b917f124f6075893ca49b255477e851ca493097c873524588f218f2656cf7511e50d2e394834a994b329465686791a811a1e1d28686a483170c306523d91c61c2291ac1b9203946ee2b985710ace46ea919d5df09d548b614c896b05363dd422895fea4533d648be83bb2329489e9268e0ca2f3105420d9178a4471ca48fb521d80c6324a908c21b2ed5482e0d284ea89b7109c26d520782365a22901c35d2e5548067cb841120c147fe913964ca3ef1cbc39a8acea3a3196c2af4ef5a5723dac20f8ef4a34f0cd41a08cba824f049c8e891a7077246ea02dc5d7063e016c47951cf95a202f45e851c381ba1e4e10e8792a36f1d1c34e443d889e10f28d4c5e70c991c1e4718706a30b0144107843d01d600a2038c15d00e145de342936c8c4f189c4cf497d82ba4b923dcc0a912f91ea63d487b8a2e34c3c50b515d8192031c0ae4185830a45564739402a297044c4754a0994124b3a197c69b0ac60cba648c3af1922005c0d84367941a2c1c20f841d2e99008e1d483ab0a9a55e200ec367003a008a8a4c01901de3dd28a3ca0d04c209da472c8e50d6d451603e821d25864e42161c42905853f3ea9e91750dd245b272fc31f1f9d395e72f8e56a1ef216487b510982d64422896c21d276d445625d8a3d28493d9e20e8f66a22333945a882ff18dd368e0508da2a21303b4b2150fd888e22f287bc5d908710d9e8a583671e81430eb4291709d3b082c74e50bfa17e430c20d841d22d9430e7f284191fc124ce87b90c3083224ca87dc139039a014401450f7a29a45b42069160a1d3085452c50e3843a085c52250e1866a334a86fc341066e2eea86cc4fd1a8d4336b34914c9ce7551c8a44e4b9c9609ac73950cbaa8e44ea863c6570cce157a861d1490826451a85fd14d2292107c7ec507d803241f2314d2f10c52096224ec305093a08ca7e7c5d70dad381ea608e0680db01b422a41239f9e097c09150ab8b261152853c36119d21472851c5931921428634282f49c0f3b941d48e070b360bd231bc24f0c6d427e21480cea10b147432d868ca0fb005c0d8898ea0e71a1417850718aca15ac8b84fc98866119a719c76d0481389e7138e331f9141b61b0835f19d2540cb03920b0a3a0bb450b5057886a0342820cf750541193e21885f48c93193c29c8648a077178c3a089529afb05346be4b3983b22ce281cc4570be914b699b852c80f703fc03d503789fa2ba2804c33d2012362281ac5e30c29402638d87969ffb0cf42f187972552185208cc11906513fce7ba829e9fd73ae40684fc99fae09b48a0473d8e7a0ab416090c89f7709a48114fb7a1ca466a3efc5550fbd3e9e7d383ae9f6715c48f94d63ad22358a7d4c6030c022e1a7d3d2b70cb53e6637e86f716dd3e1e0eb81d1041d353639a8d4c9f07150c98d4f65853e57fc4754f1f9e3e17d2270d20309c23d942068fdc946b415c1569114946728cc51a8417083a41ba7bec57b12aa1bdc2f84f778c3648227bac119022a083a7b9ca29080d3dc63a586b69da31d3c7684a298ba228a27b7c91f24d916fe2df8a1500493db62a195349ecb480c7ec4f2b807e3caa7a9c74b14153d0e22393bf1da93cee3a58708945b1d14a88431d863a28b2795c03700763e62793c65f0e193c8e39a87310c7a23f223ec47d137932663018c988fbf151c2f8433994de1f7c19c8ab89e3f15ec37e89550be52fbe2918bee9ae706346b9436b8bda0daa6e6c2b712fd27961f081c4921b1404486492d89f224b2080c631020123763a288dc8c6f141431b49a18e8a37321fdc6d107f506b60d689a093031d3c4c043218c720c82046c3d713c9022604680891e3b006c01447e7842a1f9a78dc51728190db61b697ac813b15bc04e4f1787a65b4a788c745292d1f661a287d88c6f0ce431b48f7abde23da787c2bb057a416a785c913289d3c26169883b05ad1f86ab687e105113c1617995ef11bd377e6ef822905dd3c0e26a95d92911243eaf7890e9def46dc8e683b71f153bbe8a4915312b645aa499c40f22b911ee2c8859309aa17e425a847b12653bb631989bc9dd71d0ca154acf959e1472709ce1309313b660de87669da31b2428e4ecf8e621c2a09ac143026a00a2763c99d27c64bea761ce0502923a72259c65b1921070e0e184b3179213dc67a4917922e13aa75ac25f1e453a96134825d1f7d3a7610280b311bd0c86190811905413a667eb825f21953a2e870825f1fdd06d67f48ff5036a3fb2743d5212b251a1e34385a09d07433412f8fd89cff) (ReplayFast.packedGroup 6 0x12d231ad2fb26da1ca431a8ec706c929ae53590cb25cd29ae63f8a6b18f5469e8d38bc9066e2eba168cd3b05a10ff61fe8438a66f4c942a693fca65b1a8c14583b713594ca615c9526a64313a437d940084ef09dc12f8b06a63f007415b81269e1f0a2c73386a3135a3c3c45b47638ade1d8a4b8c0331eb5046e08d89709efb1cbc3938f7c805b2c1c134802c92e302bc27389709957399c35183b91359329e9b2824a975332ac5d484fd194d28ae1888a2b2b9d1f5e12f82610fad4b9e5d28501192513ee97384fb2bad1b46a59825904b61b44274531d978a141467f53198afa17ccaf395332db617340069454a61b16a46e053038bea54cc91e52b9883e2f5a951c57d2b21399e73395a09f6708ccb378fb2a51b06ec2874907841e0c767ba831c89f7241c27d8c88954b19dc552411f8416047c49e50e9842643a2870c2611f89146e28d82f70905437e86f90e117fd49c63a1852ea1bb098486e52598432480a928cfab04be4292924c4f51a95259e4b384069a37006c0148d1b019548764aa91d0a403073c0a751fb814203ba86cc0bd17fd42ce2f584629a471cbc782406380c64872486c5130a2e14646914907a5ce2e7a031c90700c613cc6464251921a09445e88bf909f22fb249dc93b15d24364568493ba16624ea86cc4f915e920c621186f310622302865c4ff0a0a2e7a859c4ff09e62bba7a1ce9d109d3c6e900905c9a37244c08f49498e82252266bc2ff19ad2466a7e8918921b243468d431d815a0c72788c3cd1e853b0e063946e9d170d149e246878c161a1a743c52324b138ce1a39586880b109c2024be5840e2f924e3c22d138d287e1158a1e88f7154c23d4da784163b0a62ac21526591f9e1ae87e698031bfc6d34bf18ea6282a4fdc22913f528061168a0089bb07f426e4bcf86b63c6a48ec57b1239200e265802683c3551c4014109a78a07840d08108945b586c5164bb7a75a2604adc4b8998022fdc5ff84f517e12b8678889e694373a7485049b995c251ea013c4c3004d25a63008c3492172fe45fa8b8b1cde2eda342c68b0a5d0d2e24494b2804f009c16b82cf022625a40da83b307a60f7c2138435120a1a142f585ed13021d3c97095eb069607fc48588f28d0b0a8c205969d0fbe1a1474382cf05ae3a948dd81130546006c2448b89179e30044dc82a308160b6411e83031afa1fd40d6880f18020decac98e8a8d0b173ca338255002e38ca172c68505c9200e8d18803216525a6b2980278986009a465c91303c1009e0da8385143606d420583b30bba006c01385ed12d211b4af594030e9e260438481092296238c2d991f918aa4c6473990cb037e232a62acb89153d260e05e8b9e92d35dc4013490587c25992236c00f08d90bceb0d851c8293052409c8028804f286c17980270fb31b04afa402785e61f6454f81b507c20f7c125840b076617744c188cb0682432c8be8b89004e173c951825485e706d421a87d9143606d420585dd07be0f841258235240a47ec54f89a107660524482927113060bcc9e290cb066e3152482c3e10792006c482822112d11f663ef8a1b024247e40898db30fb20e54afa84890972003ca59946721b2492419d8e8b1d320bfc5845249a4a2190c19e92491fe9494658882ff24a143665e7833b1d16300686c850309ee353a5e7cbfb17ee29c49ea8b8e8fb3286c8fc87df1b661f64a3493c482330a7408c829a943712e40da94a913ce11a454f8a1b179e1d142ee8457086a078c60088cb042602f49dd8c0f250f5dac60452678b9e4c3a600cb3714922cd49ea8b129307305464b8aa127aa324a465cb9f1742260c5bf42f3a91622d44e142e59d3a0bca11bc2691d3106d626185f525c2080493382e50bea4b8410884631802006ca9988cb0e9e14ac15186d90bba49fc22485d9250e03441d98489036a3a9411b8b891d0f4c6413490ca97135484ac98a0f941e45fa0dacea517124a3474381b4a51b030c0608a6c9f7b09a4ac9825d081a3ef2871c5cf2bf64eb2600c8cb02960b92516c05b0a39232e16b82e598020b9409089390bea17742618a9f25c208445168747251a4c7c3888b7f14ea140406188ca9e234b6c8fc4c0185ca23ec2fa89811b6647e24c1c6030d1621c2172c4cb05c9232e46581f12f1914ae2be923c85cb17742fa893913ce14ac172468b8436438a172ca9f25c24acc1088a2d0e8e4a34986852f263e300417e8f1129020b942d18073130514ae4f385f512724b849598211040214ac2be93028a572a7c2ee8a2d0e8e17d43a785f32bce17344aa92870d164b9c295886b10da213444a92b8a60717d498e898127594ae654f874726064ae4990930ca63b17d497081ff03fa4b5c947931ca643569c1c8931f2ed621c438885fb08aa302298fca9d0462304298ec34b05e54c163a69304a63703045315319aa423f6298bc21927193a967528e8aa62713cc5b84f0fab56201a4f3cc5b1e1e279a986cb370e222c4a5c4d6350a022e22985c3cb08a94c0e60394c718f94c06570832898b70ad415982b720d53006600871118b54bf6403881307d94be61228ee4a5e73dd414c4d1bac4e346a975d06505824662776c54f1dd94b9eaeb84f30a022e72967ca630a022a6a964d3e303b92f6633a815517b2129a5d5c1d5039e1892139cb8d17562f9c1398bdea2fb25648be51f780ca))) (q (ReplayFast.packedGroup 6 0x306c65a8cb727aa2aba654d5e9215616e25b8cca916e145c60b482eea27b1c9c517492f925e13fc9894fcf87be11826a7cfcf228644f437291409953353c17e8ca8a27700f409792bb24c544e62bd92b6a26f15d4b4e85b91baf1ad43568dd6a26b399c4d683b5051544c61028a1682230444900512f89b21f82507ca0f227544a67ba9041281a0b9c473511d8ade19321a6c5cd06991de6151877913cd4466ae089e6a1931d4c936897b26fd3f561278fd4a15b316c68a9068a09f180c2f194229fab1afc3a184f5241a4dba74ec4bd2b45353674e8d4d05e93cf645f936482630ad409849d38aee550a489c4a929a5220e2b880312a7d20de01789d288575604aa5958929be20dca9443c780ca0f1c047434d8afa10ac2f9413382661ef440789132252220c79e8fd5069a09b489c4f3d922644a401f834d227204cc3de880f209e00340208f3d215a547c89850ad922644a401f834d227215b409987bd101e0e041dd83b7226e4f3c897504f922644a41a6913902661ef440787b51026170486496f52262103c71b9513076649521a6c913069a3f5478bd0572ee2527a1a6d12902661ef4407834c9107102c4c8434d8ae6390489a4133803604cc89b834d1faa09b489c857504be09a4864911d0b9e56e438086fb11020f7c9e289e2869b04cc89b9217225215cc1a6911d110644e413090c9014a338482788532231220e21a905706a617d2099c1330b46244c89495711e2e3f54441824a869b09ac12e9139069a4322441c041054644648fc881f26fa413c9158ce10142220a78bc91322523c5c1da83bb225e3cf40329425103e446278bc913225244d420d9571007e04cc856858b0ace0dfc40388090f8248649688f171e7a446440f82fb209e08e402795309e2f04cc85681b72231244e4898fd504be09b4864913908624a8a489c4330092006c4f788ed01a24324489825d04c2447489c81d71e2d0d36b649057069a527a0c5c055076e51320c2c18b030910de1e49624863321440fd809309490c5e0aa93d6826750cc099904f048a44dca2391188267490c0998fd5086e09a488e825f219209b489c85cf28ce0c6418b834506be0d84236917102c22fca921c2cf02663f541a1843784da097c89c93ad21910aae1dc954a8267512c16781332896490c155911d0fb2413c21b81bd22690aae15187d90555490ea2591f90366512c88e8437039a281412e90c8886f090c79e8245226e413c9218179223104cea258245226e05c4099904f055610dc0d994332487490ca864437a89604cc1558245226e034420582431e7a54343de880f041244a40248437246e44e413090c88267011c0998a0328a6500a099c133008e08a410f81cd131e00a4a29c0a113d104ce09986c0a897512c0ec92ef2192098482b9138a89744641218f3d048a44dc8279447903e0ad40bc87bd0f761dcc3f9898b225e541ca1fc2d9060150ce1218f3ca85706ec0955243a48604aa26ec05700be003426e81d30c495096a98904ea84302bc6b8443d83ae10f47c3541b959e4e1aa0cc42901a144ce30f86212265487e90f8466a8230aec3b34707804a1d2c2d885b50e0d5036014823d0541455e867826122ad502e00d80110032558c4a15409a592558c14f52c9a592078a683c5170a2a341a9fdd37323694fe6852826121694fde299862527e7131c20048e58e0a239436386c512414fae79592629017202c93146478ae20adc3238232a71f263c125406d841601b29a7c4c508c9469e8d381c322f94cbe10a80bd265d496e1a181b0a1af097c86b4fcd8c02180c61c4ee19aaa503c5fb4d6985fa2ea2503ca071e49357e27082a51f9924de0f294b3287d23861e684668cff222c33f48858e864e3c470475f862a0d5a04cc743043614bc435884d2b4e22b43ca8d5f0cea496c7708099126e35a43af80790ac6552c082888483eb21b40fa934ea71f07d49c7525b82aa512a493c0dd0c06249a143c0df24b60a1c3be53e18b9a5d02712ce251fb14f7e1a782d685e751241794f939f2609847d14ecf8e563b3a9eed4d3194d4f6e30d8356928b0d6406e8944a7a7484c07b49e38aea278caac53cf8b260f2cae253cb883225629e4cacb017a2f1a9e2d5b9068e581a765d5b90e062eda158c2b11d95047e103811ea77f2c0c2828b54a7633e041c38efa8097012cb6d4eb5ad0209a475a53af896e0ea28c1c259087112c625884d49ebf3d7c8c183bb23394eae5169734a243124c21c4fcda242106c2068fcca5ab175c12b5205a40a4b5447f49d593aa3e5a9d0c579071d14ee29d838ea6035a74adc930087630eb425f83b099bf1c0437d85eb159d1f166588c272cbe337a2cbcce90f8a147206ac59701a9441688291ec9c0312dc7004b33966634842f18d1ca73f4d14b4e89a8a73b126425489a49cbf1cec72f851c935726ac21c53998e0217d24d5c88713561c129c9d34704954e26987973311fd4e1e32d83aea5ef153c9f194ac8d4b4bdc3525381a37a3e441db91d2a6ff32b4169537bab6a0b5a94fc573253d4de6abf9246a6e70984877535b8cbe17b47635349a1aa09848b6510584c2441298acf892396114c8f647138e264c5447e5301804a4c022dfc60d0b7d4d063809340a68f5ab4976889ea6832554973c7010df64902865c6a305160eec7334ec7804a238c79d4c7ba446) (q (ReplayFast.packedGroup 6 0xd6c84080650802063c0c388e7005210fc1bd844f022e3dd48489575026510fe0208541213a253483b954704c2279ca27903f087e3e1a1adc2492136150484e894d20ee0ed41ad84b0941f150450749b391c6147a2cdc4471da915062a08f171f4915064d985410aea29b22a0c59b1e2a426c2a089b30bea097c1348a6d207e41ac2a2834704a92ea62fa9771141126ce21a8fa517de166c78a89b3213610d47d28ba904be40fa5d4c5751d9526ce21a8fa50816253483b83bb20b6551c12f8c5b054a40fc4d981328b37006c4a6907707c23c5c7d28ba9210201948fb8bdb11c2119420584270876425c845809717ea166cb4e94f7212203f426c92fc8b3717b42f5859b14292fd65f78fa497b747dc1f0801b17b611649348ed52b465a7466f8bef84d241aa5edc3e12a6612dca7a4ba9929a41dc124909b076a425c20d8e37100e204440487c10f7e486482d8e1f0492426c4a6907729ae0becb2684b09553568c25b8464954f17d447d95632b160342536c25f2b2240fa511c4c708cd283e136909c929b283c84e857d129a3e9412f903f08625642507c7d3129b10cc1e98525213a48fc2a2885904c240fa3e9c26d1f491dc61528311026512c6121902c887f019498794e30a9a0c44a7b8d1a871b05bc845437b8766131c232435ba0b600fc2b9837f100e1f04aa3964d04da098415189e7054a0b647d2903f183204ca18bc419212d0c2e152813285c3111ca9542dda762478c1dc91c08527443412f902483932e246b48b0882a3081c10081dc821f1cc47068e02813b027425c804702de006c2448293002e245c1d98ce707920f7c26180a3014227a4052801f021e279405a812102a2034482b814f08ae0a8c16e832d06a20d0c1708189269244140e48bf51aa635446a290e913421a6c3e941c98d163a1c34288690f4207245fe8bfb19921a6ca1642e185c21a2cacf8e8710d221b445087830616528c2f194732ed62f6a185c30b0c024fa457d8ae7157a29cc577867525310c2e6958be30f5e34da170c2e115ea2ddc6988ccf1a7e352410c80df06b2066c18b42e18bc60b84929931485c30b844a4821525350b865ee903b1a4d0b7604e804702de0a4c0a880d10816007c05180a113d2053c82b84c30036122400b8917014a043c4f2849509261c341ef83b30546392c8be8b8905ba59b4170869b0613097488542e184ba443a16ec26b2a8e283a0c4cbef2d0d054626180a103b2031c6bc872b243d027614980a3014227a416e922b06a20b740ec80d108160a4c05180a113d248ac15190570ee2011c0b7801b0912005c48b80a513ca1254249834302a212dc298894d1f4e0b6404e8189155209840f0d1b51f120edc8e54189831254848da4189aa8e4dca04ed29f031202740f0966906f6201c3ed82611c9d07868a6916122ce55d488b409d8616078489983090d360274170858923490c260f09547061209148dc41e184c2551c0f0430b94460984aa390f4831306248a38245061325640f08261224e42d48d887dd2349078686090eb225e43b20c4cd7712b259a20a8c2dd0526028c05089e924560d0c0ec90570ee2011c0b7801b0912005c48b80a5021e279424a849302421354232925703c206245848b8913420d7c6f38151096211548bd85fb0b02168c1848373296e01f421f90e914d90c265c48b09154e0bf45138ba88313078414980a3014227a416e8771008e05bc08784d524ae126c23284950926076482b929f01a2102c91582a3014a005c4f2848900364d241af8de70962115477b917b0bf6585c2c085a3155233840c4895922450626b66830b071a06241ad867705fa268412783091c2a48945914ce192b246ba554d0f91e520edc87741e18526028c05089e905ba1dc4023816f021e135492b849b08ca48ac1a181d901a2102c15190570036122400b8917014a124c0e1934906be379c25884552c2e42ac0f0824f21f242a486287dd22010b7614980a3014227a4023816f0036122400b8917014a007c08789e5092a124c67080d120ae053c205870d05464acc26a82dd038645f216ed0571c96395c95982a301a2102c16e917d154f2c245c4807d05fa2a9c55684f515510b7672b92b3059e0a8c00d8ee5051a0a44122912905ba0844ba990df1612268403e8e0b14da0d0457a4e0b8a5e2fbc43685a9112a39ec30a4ce18526031c31ed2b308cd0a4e1498531280633846bc4293808e27940b7810f2806050400d8149039a074c4c7890509aa4424232416f814e427a087c4bb098a132426689e5092a124c2448e0b0d6a1ab487d846710ae4804087801701ce338475c410f8036011c48b94d308aa1cc43048293021e05bc01480c7029e59044904293abda360439885fb0816168c00d80470b8e007c06388e7029e084415189210c7a1dc414991a71cae10fc8bed75322f910fe584807d087e40dc5308a651cde29ba21fc43f2cce2bd281bc503206d480600d820104160284076814922a943ee21a8f5f92aa3742705c4cd1ebe48ac3ec81d3192a125400d804721f6382c49e8856a2f73c8c22a50fb899a1f640e981cd098a132400d804721f601446fe80a1018e487a7afc4bb099212540a5940301ce02844fa8e0b0ea64e1a705d26d08aa215a4b8c6b50b6248f489b42dd9c1648a48bd8f5f0dca2e2430f843f141e0b742d48970a157) (ReplayFast.packedGroup 6 0x39ac81f9547100e177c13087590f821ecc453839f29d259349e382fb0506056c3f582e2819b0a5c78383cd05f200fc0db90690ad609b47cb804120a2283c1bf840b081e03348304a0f852e3c1c1e68065036e41a41368f97080220443df957104c20a948198e9d2086063cb75844f1ee9196e14b82491e0d0be614b8f0705f2092483342f9836e41a417c858384c240ca17cc2971e0e0ed482f83b3155201941d981b720d20094227826d1f2e010405284011e16273a14bc2f920ce0a5c1dd9547036e41a4130903304da3e5c052961b10b2094c96a82a313ce0dc4673952485f30a5c0db90690ad60de41ef90511e3615dc35982450b7240a42c9805320be0edc71b95470f22201c17c97b2852f06dc834841920c906de2c18f17052e102c0db8f071cfe41747cb841b20c9160e0db83e11e0d0a5e14b90670ace3c5c7cb803718f2196c1d98a0f20ba0dfcaa39051100e097c4f382a50f8240cc2bd8f7d208656e431886fd143e0dac2c14a0f8cb60e1463c465b836e3c1c046905120ba31e478b8f97006e0a5c8338567004a42441bf9547100e097c62d87c1206615ec7be85cf2b72283c2af836b0dfa160e2c190290cb640fc82f82fb2c99424682e8f171f2e06dc783829720ce177401283b520be01948fb8f1b0af63df41b8895904be0a8c81990ad0b9e1bf4a0d4f1ba122417263cc63d20a23c5c7cb83b304be40cc951905d2a8e316c2bd9590836f06dc78b8f96836f06dc21892a304be40ca0dbc29720ce41741dd807320ca106c0db429798f215d47938249048a3c5c82e8f1b052d31e61ea8c790a4a3e5c0f18431141131e6124857d0766124429282451f2e40a483289e718f21054793906098f30ecc29290511e0e0c5c16b88830f6a1f0484b906503c6417cb2682d905b6410c21881e5126e2e5c8318c7909fa373284bc5932ab200944b8c57512e10a5e7839029052e0ecc1db905f0b265564359909193ce256214bc5731e0e014c2ee8e372a8e1e4440382a30f8241444f382f90d665934856905f079e44e20dbcf07052e40a40db9050852f3c1c71b88110f7e543415180251e2e3e5c12f903328ce173c00b801f275a41444f382a50af60a5c821508baee2415a4cec35f19d20d842e18d53113e41b41889257142e267417690a728f23ef622b845909a93ca6794826904da467a794d02704d63fd2198cea51f7a3ca419850818f7e26da0cec2ff033941de31d8653026541ae40f87bb111a0ad434d86e50c91416e0bc942aa09f021c0458028a07f15949ff502d87c2554a808c69b2b01403e135825d20793bde77b9672880743d41db90fe819b029c22380cd08be5cb42014fa59f4a06f40dd8ff09f4b48d48ca4f99820a4de27bdc1bd03724082794d17925391d8e3b184409e4f173421385f29e2b1ba484a4ef784d643725a8cb1916a22d54581816d16813b5610d96669d97581c85347d79b12178c3a092de8e7b1f5c39e47cda78e1f341384e4f83264b5a036c5d911fe3924b03806d0a39382e2be834d090a26f213ec60304f938069ad8f268e17157c47189550e15379e2ec8e6693470b1cae0407780ee105c20784130bba46cc4d1901c9ad304f46f349a393de441203bc077201e107c8ed407780ee46ac20c91da80ef102c03b9087092e12348ef91db23ae1b946b4813d13463dea6b4c48d23ae476c24b91df1ad23dec6f3c3d709bb50eca7f814b09b935a637289a39b9a457a03bd55d23b606cc03b849123bd01de3728077090a475a2b4c2c10ad2187c923883d113a46a2010c0211345283e3818a0e9aa7081c8984d3787863802698c20525ed18d6112863488fb153c23e405b8e4e016a695d2d526e9346e3a688868b370f342cd43c7808a0f1a036c73500d9339e1a393b299c30de47954ccf842e43a2508c0671421261e0e9898686731b6419c4109844204224d1c017134511f62a3847c80b71cc402d4cc98af63e6211dd1ff0475128e0d2801b27464cf41fa845919fe1cc4905847f19ee1d0c2348477195e2b246758455043a0e44664821f09462d4a664c01b27361cdc063848903b932be100939b127932860f8901098471af45624c198f72095a5fac1f528fd232e012821f11952fbe9038438947f31dc5488b95147e31c25edc3df2ab12ede3a287411a012b3e567867325652b3e2f68bb6957f12dc6db4a6da6ba070a14bc2970abe08fc14e4a21a446244426a4a0f8c62438a25fc74d097e28824a6c63d0bea2afc1a98347177a32bc611892319b1244e3a0904e8fa717b44718ace8ee31724306460f869e496a2a0c04507b6023a258c40d12c5128601580cb23e910fea64978e871b2a4405e8b94826b0b5c09a943a86b715ec2f84317929a41dc2a0909d062e0d6a1bdc053006615ac10483bb0b16201cb6a92750f2212843e0860f043257f4ac2435b86b63c544a690770a8242742b5837b07660f7c1e48e3721364204404858900aa4864aa38ca120b60bfc3c8437b8a8242743e98541213a0dec4a6907704d641ac130903f2a8e538c3b8905a86f70dec845894d20ee0d6c78a83bb076e426c8408a0f1f4a425c2c993fd0a8242744a6907704c209ac81f906b014a1fc4b0d851f0a8a4c3c6c28f870622039c09989132aea42421bdc541213a09842ec903e86b7283c7d28041071a0f845078fa50082006c84b894d20ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf24254802290ff0ed443f4d31a4d60e624edc5150a26103428348e1876a0e621e0c477241502be6988ee7015e3c5c6e540af93b634c477380af1b823a5a057cd311dce0f0447089db1c723b040578eaf1b2a0edc5d44e3993b638e474b8d311dce37062be8dc09c73276c4708d951a623b9c20896e51026201c1048ee30aea3706ac8825f1c71276e6988ee7081610c474b84271b823b02470cd311dce023474b89db1d8223842058dc1886a372cb7288132f7d23864708e471b9523861e08dc100ca4fcc4704e479a623b9c1e08dc113b63b040468e970ae6019428c8515012e10441f6882d0f7e5bec73f49db9b8234c477383c1080b109c057c405088e02ac05789db08bd37067238eaf1a623b9c0468e97076a0e642d5c759100e52621e0c3c107c236521e0c3c11d8239ac6988ee70b563abca7c82e11c72097c6e545ab8b563b8c018856707660e6440e87590eea1efc43e954d2a1a560417f8e688b570f047608e6b1a6249fc77343c18782372c6988f171dcd0f061d98d311dce145c01b8dc11d2e02341e083d51b2a3abc77183990b56205c41380c12dc939ae1d98d311dce10d421884271b963a5c7608dc18ae6226a6cec4291e2134c66e08e6b1d2e367469887b50eb2204c74e8ec108520e6c75784471db60ecc2304edb9cd63a5c9f38d308737146428b8055076e0e6a74ec40f2dcd34c62b68d31008e39fe18b88531cd139ae1368dcb009234c2723c2491dc536766ce8d949c0702aca104d9d9b3a37061368dca9b3b01046984d85808205ba698c5190a2a144c130816f1c723b042e092370b7a102c0d98edb2e220faa0bdc2db054a05ea68dc07d0b064e5c0be41638bae246a0b0d3251d9623fc2a6855502c2058a659c7872ca131e62fa8f1f1ee1241eb018c7d0bce325a035c06b047a241a0a7c575084e1734a778fcf08ce112c224874d2842278c9628df28213173c12b9267001e007c05689e90212053a634c1a3068a077a171c01b0116021c1714c1b8036113c03282e2980303dc3bf88a1056e1e5a5b1c5e32671276e29989da8b434f442d0870a95532dbc4d74a1f84da3e4a50ed2731f6519be3378a0f862e0ab4099466f855e19ba4d5d7bd058240c412f8f948fcb090c3f248d3aa1a00c4a9b47e5a6da023a334c33b024a0172172c3db1cfd080e6478c8b190e2e846088a9d192e2cdc0aa835d0fc905d6aa391b48247048c249977125660d440918d73098a116422e8755098e125404e846d1356365c02b801b04961bec2f592e71a26272a0b2cbc7197233f456589231859048e17281750eaa089c22c92b30cd2283c4698b632376059436c840b0a46126450e92c309ae346c101843502465a2c9f548d3898a4acc1a882e502ea059433483472ee211743aa89c9096e116454f84c700365dc424c8a1d2586346c36482030bba109c21a85eb0bda234c13b84ef0abe090c6988dc118ae48c43a289c3149603743018927274a2bfa50ed5ff0c651aa63828d1b0d8a4b0a172c1750eaa089c21887050d8e10cc21292b306a21174bb88459098a19a45078347003612dc1c583890d5233a439e8e6705ca4c3454f46a999d2287a0bac49125661d54113845d2ee211642628669141e131c25b86f911a61c0c1a8834702ea102c35489c88f230ed44d646a992b21aa48a3906d04951aa679b8253289e0a2a0bac6f911a6121c3818351068e0cb450e96f10f220a9415a9111290a41340ba826d0d511e4651282610f22092c8368a31a0620ab485e4a1d937e00745128f3704da0984129944f1f6926fe15282b5209641141da904682eb037c10a80bd01f21dfc3d08a1d137e07040ba8b531682248c58c4a1d832648e465949bf842a037c90193d706b2306a3c8cf3704a6513c6ff44a1854a0ad482541658eaa089c22e977108b213149598669141e0d441a3840b0d82287455486f9092210e412c83e500221244b3d8755003228c4bb886c1003e006c26384b70cae121c04789bf0942380c204851d0a9a1a340b282351cce432c6ff86a3051626b4787858900aa4f3481f879105fe3012554c755044e1174bb88459256619a45078a1d003e0d441a3870528921b0400c801115512c0e15b83169553131c04784b704964d946558a1f8e7a272250ec019003e1c0c21880ef1439283e1a3835112d73d9400f91488cd34acc1a88347098a089c22e87552bc6365c1228c010e0a360497a8ce90cd25f3c4b5811505e919a668d845d2bc65dc433489c9141e1cf24e4ca9118ea2e5462e8923180919a697a824505e21ae468d824908ba578c2d184592ee227245078dff143e19a46068c63173a248c6454a1f8a2a2a7c26384b72916270c62b86030e8a0d749124a0fa42e1b0496149c98e7a485c07392dd1b391fae05e8bae8d5f36148c146a994ce2c0c5e28b83262e2eba034c20b00d1196e05e8bc48b1b29ec05e8b828b070864634439f81d605221b4c13f08c50be6535919885c7087c4e44297a59a1bba141c57b2601008e223802282b715ec1148631235a157c37b86fd0b8500562ba86af0d5216c44aa80151ab501760db906902b6017482e81b720d209844f7903282b709b47cb40cdab860f1c1eb85431c8d017614b8f07048640a414b8f07036e41a417c80cd20be196c833826d1f2e010402e840b0b82160a02ec58d00ba00fc2b583691c6e) (ReplayFast.packedGroup 6 0x3b34762851f2de63acc04887b4878302bcb7788470f7e139c1e096f31da5139e02580af2de63b7a1e0c3c1015d12c607d8139090a0e8490b804b015e145428b8dfb1bea37b46f8861f0a3e543c6f487e91bc903ee09c84850742012c05785150a2603ec6fd8ded1be25bbc372851f1082139c6f440fb81f612c2273c85f1c4206cc28540fb827212141e98433009602bc07d8ecd09ce3b1207dc2c10076145407d8f99036605c4a7f44e78272121402480af0a3e0f040b78eb2878314541e044b18272012c05785152e02364c6c583c18ad236ba1d0c49302710b0e28c85172db904e609c804b015e0b0c2b7803309620e843ae83c110163afc206926309ce20443df88829017011c0b7475d858604e401984b10742011c0258ed703f205bc75b44e7815e012c1e08e6487430b0c09c8033015e0e8440584e7102620f43ae96ef10c6102c439d24f21022042431c4b1009602bc28c851510c60f047668d9509523afc206970707d6341c71a85bb2e05218e0258ed71d8a07e46ca8eb690175cdc057475d809602bc75183c11d550e8602580af1be20f046fd42c3806a012c05785150a2636b47498e890dca147c74082c310ba0e82161c0351b5a02bc0258e931d12147c74086e50a2a144c16183a18a1606cca0c42c3815e012c7498e890a3e3a0401a8dad10c6228c1d082c303b239b21d0c0af107a5bbc7428759006a36b40258e931d12147c7408429027237841d08d951cf90e8628c851700aa0e8429e82c1118d04e601a804b015e04e46d68e931d1235ec28f8d851d01147e20996de841b018402f89868273147c00d804b041a3b5c6c5875d1be200fc0fc8eb7014e0b0c0e681d302721b8a3aec04b1dae00f40fc8d851d6d083628f804b015e202c01e83c11b26012c057803d07821d7476f82471c3a04842b78e65041a3aac08b881d0f7e214a106c20d09311d7602080af007a0f0400d804b10fe3aac1f08065011e05c40c3818f11ce399401482b9113a03fc766895f00a21d72405c51f009602bc01f83c11bf627946c9475d881a3afa28fc03f09610f062b783c089cf0edc1cd926b131112c6057856f006a012c6e48dbf0783106440596e88757362c20c8d9281fb029c05280fc8563420442341f99d3a2094a8f403584da00d208dc5150a2e144cb8d8d08822f146428b952281231d643f494df1d3d00d602580911d26124c6fd80351dae06ec02584931bf602bc2428ecd058203eeacd96ee80a312a422383ab121a046c2998050812302bc02580911d9a5bbc421880d2e2e3b5a048c04b1dae012c05785150a265c5c20d880d10c214240dd84891bf5012e0578f1700960ac404881170ade145c6d283df07920f846e18db101f6359a08bc0af00960ac404881f90ade0f042fa86d9022e17341f083c91ba2145c7698ea31b1603ec72e43c1815e0ac4048856f00960ecc44d84e703f3177439185190a2a07e438b8513084e117422b8d271a5a243456c93a507822f72158c3d3009503f671497071d01024602580af0a2e0f7c1e483e11d1a39f46bd856301f63932025c04b056202bc07e8f171b5a02446f08e89082a5b94414884309125be2158c0fd015e15bc3ae80fd01223c5c0578d991b7e0ac4403883d2dde12246dc42b1881a264207ec091009603f478b80af1b6a3a046f482b11d6d0bae2ba85f52a66579c4d942b1ae2e201c41e96ef09123aca048c04b01fa3c5c05785150a2602441588e811d6e5c5c20d8872856302bc78b80fd00960bac2b180910eba0ac441496e5082a3a22158c09105d6158c3ae88611d12145428984152dc5024617585190a2a144c6d68db50962102c9278dbf100e20343ed881310c25c1c1f683eb0a12367c04885bb037a096c6d4830706220ac46d044b18a3e20342588dbe8a3f21842fa86d913b636fa175c2eb1b5a36d46e18575119e3744a9995e70b96147a467c40b249e36fc403880d10262184b8389db1b3e1b64adc42eb8a2a144c1758e8109ce102c9278eb710e721cc40644e78bea1b6408b8eb685d70bac04b85150a263a34273840b2dca5c4c744487383765c3a273c5190a2a17d46e886d90b7614441f9868f1052393444682b90c910bae2b7875c809702bc78b82eb01fa012c16089b70f7622343da8813086215f44f085f52b221b64324868f0a223aecb838e308097139c0258d9889cf10c42be92792b22097c6e942eb9e2e012c1758d990862097c9518dd285d702bc78b80fd086215f4ae182eb09ce14542898d831b161054b8a44e78a2a5bcc3da883d248e139c2428eb289cf14543da883d248e204cb728415090a3b12175cdb51ace5bcc3da88132e0e56446cf40fd8b9a3c5c05784271ba23c9c2be85f50db203f46e18e8d1da6045e28a85132e2e106cb4540fd884e02bc78b8f270afa55ec2fa80fd1b5a39f41758d7b1c06119c6f9811726090bae1dc8ba8822f02bc78b8f27084e55ec2be80fd1d1236b44398e850bea145c701846708c237cc29997710892112c2738489142a045c10789cf1bc212dcb0282c103760bac1698b9a90e700dcb7788470f7e21cc72640fd919e03f46e08db081fb00e443f8e9f2dde210c40680fd1d45233e21385f50db214542448ce110fe36c47518de50836233a6e0c03f10fd1d762088e632dc911062b784410eba497a44ed6ef0c3e20f444e8eac9b2b)) (q (ReplayFast.packedGroup 6 0xc03981f3000f0eec01985190a2a145c0a788b70a6a201c4088809102620f43ba921908e211bc00480070a7e14f404183f325a20bfc72a41f3ac4a092a0a7ceb3048e0dea09cc00300e625e412540af806a02bc09c84871d0904e60578e8d0006159c72680fd006a02bc25840fd856a05e43cd400381fa001402880350a2a053c6ba8e5107c2019409c80912a6239541be8dd9086a121c7328e5900065b820a7c0fd073215940f9814f0f7a203c4c880051afe362c028840b075610341708d82829f00d4429814e83e70e6407e8005006a07cc1cd83a1892a37921cdc399000a03f40f98035103e1ed441e96e103f3121c74f41f380a20f84048801b008200d403281f906fa54c4014817101fe121c1cd8051003601040f98dec873715944f8439981fa00140288ea71b1e0f2403280410ae654c4047801b012237d40b880291cc203fc4f840fd800a00d41cc84911cfa0f8403280fd2a6220b46f08e4d0f7e207c7464399806a12446bd43818122033a1bfd32b116d0df600d81f9079a01041be4139814e367207ec051003607e402080fd02720df60ae9647098e306c22f4247a696209474e41f9879a019420041f3800a014428c85150a2e102c2148991100e204c41e8471001203fc1f6802900ca3a6a08dc2a32a41012e47c85772ab2012c2af41178aee579ca998f7d0a425562002c035090e046c1d980af000a014428a85131d0a0ed41db8ec91b0e03ec1238ecd1c22045c40c881710c2209c74e8eb3085224640d98ec50832142208dc005015e046c74281f31d6607e41bdc0511e2e3b32161c93920ad07e62078e9d104a38da0f9c00502360144053842903e649946c341f3800a02bc08d8e850b560e6a0abc351255d04e6028840b086a10a474996e71d01046e2438034812302840518d70800b02bc00280350962001408296e1107e205404883b307be0f840ab4091822e3824048824701f635ec7498e4d02f215b44f84091822e382428c8e8d2b12090c6bd4005800a201c3ac883d2dc2046a002c5150a2e0244b70847108de001429c838107660ed409c414f892a35aa09cc1f91bea03ec6fd95691be1024641f88150122046e4708117006a046c09c8247092a373a09cc2431c31046e1cd81f91ad5024641f88150736211c3df80910236363c1ef80fb1b2635d42b58852823700f4048883f102a211c3df811b1cc215cc429411b87c2045c12380fb1c3a55a420840fb806a1acc0288bdb086a44e47b64051873203ec1618039006a1454289814f083607cc08d81bb0a122174430883d101a5b8445d896306fa0ecc0288427080a3a9c359813880a30e6475580511d99046e08d839903f20b0c01a863f1bca111c1e49625080a139c6e78dfb1ad60dec6fa84b72e4907ce07d82c308360e640fc803506fe07cc6fa83df0d660f2c6fd88bb0742201a1e5c427027107ce07d82c30836145428981f2829f0e640fc82c301f637c41e583e109ce3a8c0488ed30822006c3ac814f100e22ec76b44e787c2046c1cc8447096e568a1e5c1f91be20e6416180fb006a362c2438ec52dc220fc4218815101a0e6c45b88bb1d463b4c76b83cb080910461cd81171b16091c70a43a18eb20e6c08b8d6b048e373a1bfc2c30aca03ec01c83b51a620dfa1ccc0fb08220e64b728813100e26441614399882207e416180fb0a2a144c75b8de903e706ec2848861101a264208dc5150a26046c1cc8bed01f602f4574411b85860de401a811b07424d741fa8439003615ec7be939f09d2081c31788fd08aa107423b871d03e6145c2898cc32e0a2b8c69e9407187910762bd86fd0bd647421d0c39901f614642898bdd017a2b6208dc5190a2610746828513083a345c1cc8bd1006a139c08d84e92b2a3df495083a089cf144c20e839917a200d41ff844727c20e84a4685170a2634244ff80350236199c91c820518f5107601a841127c210721d0c1f901f637ec0dd8ed6873307e401a83a10732078c27394630c45139e01a839903f2078c381832d0bba18fc391871d0a2a1c5c2898d451a921bbc46088951b110e661d082c306f210e428a83990742144c1fa8d4508ae33bc20584e7006a18fc39187210e2e12ecb578d46874307e428a85130a1610741d08d0e8a1707e40f180350a2a144c2bd87030bee37dc2e693670a150e6628a85130a32349c0d281f90731142e6878411858603ec208841b1d6d139e28a85170a26243468483f51a71107616180fb083a106c76b42c3815e0b0a1f5c6230ab2005428842c39d1203ec01a83eb1d2615ec273882905863c9c74044e7908600d424a84872e423782258c4951bc10fae13680fa878306941f343a1834a0e6611081dc85871054b7241f9892a00d20abc3990586363a07dc03501f612546cc40fb806a146428a80af1b5a00f407d840b02ae37242138db5090e36e4b7088411086209c40683eb0a6e498a0abc0af1b5a00f407d840b006a055c1c140fb806a03ec0abc807107a5b842438db881f702bc6d6803d1b7e55a46e480fb1b6a00d42bd8f268273173489c93d881f736fc01a80af1b5a00f40fc8dc90af656446cf9707105221840ab89da815f124401a4091876a34c46ae404b8b96148201ac035009604e404884851b71024601a804b0742366405785150562491a025c139242e012c0578517090a03ec25883c11d92) (q (ReplayFast.packedGroup 6 0x129e1b785dd072209b44e28efb203a3e7c8108dbd201a5bcc41b81050582187c2de87b50f7e1b7c36d94dd0f6220f40b985850b0e11cc253885103f1107e242841f04da405220fc491090a124c43a887704da107a44dc52308cd21fe1e18d3708bd107e80d8f9d20d63f7a20bc48510fe105c209841f0fd2402a20bd015082e1fa48ea487f8922124c43f8413083e225c29e87e92025225e3f48f9a90ff1244249826d1df63e7c81085e7106d21eea76854329e921e67d0853d204921de136901690eb0f0c2bc8593274216e400684bb29a5218e8f9853d2131217e7c28f131f2214f47c4485d9d0e14ba429c2c525b5211e10092e086170adc185483f834624fa40cc53d2321202e02e86e71e291d9e2428f228d9f1b3c48d46eb96fa2c947378b4a8a970d5ca0086d5282e4dda216c8db11ad0c7e1eb831f08660e0218fc4850fce0c7c7f08fdf0a7a1244069431f890a09b404687e722ce1244069853d22d9034e0698f4f008a202c4f6831e81a70f4c3f3916f01a6279c16b9143037a10b42a591630fd245643758fe703c608ac5ca841f077245d493f91728dd7485c29291730e1a353c1dc8c768a97450c2a5852504d645d22a5d16f0fce450c0de8fe703c61054115442da28645bc3f384330862078c8ba870d0dd5034e0699173242e202a069c80b0fce0f4c2b3881922b20ee402484330a4a275c8ba85450a9612148b48105107e12040539283085a034ca59844b0366075c7068f870ece1c9c46f8cad0cdd20fe8b4916f22c6104c26c8cd509d6482c5014819901610cc4eb8543102f4ff400280d090173f9cbde826d005a45d218fd0db2f7a098478b917484b70c7c12d47e78fce3e54136880b20b11f9e78b881720a6416482a84190fce264440887bf007e59bc13582610546414481887f1014a586c1b888188fcf205c829803f20aa416420c83170a3e20443df826120621f9cab84819814a2164a928ce704a5205e1e98525102b416421980490b82098481846a78d4e377a405c25f005a40c2404c3110cdd20061108c688fcf279c3bd866e8f570f3c4e947a9a7fa001214bd2710e860a5a028c65d00a10b7e0ca824f05bd0a1e0aa821900fa0a1a3cec0bd2f190dee9fa837a84571ea4347822b160a29a43ce8bd3170a249c2618bbc8f3b1e745e847a98f3a2f542628bd084571e741158bd08f3b2f4c53493d5170908ae5ea84d104550e666c4833d05f74aa4747422b84562ef45e985a90e8a29a45c280dd2d6a5acc4498235115a22e45e68ee525262e9a115cbd3177a29a45c280dd2d6a5acc449888f046a22b494a92ad0456093c5d8422b84564acc2d4874506860d1c5cb8bd705f6190c5d394bf1dca2f32115cbd114d21d1ca53886d112a2f4c2d492851709056e10e976a82130d640ca8398805b519c056801f0b9e4c943ce802d0d961d3c0ad92e2805b1e74a3380ad002e17642e7932528d2278493385dd0be25a74b98857b04563a2c30d824304821db44bd81091006279c24c8a9f12f200b451f479da8ce02b400b85cf264a499c1a3867306c217d4b98822b1ab22672115c24b120a35c20adc5cf04560d940ff87090cd615ec32e963902b642820b1c16312411e6e39587351ebd1da69e995c68ebb0f4c392c4c508cd1c8e1f083808e43019c8fd471d9dfe09ac77947178ae226dc11980311cf23c4a37fc7351b46031c22f462f80be115226ec56d136e1b943d4413d827a13722fbc0312ce116ae24891f08a7b00ec29e456b8ad625922b7cfa3204e47d429e90188ad740dc57784f715e915a6844853d936e1ef495f87b5107a0b04aab924709fa492a29ccf370082100425ad37d112e1892034c4b5089e01a229bc2b516051486176820e80d7019c035438180820e0228fc56f24c51466b038ddb11d51456052944e82eb07840ba44098e06102428a451793d2273c02645158c6220d400c801f00220b1c1a394950a2a145c116835f1eea5864129851905d220040a745198e06199c6a644098cce1022289cf37049510263188515092210e411686f90dfe145c28984090246119228bc2c7068e5392204c515092210e431882c727c61bfc37c84570a2e539414e89370622007c468840906e2153425c8a188a2f124428a83e107be10e428b824a8a2b0d1c28a45178dfe1be411685c305d228a486345158c620b1cbb886c1053d144e47e83f716dd142e07b84e7a4265b0a258c44d075110f66028c7315224f5463a43198e061bf46bc42e3a5d25d5c4fb82e28007000c18c441180064962207c003128910360019202879b000c5d143cb80061f9a1d5c00328090e8600192248737000ca62439980064f5a1bfc00310ed0df6001879c86f7000c3d541fb800607ea170c0030ed10abe0018724848f000c43d41f9800621e20f9c00310e9053e37f86f90a3904e610f81dd1c0a081c17192ec82631d2c47240fb80c250ea057c5eb0b26278a028c9f51e7500d68b782af222500cea908a36801315dc315855e800b074421e4003800600141e78035000f15dc2c99542800b00147518005006a07e4002800307be03ec7558051242e39f420c80351322201c41e96e10741000e0028051006a00240018e431cf9000e01a8487000a0024753800300a23a7c003837f10163792004c139015e000c01a80091cc23b2409884951be900261e48139015e) (ReplayFast.packedGroup 6 0x2bf45928b2716362c8c52395cd0e8a179c2828830825f1a8c0de8179025e296c5ad8b49161a18dc5bd41bd943e3e4c12f903c83732de467e807d15ed04be1ae86a30c0604bc375830302f21fcc18b81b78f761c5a097c74507421864349867511220c5c45081790f2e2da2009c3d50af216e42ca85912bd21444083838f002600440079279242e168c248846704ae131c9598755110201dc35c90730e7a12dc54f8c571bfe522c4e1874506ba180c1d0412b8b7215341e083e7080e081c654410787aa15e41c7801305d503ae160853701a503363dc8a2c818b3be4780853d1dd1027e7f08fdf0a7a3f9a02cc3d30702016203bc51d062a23aa02cc49301a20164bab804900a61d744e680cf0446087c37f95d080b348fc029849109260344bb880590a8e53ac02481d700ee082c1a7890710023fcc6f1896c80b3034404f977100b1027e24981b3247e15842428525092253ac029885f29c2027c4f591c5077247a204fd1f30772474a02cc493036648fc2b084850a4a1244a758059013e3c4c4f58f90813f53ac24884930a4a121402c809f10c647b204fd4eb092614942428059092606cc91f85610a4a1244029809f054600c4a8687b50f761edc3ac888d2432574c18b8df9212a41fc30f95570c96162402a839d2a961b8436e86910c020f3204fc493247e15842928491013e0c5c07e9174813f124c2428491036648fc2b0852513d6425404f85371029027e6368c7709f224d49058c7080ef075c4e64059a11e47a47c28d1922cd014e1e1849100ee121424980530092149491f85430ac24ff402c809f019a03ac8f88317233e06f406240eb812a03ac0838f13037a3e22083c095057a03ac01883412aad03ae15e95d31e26202c4bf40c5862e467c0829410812b465c40c805c80b30f0c0298525090a01dc02c84b726ca42e443a91e910f63e1424891eb0926423c4db87b50f82561416c8d37247e150c1d780ed098a4ff42a387e9089a14c4299908529fa0014386920b0e5a4ad202cc3c308cd014e1e180530afa0e3c006801300b237dc9cc9387095e23ec90e405980b20f0c029849305ca47d443a848500ee124404a80c501d60af492e40eb862e3dec08282bb025e1e2c3dd82bb24e609a481240c589220f0c249887500a60b9402c8077090a02540f181b70a7a3fd40dd822b082a1fa48c540958afa0e3c9d8809525d60aec15e8316812b47d41c88095036e46648ca8105136e555c30f85710f6a1eeca6e883d111a491c23983e90d7a569c34b92c11095025604a8269204102568fa80c5012a09a43c5901d0f765432062c2691f3d02569258341106d01661e180530afa0e3c172887509261214248805923ce478c9d8908d05825bcc3de92bf012a463480a81b9025605e48b24059818a1214248805305ca21d4249805920363be480b8f9d2de61eec44682c11fda1ba4324869b1fbd0316029849305ca21d42428491018a105407587e91ef2420c8ec89b12de61ef495f905b22b503ae3f491d6818b124c02980c5045606ec0df805900b9031624981e3012b014c02cc3c310fe113c98c89e10bea12bc380895480a7124c24280770922025402991eb00b203347c24059a032423c16089b70f7a4afc82d916680a70f0c249807709220254062887b090a21d49b2856f23ea217c08388630ace21fc21d87e90562025c26c83ed10522184029889b0a11014e0d981bb01d640ac029858b0c3e0dbc04b84d9105601641f685c5209a20b481e80530ed6002cac2826901fe0b645159068820f124c03b8491082a1fa415840c5892602542428077092203342b78491078601dc24280950926126c06691f5097a12dc08387e90562025c20a84d9057e0c5c07581050376482c3998cd516ae1ddc03e80c4857f136420a80970c3e11bc420882707da10ec22f42b18ad24782083cf131f220b04082861f0f122632075d027062e06ec11584150fd2478204ac48500ee0f0c248901f23e2479430f8493212a041404a849b056211ca04ac10506de00dc9b2887b21763e2402989b70f6a20f404a8757248e441c04b84d72b1a477203bc0cd00ed027e47683ad019e03440758f8680ef0f0c083923f0a86205c24885dd0e1a0f0c242849310ea041c91f887f08761fa42b089e705ae01dc20b85dd0e1a478c84691e71f0246348b286e702f24ca42668b3a80ef177438687e9247e15841c8807706fe0c5c7c591ef22de0414a82407785ae279c3f4923f0ac2027c30f86e50c9a31fc452841300ee1efca868f0d1eaa00ec15f409f8fd248fc2b08317020a027c8c582bb1db1027e01d8105009216f426c94db1052210c238849b0a76013c1b6809f04d61704873437f86de187c135805d1eb246248ca8e75020a5bcc2de88370f6a1eec3d986df0db620f444685850b0e11cc1bf884d25d65374ad383e8882f105c1359192882f105c1358f56882f105c135918e882f105c16082bd20c5105e01886e504661eec446864d0c9214fc1359063230e104c26e85a919b90fc605886d12b19041e20f84170786124c43a84910fd221fc21d84a704da041c18b90131e024094a6d882d10521efc421950d04c21d8415d89d51f8a04cc1888d90820f17744e28391020e14f444b41078dca187c2de84d929b620a4409888d1086218444483f108ea11bc283850d0bd219d4083821727e1)))) (q (q (ReplayFast.packedGroup 6 0x282a01bc03f006e3fea1f6c74b0f0e14720c1c2df07da131420240fb830603ea202c4c908cd0fb6213845707da117cb7d43ed80361cd439586090c16247c12486b687b7092493642df9e5647d416f83db099a1244936885708be15021edc4c51e5647d41ed8467084a3caa16fc24923e90ab62c4903e84bb4a543fc82de806b0c2c01a418b9e9a09ac1b98f3f04ba27bc0c5425d8ef63cc41568d030fcd08de35586b11ab5062e0c589591e81062e7a08f490832106c7a68f171de1025e340890e8127005c00684b48073097411b8dff04ba129c2498e8304be435401c97bd0af6188c2478f270b76434c86897af104a553a01ccdff094e124c741825d04be4354b8b88071026137486b80390b761734868954f09c100e6b8b880d111a20443df8775100e20f412f85090126153c2a3855d0fbe1b1479386d90e0243444b7911d217a0a8c089863b1552434c01c84d9219e11bc1e4849b0961024e409841b04be12248698039219e0f2420290d1012e1364aba83ed217a10ec7038852807320f43ac825f1c4600e409083b50b12566424f8525114e024c21d853b1e42062c078952901e60eaa29dc18d008639141f0902d1e6e006c93986e305460442292c04f00aa54c479045098c3e138624490d289bb5c5c406888d0ae60f7c89b8d970db21c0434786ad0c8a255430e84cf80362482253cdff094e10c42fa870304ba37fc1a687e704be26ac86a90d1134e121486944a78fce37fc12e8e830ae6097c86a8e4110221efc25389b72f79129e3f3825f21aa06ec7be857b0c461c0c2e484a7217a040c156841b2276240c2b283b307d6435a253c3711cb50dd61b08d6084bb37fc7da84a71fb2133c26e8f27084e49fc2a185470bea3f8c36c825d1fae0dd427089ab0a6a3bc42cd895b1fb50dd601f8fe709a63f1c29a86211de21d8c2cd837489c3044c41a44dd9fc23f647da8fdd09c213743f38991100e204c4c284891fbd13767ec8fe709c221ca267c57b1e4e3f742538fe11efa3f6412e8fd70e0657cc1b88e5b090e3f1caba8fde894f10c42fa825d1fae1c0c7f08fe7092612143f3853d1fbd11f6064804c84b7175c12d43dd8cba04c21ebd5e326450be6b47825d04d23f0204ad2b3012a0f5c232409587ae124c2538095011a11f4a76857f0e1a0f7402e81e3098e133494b831f13ce4ca417c44a788fa016204ac47d2ac2023423e94ed0afe1c347948493090a02544f382d7120d0f7623e83dd29da15fc8ce808d23361c348ca86e5094e016402e91951fe2078c7d292b8894f0f74046919b1ad2439223ec47d086602341248fb688fb0234212845908fa117c022808f0866232c26780250ede0894a738365227a12fa23ec08d004a129c47e962b0892570c23e845913ae124c3958735011a078c12494d91f6e12fc267d19704da3fba25fc189038616a45c444a7871218f223ad2ef014a07344e38a0488e7017415a964488e33edc1358fba88bf0194317441f9a0233e45e38e3f19f9105e30180dd241e4e2c13d441388fe5ea20fcc83903f10f0e15b869b2aed073e2c981ce875b1a6c220439d9ada43d2057c5ed00361bf438184270cae23f422a820106c900261ce80af0ede4acc3a7801b0b6e16cc4e88027216600221cec0af25c208043b7874f003616dc2d98027073a1724863439da616173400440afa5c20804959874f003602bc00a9138815f15d400d93032bd602bc26d422984520dde2cc877084530ddc11485430a8e17b42308463099e4acc37d84be845308a41ce92b308c90e7611483772a0e1d3c37d835f17e6081c230812309b508a61bb977104521d3c1ce83470df628541af85c3139641f426483ad0bd6157c7938eec875b23ec25c868c873b1d3c959876f0992009c315836b08c50dde122823f06ee17ac1b443778ee208a4664897b06ee1bec471876f0bda009c230437784521d3c28e8d1306d10db617489ca857f4c6c11542bd8b623802108c74f068e01b2101c431002507562128012839f0f3c9fe40eb839e0754107407f857a1ad435986ad0926004c21892170b4601fc0f18e050442092409c859703ba500426280eb037a1a8c6ff8179166a2cdc1bb94cd2cb101fe00d82bd0d6a1acc35684930026109421883d5242e15e42d1807f2566279ca738365048a119410881fd03fe08042d88d63135226ec9d580170976534c10184550bf60db4b338a9a80ff006c15e86b30926004c90b85790b460d5c12486cf10ae17ec21283570c36006c347843108b2113415f807f01d703ac0de407fa3ea06f44d686a31bfe01540bc83050fea1dcc03f836d192e323c1bfcc1123862e821b6cdab19122e7c81d8c92857f1824ae78766857b1acc24982d706860924359849305a60b5c35a86ad0026109421892170716121415e82bf05e606b472f42bf848a1acc169822d05461ad43478f4311e603fc8fa86a31bfe06f40bc8305025a4afc3fa42bd898a13342428493242e09248fa82a30d1e004c21284310e62581c27496c70d4637fc0de817916120c1471787f5020a1e32158ce0525c904ae48d88e88027004c262812a825f1d2c443412b87aa119a009c3d508ce15e490b83d524f20e3c00784610256131c00982a329da16e4af18511020e00441bc85a325660d0c3aa8257065a0d4444086b9096e12449bd82d91bfe1a8c0de8179025e) (q (ReplayFast.packedGroup 6 0x17dc00a80070aee18fc2d187550246116447483d7098e1ae495996c5096e09241968633068641cc35783f104e60e4c3a284110d3a22ac45888a1112a1e5c3e98c3a882319dc33a8c9e872732fc56d8c371a4a2f7c5b0819502aa02f42084273888a0e4c2a982731789154e3a2847b1126224445688a10d3a1e5c33a8bea888b2a943ec87608727037c05e821501f21e043be8785115a20cc44c847b194a1a7438a873f088a33fc1c98d4288f7180430c43f182ca4cb457280b528520fc42a9821508f6334c6ab938d18a5154e5fd8bad0c222fa223dc21501f225243be8cd104ba313a1f8cbe11a6630e44918cc085bf082c4cf8c7b09a9045e08b84870bee1acc24a801b0aee57a4288846508aa08041058c7b2d56257208bc00708ca0fe4214844b13a61acc24a849100360924026847b02ba0894b55400787be18f437e834f0d660f7c31e86fd08ce274c2c780070b223f3c2bb814f098e092408b84870c660b2c2a9849101a21ccc22a83f10fd20b7c26e932d277d1fa61ef80070d66274c2c7863d0dfa3f3c2bb84670aa6092424882cb090e18cc068873308aa0fc4263811709ba142231ec3df0c791f6630087452a311f4e30186198e8a18623e1c0150317062c71d4183830614da3dcd04f032107d610e939103ea289a3d9c4ff242910be3a184ff28ad055e3648156873f10bc06840ed81da0e7c0a843198bea0c6406847ab834e0ca23c9c4bf05f11e3696183c127b5173e2e78c188ab301949c342eb9ba21564175474b999e1a2c6f743c58af20f14aad47078e961c1cbcc478b815202c422a469591fa136a32ad03b1a8d0fae1f58f351e710fae1db83bb2255012e7378b46802b0f7c00a878b07d65a74aac865500950fae1f58024802b1a541f586950f1600541eb478ba2721c0c00ac02500291a562db8bcb001234522c3c6950b0e4f023c4c8ed27e51dee21484548eef1f6402e458589ea44b2281c5030b091dae1a892b28ecf18043a494368ec32be456d8a8714de05b455c45abadf6063402b445f84da4382200d55328762eac4b940ff878e5742047c08f08be1192014c24901fe10041f087670ec2011400d96fb005110063b380ff090a47ac81384930b560c5c0dd95d30a6e45d207fc0ff237a1d841f096fb0ed503fe3b083e108020f843b08041253e063400d802981220c5c8ba80290a6e03fa3b0c24923e61ddc3b0831700ca474c8ba881f0f7a203c34b8d5d23791dde8138761062e1ddc8de85ab037645d429b848523d6574c12487668eef1d843b5c31723e2409c20d897522e91d8602f8061031a47c424991bd0ed6409c20d876112b11dae02f8061002e171a3b0cf2905461d823b3c56d2cf91d8e012923c8ec303ac02b475da982092c2c995588ea30d3c959473d8ffa002402845978a0a252a15fc2bf0b2e166a399c04d023d19be33782b7141d1cb65218a9e8a5700943a7852b0e191c7638e869b1f1a05e484c471d862e05e47c847178d1a356a389ca5b14be29344898a4686f7065c1bd46ff8e863284a2d46fd8d66274c7c185910b1e053a374c8f912351b9e0fe820522aa4bb2372c9bf00391b86bae87fe8dbf0b1c69d4139828204e236ec26304de1f0a36dc72f09d11b4677a8efb1ece3e2216fc2df04c209b47df42479142091a35ac447087103fe07f955302e25372358ce1720090cfe13590e4861f0cfc1874697886601622eac563202115762ae85d48043003c010412f8cba04ba348c0a904a518ce2048e5a8bef164c3d5403f807e17da18ec1fd1aa50b76103831c8093012416e451b8c66146a33fc5eb0fa5198e1bc93ea845b08b4a06464d8cfe1472324c3e127ed191602293b08c6f4c84275462fa712083a315c0132a3918862f68cde8bd300944dc45d785462b822eac5471dd90c760fe831c8b8b20244f345c1935e0ba403b45bd86c20d4cb62879911d60a7c2a395f28b7707741ab441f883e2b2a269c30b09a516ce05e8ad48b3702f4549459781860afa2c5c0c1018629c22c2c793288a07c442288688adf02f49a8933527d115a69a69291129d150e36489468a8313fcb1d453f8e86583a292c743294d142658d852516b214245af8b5b14a238fc11585e30c061f0c737978b049a2d0c0cc892e8a770d0410b85030bc62d8c38d92d88a4b14942618b4e8a4b29445ad850916be1d04292822b2d9e178c05e93bb163514963aa850916be2d6c26287992d8a2d745a18b2d0b521afc3218ffc85ab585416a450994a22d6c2928b5d0e8a2c6cbb8860301ba08ac9d289230a1114965ad84c914a25dc41158b1b12462d0c1a3863c8a1317746738b4289c336cca0444dd8d4637fc0bc81bc896b25ec9bd44b1877234621c7c57d07a6119c26384c5071e0044248849300a6004c04684b105a60b5c47d88350be912c6959894d0bea23ec41a8de315262a7c63e8b2d124e301a253c71d04da09a47ae449fa9ce2a7a106c0410a2a340c10684748937180c13c446f89d613a4102943c87ff0fdc23342dfa03e097c88341839b660c2a01bc03705be124c341403785be00dc6b983e12df62eac75c40378036060c16f83e12df6552403282490e26117c0c084932e7200dc1ff846f0baa0fdc1b896c1098a052c128446f8306092416f83e12df6006c38984932e720194aa481810cc62fc21ffc01b07fe0fd433184670ea2) (ReplayFast.packedGroup 6 0x131c5a988ad033a1d4463a41739592131c5a9977119fe33642fa896d09f2030480f878906de3e2484a817922d9042604c822719e22f140cb81c719fe12dc263822f19d62d4c65b81551592086419a86c3081e30aa04cc17319b22b2404c81fb19fe5dc45e280bf096e33ac1118b5302aa086424784c50a8604241968cfd18ea07c417f933e83f7088c5a98173013212dc67586d903f6131467e873f25660d141a7832d196e31d44b686bf0c8656940ce4223898e02620b9c09902e6048c67f417382e607ee04c84c703f62d4a0b9cac90132116467180df096e33acbb884c7044606942628cff16a633f410c873f256624fc1a28c75196e190c0ce82ff06b254bc91d88b302e61d6a04cc39f19ee0cfc67f87430b8e2b2410e8cd90a7e13fc37f8869178a228404c8345196e25b4a61439f88ca0cfc67f8ac919ee128c2b6433f88ce1d3c3649355073e081c10281fd12822b2400d8465067e57dc1fa8b5311fa565422a84770ab212240c8439fa472123c1a3854324124d1456489410cb631d43a786c927061c0c1cf84d2891f150c63a8941178a1d3c36488650e1233f4970876f03fa2d4c91c812505fe123c3f345c78b8e33fc4a08543178a0cec63a45c7865a2b2467b80990adb140c5e24099959233dc0d981a50c0a35e449f8b531d721c9c63a8cfd1c1e0bfc04c8cea867f33dc5e282130cb60cfc281978f19fe1dfc3c185430d921e844368c75274e0cec0928cfd038221940ca8347196d0cfe06e8c2a83f72f1410986d9038e33c425b8ceb02aa2b2432d810901be338c22c8cd901a217d44b6931d203d042607c8781109a18f40848cb682e704840b981fa860f001c125426b84d609a47ff42f9899227e2146c62f051a23fa0e9c23b135905ee048944e82d3186c6958e492829013e89f804f02f605a48bf8419232905ee0bd919a809f05a48bf804f12ea01720bdc04f00ba05a48bf817b039b102c4ba417b9e2e46540b4917f009e01747f88fa503c6106c115416982d201648cd41698d2e4392027c1691e2e013c73d919a82d33edc01682f8809f08347ad8031005a4bbc23a919b03a60734027898f215e15b489f816904660cfc3da911b0f821f6c0bd830729c50cfe19f820d014a011c4e392ef03a607349c74169867e02941518715008e44fc15282b7223646744e387c902d24bbc2e39771261e019c04b95248e2b017415a913e88eb011c23a47078036010491b87aa8dfb446415d434982960b5c16983490dbd1ace248913482c308940b04699862214620e5c1cb05ad193600d8a2f26ce039a325c20d0495191610d821d149d071e56484fd032e06cc10a81c70cb61e8c3c193b9185518f625b84c719d61314a598b532bf233f2316cbb719fe1cfc67e41fb816a03c40ee819303f50b8e0a082e28c571164672461f8a0a407a158c141056118666118acc81c303848e483bb2e9517be2a7823f25b50f461e8851d095e15622dfd1ab1ec6346483745b9aa4243ba2dac435160d1656778825f1e41163e64e8a9c88e72a8454d84f515310aee23982b305761f9a2afc01b0abd15c63c38a8280b3124402c4111a54a3baa006c00d02210fa61f484988a5b15d42d886ad0b7d14ae32b87de893708d424d442b8bca14b21f4c4bb1b6d02ce4cc80b283970b4c0e58ddb14550f66300860318750f0e00b801f0c990e1e223912086df076495941f580fa07d21aac5790b710d362c8858f142a5a72197c6930d321a6c1d042e5848a0bc20acd33711fd041e85f80d3805a00e2062c435293e415c1aa8aa6817309b404fca25056a0a9482640038006226202cc43100930124172849300b20f4cb6d84850c8a5b6c1c7857d1e4e031420a83871ef10126242804909260e3c02c809f020e0d34295409f809202e4069809f002647ba069c01323c502e6009916a813f187c2b88049092614dc6e688830db21eec446864b0d1e027c849862b02f2537204fc57d07b214442f7404980620b94249838f00a601642d1856701a612141b783d32db60124197861f013e14dc44194cb1d59027e3f3809f017227aa069c493071e014c02c848501a503f62b381590251034e2b380d301fa14dc441869b0f7a1eec3db92bf111a48641f485d520f2416c80140fd8ace00c43f389b7058214f41e187b50f7a1edc8a883e50eb21dcc90c83b90856114a069c0d3062e159c29b80fd02f2471c258c3b911a50f0e3f3809f0a7a10548ad436fa2de47342588316865f012419787e720f60ee41e1432f936e0cbc3da4049809245941e191c0865f0dbc082832f0eae01548a9452b8a56105443c90168a57477c843853d23ad058e16b82d3068653c2012c52b0b6e001c2da859505ae279c95986190e0e16c43a98365040207f475c85a308ca119c0b185550c5a43dc0128d6308521decbaa89a90bf615ac0c48dab11e118b629585950ea6058c2aa8efd1479058e29585b7256611942da80070b2a18642d887531d72009447e891b02c61b346b186c1222918662db8611801244da2fbc3f708a916569598007004a0f7c2338971013a44842ec8d628a57001c2d8852b00fd154e2aa862d0c623af2222c6c9282d10467378a4c87e32244450879685930b243f1439389ee30d2139cb0b168e2ddc0b68b20822f0344253400787be001a00ad00f00b9001e08b89d30b2a006c35985110922))) (q (ReplayFast.packedGroup 6 0x2a7c17780390b52270c73b872c831f022c04384d500b206d424c96fb0197017c03284fb28c1022e11780870a72090c26a8ee50c7e15ec2438bcb0ce6188c1a7970d06c2356c338808b17120dbc0e48038811708bc2bd95f31efa2f2c04385390ce6090c1b083d1054618cc243824900b206d42058eef1c5e256492891a30fba448a043c22f0486021c2bd969d0fbe133425e808b0c660d8497d8716811708bc04384cd0af617c4243970d2b72022c12482e3019604763c98ea4810f063412a82d3010e112408e89990fd1021e12a818d05ae0d0c169822f0fbe063c0458087048606d4820973f0fca13ee39a84da88f330bc6148a7b1c7e2e0a224c18d00b2126212ac22f0fbe5a740c6824300b206d412a89e70cde0d849f189cf0932063c045811d241207943f48751062a3b94a0b87710a35095612a8f170271095604580cb030e063c2e781b50816256412a84cd153d09561248059058600e2117c243049201640da840b0bda17ac78b802d0e9e09540c6818f0dfe1dbc715822f0e0648b43c3866f153e00e44ac82c3873a097c51b4255836a1194121874f0bd617b412480590f5a095437b924d015d09563d6878709aa095434384790abd095624c94612df506d623383e10bea54cc12a81b50aea1eaa0dac5f5036a1c0c42381b504aa4f8490f41b588ce13242fa97710bea0b0c4c093ad007217d423381b506a213ec16182550892092c1af89810b66134c54f8049076600ca2d9c72905d248b227dc467036a17d42c5835108ce0afc2fa8981275a0b0c2ee803905fe13ec11591cf017a085c569871114f913ee06080c309962912224cc791e3e28540da42558bea119c3cd85c90e6a3c7ca9986e3036a5dc4b3f82c311f60ecc125934113020d7c1a8825508920f242288ff309f65654244866f057e00e40198a9e89f71cd483e9617260e16cc15f8a9f09f600cc77745b389a600d42c58d5f00720bfc284458b8b1616cc115480989ea4d623fec4db0b4215ec93640ad815a35c2330d26f09b5194e5428ae928da2ada328cac7185233bc0fb8cb4883b194437b841d015d0ce62ee833915f10f4e0fa94cc8663132478b802d15e22bcc3a283d30bba241411a8a850c065ac430b80e9111e2b6494a903908ae266c5688653156e3c9c1a383308ca715ec2a385f5099206d4329803913020d440c18a9a8ca70d4c82b45f79a2a08de2bd823682d317640b444139eee104a2d0c55f094617da294ca9b29022a32177d5b3166d05467c380e6821f17742d0834504420d4c1968139286a0f844d184011e6e0774702815104a650046ff83610486001c1778e670ffa1984262810f08ca006c1fb822329b210e2087c6530cc214a436b94d9090e147421c801b021d1ff64e1948b1496178c5b88a4103ee16a466945a18bba08841a989070b42077418e863d9bfe0ad40de45a180862eac11084950c790df676785a08037006c1be40ed803603b2313c01b0c4d15c600d857085bf006c16f47b980361ee23f4c01b209d1a5600d86948dd3006c3744071803601c21f6c01b07d90f7600d83dc8d9f006c36745a18036168220ec01b08391f6600d8cb28263006c09847c9803625f233fc01b0cfd1f1e00d8cae8e17006c38547af8036382a3d6c01b1441069e00d81a6826b006c09a47ab803626ca3d1c01b1a991e1e00d8f528c43006c310477780363c8a3b2c01b273d047e00d811e8293006c0a4475b8036286a3abc01b122d1d4600d893c8e6f006c9114733803635f238ac01b22b91c2600d91848dff006c8bb46e3803628ea366c01b1b4d196e00d89a88c7b006c4a1462f80362fc22fcc01b141517ce00d89bc8b8f006c48f4585803624722b6c01b0d9914fe00d970a8a53006c48844a780362402251c01b11f9123e00d873688bf006c477440f80361b8a0aec01b02b90ffe00d85f887d70a8c092922b0fcd0ee61a291fd0f310ec6a8b823287474c24a6083a307610e7eb86857b1efa17cc21384e886fb18243058f6e81970244065436f897e2c542b5422380362444b9e83ff08a907ee11181fb094d0cfe2f180508447027478b8f5d1eb2088c79f4319886a0c6216ac80129c5088e02e82b527961a5c7a841fb805a3ad20e3c45f0f59067e1f59125223e0ee4799410b86ba4a544249333124a59340a994a10f8e0b84085876482e72fd49d341099632093c5a04099a5a64eda028c19f02e62f140848cf7013233c40fd8ac90cb6088cb4f81c7001232dc02883350f5e33f2111c173033e07ec564865b0ede2d4c04c81092d2a2f1463a833b024a1ddc7f741fb82e62f1467f8341021233dc3a1809919e2523c32d8ac8838f19ac4c0419f95920cb404c8cf102e62f140cb81092d2a33dc32d8528833b3e7c7f081791df505ce0b9977119fd05ce0848cf7159208740b98141100232dc19b819d18ea0d3c0cf419d821233dc04c8cf109ea1af42668f8f285905ce0848cf716a6086c04c8cf109ea1af41108ac902e631d40a5834f142632dc2c2833710ce50b43fc863f05a905ce5a9810919ee026467884f5067a335c67e875302e61e6465b4173821233dc04c8cf1067a2b2435e819b02e64ea461541738ffe21bc2c24109898a33f404c8cf10212131c25b8b5319d62b240aa821902e6116467180df033a1e0407c80b51d1632dc1ac819b06f90676bb88cff0e7e) (q (ReplayFast.packedGroup 6 0x10d4218808907c21a0c2bd8561005a0a8c1d984d70816034caa382330f6a1eec409888d01960e748788f2501fa43d2065c25f031d0226b4e84570ee21f7c0068427156a1d942f98d5b282e06a426480890d1a092c11e8a010e66121c16940b3836a02cc2ba80cb069a15b46cb8dd70bd61ba4afb852c845f2ee405e8ab88453177402886150452224c42688d9184e32c45df8923158508a664d8aa31cee305a065c611016701640da80b31ce2032c2a187df2d3a08a426a96630f5e16140a3967705a108a63a9836503fa16144bd89f50f5e0b4424484ec819706d400e876f0ae21352059c059036a02cc38185eb0bda0d443c3800d09aa0fd4afb84130c4e032c34a40b3836a02cc2e685cb09de081c2e480590377092c9b284da81670074b4e835f00b206d4311824b08ca02cc26a8147268d06861698126831f53cc7fc415b934217740ad8ae915ea2bc45718a8528861af433a835d0c06091a0adcccf017a056c6268d3f1a922ddc1ae80dd02bb05541bd415b817a2684667815b0bba254c9b88d3919122dac6218d45198e05544938343079633bc0c98283004d056e1518126826b35546a8865515e5049e006903900390476102935f07fd046611292ed03224d7c0ae401d8bee00742629137003a17d4b4e800d01670164936897b0976092c9b28660803b007400685f508b202cc076c051176e5a742ee8479010e180c11a86172d6222d444c81eb158e21bc42e401d801a17d422c802d00b210c4a4f913704ee00342fa84592d3a00749b28086803b0074244800d089a17d422c802d0166109ca4f91372d3a12bc0439507117e044c237811d00ef0d8403b401d8bea44dc00e800d08b201642188427273a032a00ec0b3001a17d422c80590862527c89b8127003a2c1c0708689057206ec075cba114c62dfc9ea8b9e816700342fa845900b210c4213949f226e1f7c15884d501da02cc26d872b04423a2c1258d7900da3fcca17963701d619bc13b843c8167003425483a7093205240d0802d0165026e381818e801b0464006809b0e06056a04dc11901360d8400681350226119448283770b8104d604d81b5084e119400694a90972269204dc4c30232026c9a78d968137003408c89df013611840918357062a04d204dc5bd0226026a09ac00d08c2109c08c81230fbe4f8c2778abf0a6610c42988229045e04d4125422f85d22fca114c461024614c46ad96290a3904d66b9849882334acc0068135031e1f7c232802d10060f7c4fa897b023104d695981b508ca17b42f583df120a04d43c38802831f3df42bd95f306e246b20adc8572359026e29997710fbe4b22006c15b001a026c959400d801a1184218815b031e1184263902d084e277c959812308021f7c3c6418f82b600340c7846110ae10c41148d97256508a642b8a9f0bba08a40288a9118de1d1406f9491111e092c94a823504fa3012114c46110ae12dc4ef82292d3a0ea4016827684532b3c3ae8276831f00340c789df005a0c2c01c418f892a0aec04dc70310ae026a0adc465001b2414114969d098606d41c281350992200c25c84cb046a0ecc1ef8435084e0d7c3b88361005a063c2448637001a00e411789a1046e15ac0c485dd116a056a11bc0350b72097c019422f953e2e2401a400d920a04d426184c9100606d421384b9045210d41af969d0ee20d840c784890c6e132c006802d065a08d42ee87990d9a03ac06b822f153e00d411b8fcd04aa35546668e6f189509563a488712d62087454442379aae49246a8422f898600b40da8435099617744d0822f007208dc12a8b7316da5ddc5bd42558bba0bfc10c8c8f19163aa464b4237953a0bfc52d422f898600b426585dd2d62056c1988a7f2422291a0adc1b5086a17740ad8237043a08ba11bcb2105fe00e2117c5dd2ed600e417f8b1c82b7303c0ad8c08831f52a428d861b280216ea09ac135099214ac1b58d14826b130c0da410195362e7c62c80bd05b63ec2006c241001a227a065cf3d0495022ea83824a810f0164aac824a80b3022c0439553045e092402c81b5019604041ed81350a7210041af836112f644542a5940103b904d6124808b020227d41ed81b509761d4c2ac83650402136a080c08b045e08da065c08b0cca022c0439553045e0924065943b0fbe12d2065c08b07b606d402f806509b5022e0438f37036a1354045818f02020b5c06581348203063c043808b048613547729553045e15ec24a86592b720b34150969d0bd208bc1248243010e3cdc26a808b031e15ecadc95531dca12541668101289e04720c7c22f04aa34540c74255810e13540da96fb01971224065418f80b20924043808b045e06d424c9539086a00b40f1811c8117022c11787df0486021c26a8ee52aa6092402c80730bba063c12a834908020a7424c866f09522a7c77782ef087a1cb41b7c5a92cb109561b7808b045e1f7c121808709aa3b94aa98059036a09544b9829d0a9612643378c8908d22e7c6498823191d0dbe0c7808b045e1f7c121808709aa3b94aa9824900b201cc2ee868b04aa25cc14e84990cde12a454f8eef05de1c444e14255811608bc3ef8243010e13547728f372aa606d41af937b081e5bec24482070c1e0194b4684da831f022c11787df010e14e412184d51dca3cdcaa98073031e54e4244946726f60a74337843d08e6) (ReplayFast.packedGroup 6 0xd3c0da427387ea119212ec6b508cd0956617805127aa2b32123c0070cdd060e39484a682e7436457d40838a12347c56b8d0d043605cc0aa81830cea56249f840018002020a11ec4b714a908de068861e8453432c0298caa842310a430d420d9422263c29089ca8393159c6ff81c70d4626b434d88cc837f37fc0e39329037906ee2388ce91ccd06d610c8bc9197602f49c68c2e835738f48b640d3835206740d58f1701a506ae71290cd041a0b5428a41a9833a124c18f41a185821f9a0cec19d1e82062c7a684311e2e0e3c77881a11e8a10547a441a18afa49f20cfc4c3001106760c58f4d033a17d421a80d2833b06747a78f4903163d34004852306f21b64bb8819f1de2041cb8b880d111a21842878507251a06fc26b87e703f625bc79882c5001a2afc7a384d91e8a1734263846d08b2101a0cfc18b21163d320cecf49033a062c18c8f4c833b062c7a6857b0f863d2c2b28ef11c822034430819d092a1f9a0cec379020e3bc40c58f4d0012148c94686d92b7216520c5c5dd0315063e4df9696831318242ed4185854a067a0c1cdab2b3e1c7c352417fa5c24ab40fe93ec82d70a8c0c141678e861eca0afc0432825056e12494d8829b0504974413b80de0e8a08ec1410309026e163809a80cb0194b7e411982e21d2a076d5bb0011038619e8c008197086468d40b38ef219ba044c33504b901a6105806880b31fac557403780fa2212014c029270100ae0a087c8804f081c3e34009804e00ac0049136805702240048037054600ac0da840b0862009c02c8465016612ec25e80cb161212fc0e1856b00fa25647b440cb8862109c23b80fd035a0e7c1d38733093102ce013846500b200b40da84350862109c01b802b1d4a02cc07084af095211341d380cb06ea1262065c02b095212bc004969d0fbe00dc0a6813b0e660d7c3ab87090356032a070c02b0976009c02c81b50862022400480e101d903f636d9232819737741b0851c816705ac102935f023a1ccca1340afa002097c87a4089806e06d41a7869e804f12e40154009806e0d449708201036a00243ec8e2b0e9e17b401580890ec657ac01384db074a1192044c66b006f00ac0da800d01661d3c06580af005606d400680b30e9e032c2f680fd0946059c39884b90bd61cdc4c08089006d03f60da802b001a02cc3a780cb0972188442384da81970e94226867e81133b9492b942f0b3e4cec500403785324912015c1b5005600dc059408796f60cdc5a44037836a03f422b8037020203f4065809d036a0e1426484cb10060b1408c83e10d0600acb4e8bdb005a02241d982a30bba092c11a808717120624584856b031e057a043c1b5081639cc11b808682330f2407e4101869e594a07ec059006e03f401580cb027605340a384d50ea644dc65381b50d6e119433e87510ff9032e01b802b011206d4ad681a0806f00ac0da857b0cca125424895b9006e016426a966316ca415c065811908c900de1f0802b06b615ecb4e84cb2b72199407e81b5060e08d401b823d08ae1a3421a895506c2592c01c8ea5005602242ee8189161207240af874b2ed500de183823500565a7426584950cca18fc04485dd04821db4080817f065a0d3c01b815b17120624584856b031f2684300874b01be22d443893a51715056e01585dd02b63a1c345976b0dea0ce45fe80df0f39056e0da843500560cc4139819d017a242a01bc2350056022401b815f031e2f740ad8d2e831f177434586f517c62b7c9a98d3482bf00ac04485dd171206242b589a1116a30cc1c98b868203124424a81b5020211f482b804c8287139cbc7410180565a742bd95f3060e0904500836305ce0ba41638491092a0eccadc8007054606d420588f711ce04044ac9592820307ec0278e991a32017207ec02b0fbd032e0a1804c810f551c8d99577234500de22b81b4805706d4065845701fa1bec06581b5005600dc26a845107d900de065802b00b2189a015c0cb0352182c01b83af036a03f438189812ee20d7c10885ed094618742fd8059065a17ac36c8089010e003c008802b036210c421a851709aa1a3c3c385a3020200e43238a3904be100c79741018bba0144328868b245d021e06581a90c1600dc1d781b501fa1c0c4c0977106be08442fd8059065a02242ee8431086a04046cb8087046a09dc02886510e9221c40f5821d042e5ac4530410180b206d421a84310d06109c06581a90c1600dc1d780fd0e062604bb8835f042217b4251861d0bf6063c2f586d90d1e1e1c2d182450eb64bcc3bb8469091208a4266866f020100de0da80cb035203f438189812ee20d7c10885ed0946187430585fb0e6a063c02c86d90112006483e8deb01ce0a64648824b010e10c43bb815f0b461a3c01b8469091219bc11481018072191c83b8a390202163c34596668353016407e86fb0e0206d42f6812b0375063e1a880fd819603f40da88470bda17ac20e87871d8e57ac2c985af09b503f607e876f09a903f60da84570197032c2658464819706d42f585ed001a032c07e818f004e11920c7c66b001903f632f82bd0f0d032e1a8800c816703f400e40898166022406584cb0992009a065c0b3011206d4065969d0fbe15ec29f84870be5032e06580fd88ae0032065c66b0d923cec4014089816606d422b800d06a202cc1ef80b3036a109c22b800d06c2))))) (q (q (q (ReplayFast.packedGroup 6 0xb0e0fb81bf01d60cb40c893530a0200240978a9f0d920d84382863f03ce0d1c0d993d52d7e301c2d48457139107de1a381bf03221d24075832d03ee4d4c27b8c63124630320fbc32d151e2a640ca86c31252219c3fc93a914e9079e1a3819101d60cb40df81f70586079c54a42c38e920b0c05e935301be4fa427b877d18c6022460642c3951e2a6453a892901d2022443341f7868e06440df80eb042e0d8400481f7016a02f4061859b152a2a3c19f8601153e29d4b2e969915220f942ad41f7868e06440df80eb042e0d84196800903ee2a545478195067e2a7c53a80e92cbe022412787d110ce1e7c44787fb274e070423d8ea1272907de0df81910e9203ac10b81f710da4f0c3c193e9181107de0df96c30321079e63089231811064607581bf18222a7406e81b30b1e085c28193b9192e1df41a3808918cd03ae0c88a9d037e2e84bb88c97065a0d1463386bf0d4231f43a182c301d60d7c608834d191613d4a3692a70ffd009e99e8731034a4dac1fa939b08fe009a0c8c1e70322298cbb88aa08323079c0df8749058603ac1af832d00120644bb8834518d6305430180dd03ee4e342ab8c8d016a31fc0d283f5057f0d2c0ee419183220cb40f38ba5068e0baa0c8c1e7174a0d1c5c981bf0e920b0c0c882bf271a2dfa0c8c6c9068e03ac1b0835f037e00249b183f5088a221c10284e909162fbc05a9403289e115c0c88b951d622bfa0f3c2c301d60cb40df86d90bc63aa40f3935906622e741ab935d14d50cc60df832d03ce4d6427f82c30bc63aa4075835f0662050409c80b509ca301c60683f50e2a031c23f87b886630d140df832d03ce4d6427f82c30bc63aa4075835f066239bc6038c0d069b4cf41fa81a502d21cc4275847f27363b0c013c027091e1152198c74918be2ca460180dd228a115c62e41e794c60d140f342c3837e087454e8a6304ab5dc41a28aa103cf048c53a40eb865a06fc0758a9d152a298c3a486012ee20d145508a8f1b120d6435f8899111e07cc43787f90ce2567c0f3821b295e292412a827f260e19e454640eb85860cc4075433f8cba221a198d771068a0cc419f8c8518c239bc604433f86620cfc05a8463037e06941af800903ba0d2c1f28766869713ac2468438867f0cc41a29771037e08744a48c6b271a3052198c345037e319c64180df066202d49f4877d252a597c6084331865a06fcbb88c97068a319c35f821d26d231f40d2928128c61d0c1af800926c2077459b8db3228a01441c284c90d5e0ff401c845f2916263c8b842c3837e087419682c306625dc419c8c671906322c64b86bf0336037c3a194ab09ea3aa4433978d04ce519219cc1bf067232144048c808673180419f889906723624646433f91ea06fa19cc601037e1d243ff88991b125244635936f04ce0ac2198c1bf043a0b0c1968ba105d72e745c981f716fd0b0e1968345068e2e845ce8d8d1749095652484bd152d06fe6078255037e324c6478a9b0c0603744648e6f281e223c6328b9f252a35e40d192ad0e4e4fb2156c337295d095664781bf1926178c3a08a9b055a31941a28b9f04aa08549dd8c0e855b323c0df8c931cde303a0dfcc0f15365dc45cf821504aa323c9dc938d0efa31944ab817fa52a1b2c0bf41bb88ce063e00680dd0c06241c2628755153e1d1494493a5111e4a54a0e816b0f320afc95e8afe82d72ca44938c5c824739bc547410992f623ca083c4510c190126341932d135a399c156828a801b130c091800d00921c0c95940498a665dc40688461001a001c32e866b098e1d34959840919ce01b4024822b0a125b3c01c81070b1634746188cbd271a2b52083c2ff139231f46038927152501263a68ce708c214cc03684c7001a5dc43358495096e1244068865d117a041c011804902d6014450489c90bca0bfc0848fc282d70344359404981a22a7c2c5818f02c90036006870d06a2048c263800d2ee21d3444387050d8e1b1426284c3096e1b2c992816b01a2012445e85090072360438681bb2296015c200830b27ba4cb44e441bb801a048cbb880d1098e0cc481684dc8093004c249804882d703444b3840708da12640098049837e06ea006c76b001a131c091977101a200b402482eb096e131422d88fb0e9a260495986fb02d646ec1258339205a35cc2ac82bf153e272414f8f2b00721ac41618233076a1ed47d697b51fa10ce6125902d1ae60a7c337416b805a012417588fb01a2090c9b2833902d600e219cc0d1057e2c1c4e443318e9a1aa218fc66f05461714aa241a7834e0caa18ccbfb017a2bda177ca590e26297c27a8a5680f705c403d42b18562325a16ac5930f52039ca6a42b19542324cbb28c84810b5bdc40882b101090b4653785e314e50af6264827c856302f43c742999622178c586428394be178c52d427d867e06d212ac983153506d60da8b5504aa131c67d41b584aa33ec13e81b525660d0c14141b58532095467d92b3036a0d5a14cc27d04aa33ec3aa96c5050731dc17f84c51a0109f612a8cfb159a0144617827d19ea0a0c65d92b3065a07da141c27d19ea30bc0da8c7704aa33ec3aa8acd01ba0d7410c8799179204940cb84b707560554676427d836a31dc12a8cfb0eaa09f465d8799179204941a587e684fb30bc5668219159a01440b48039016a4e320dac25519f62b3402892b30686) (ReplayFast.packedGroup 6 0x294c14186012ed636240f481ed1126223c0f9884d0d72129423484ec8297297407580bf00c65dc452f864314b2296c35e84f5067a235209fc4b90247048cbb88a5e8247048c0758a4f14b202fc0318a5b112622b409f8a5d0c8616a48db87191ff904fe44c883910de04fc0f5822101d6293c52d8a590e920024af085270a1213d452b81a5097629549a18a53004e0fd406382be827f03ac52c927110da2254091ca5b0217232452340eb817e018c0068a5f098a297432180eb14b6130c52785a91ff903ae0068a5f0d7e2934072c345256502fe1a792b31c5a08840a5893f1426069417740798c06291a031c063098e01e459b80632566039403c80630432048c641845b00a201f42628a9f021631f4075873f001a0cb425b8c8702aa02fc5d08345120e319c06086bf01ee1e043bf8795109a22840be94a10de614f437740bf80f2018c085800d0bea31f407280eb0366141405f80d1120e407a091c10b00c610ec09f410b80f2018c072845908ba131c6418051166e12dc1438c8680f3018c261806300f212dc263845901d6131454f80e50bc6042c5958c0518de0864737894902d602d4745838c8217018c2628a9f02162cbcb548b308217018c2628a9f01ca249c03e8c09077a302a03cc0e500c6042c6038079031d042e07280790376042c0758063098a2a7c0728c050b5201f481a80c12ebd042e07281bb162503ae031800d192e131454f80e5098e130c59d81b5124e3052072c063098a03ac54f8063001a2a8454e810b152203940918a630a0a2a4c25b8459152e5aa454a412384aa2a72085c4c300c503ae54f80eb153a018c0068aa114ea180c03c81230fae362452486bd11262a6442684b72c222a5a075c32d01cb4acc0314079898e018a03ac27b04f2039411c406380c62a740df8c1102a62a7c03a823118f901d60df8063153a03ac03a8b370ede325c171837e80eb054c54f81bf0e8e018c54e8c1101ba08744da80eb001245149d3805110ce21b494a88330f06483c07c807900ea02dc22b8c83270a4f1c085826704c60bf48a0415380c62a740df80eb0e7a1d4c64b8d7906fd018e0f38a7501d6018c39e8a9f037e078c0f38a49274e21b444a886710664a5410d81df0bca2a4c1ae86032cb6087c54a9385278e4ccc074965f049a054c1708e4f151d079e0f181bf27aa2c4c0df93d503f6077c2f2807d180e079c10f8c0883cf03ac031873d153e06fc9ea81df0bca301cb61886d112a1e0c004876727d211ec1f280b50ab6079a10fc457087907ee10f80eb00c61cf454f81bf03c629249d38867252a21ac426874f0a52077c004826903f609941378a972b4e1c3432b93d10cce0e44003837d047e1c2a137ca7509363b92134c3e104863b9426a421f81d6018c39e8a9f03be06fc0048769016a09bc0fd83e10492079c23841e381d61dbc031c06303c606fa0efc1bf00c6077c0f1caa127aa30520efc0eb03be00249e88ecf037e078c3b78a75193229220f1d3d52ee23b445bf84f71819077e03181bf0e9203ac0f1821d264e4f0c0ef873d1829077e0ef81bf03c608743a4932727862a7c1b78c0483bf06fc0f19327043a1d249e181df180e06fc0f19327043a1d249e1978b0c02115c60441e3837e03ac0318aa10e7a2a7c1b78a9103be2a4c42d860108ae2a520efc1bf03c6038e3a493272f163b74060921510ce21a438d86010bfe17f4bc68855105e07c406c80db0062108421183bb0aca038c27183f3032220b2071c0e318260fca0c8c7bf2a19018e0df87490bc6064410f821d00c64c9c76e8869278620bc60380c102ce14d421140638db203ac5358063044206943d381df06ca011c393816f0c99087e0df8191152613fc2f181e390b6180c53a4191832206fc29d86d901d6078c5318a91043e2924134821f1492178cb2c85a9093d09a63028472843f178c10d871114e906462f181bf08ae064454a92110585064622b85e30db203ac0df821d032209a410f814103be068c0d28339066e5dac63042c3837e14ec36c80eb152a298c5248601043e05046c481df1122068c0d288a1151e11cc376426983c6064422b85e301d606fc161935905d609a475c8a9e84d309a40df42eb837e08740758b2f299e252405a87a68587178c0df821d01d63ae454f8269165e2c4c36e894884d31d2410e93a727864a1a0f3c1bf153e16a49ea8c0483c7079c2f18191037e1d2407582c303c604840a082eb066209a49ac4331837e0f4cb1842eb837e002480f96311d625332161c1e708ca10ec2f181bf0816002405a8fc90852139415884f518190ac62f18749043a2d8c76e91dd2f1a137c8da85fd01b20fbc10441e788ca0644075800907ea079c06381f78442009a0f3c1a50696078a0c8c1bf043a00240c88ba50bc6079c5cc894912a202d41f2855b08c9079e0c88ba503ce4d745c98e6f16fd079e0c88ba5037e1d2410e8b9d29564f0c5bf4191837e02f471f8191191a13dc6cd8c14832306440df8e3f07ea079c30d8c6a83cf06fc71f8923182906460df8e3f017a0ac2075c1bf065a03ac0d981910a76079c550835726a629ac27b8c8d26ba186c64283e50add079e0df819101d6085c1b0800903ce07dc16182eb15260fd419f88872b2a2a7c31f959f10d622b422b8a9111ba11dc54b42eb868e0b0c547819101d606cc0df92cf0ad1)) (q (ReplayFast.packedGroup 6 0x21642aa85450a9a0ee475c80d90442227c075864b05924b6c90b834881d72004071c09d0d820444071875306ca07f40ff846b01d658e4427823f024657b41cb8370824704449de85c681d72654071c111000e038c3938365044a048c075824b07c23cda075c11101c61c9c36a839706ca089412180ea82470444071872706ca08941cb86d5289e03ae06c92b301d504464f382d700c5043603c833b26a62ddc81d8b6a82032e445fc93d517f9038e95980e701b2001c383810110b2038c12595250e520db4193410181ce1c1c0688e7101b20ca40fe82050dce4554075c009002a5d5472589fd1cad038e073885904961534a92961304810366006800919cd021e03c800b01b202d4bb2808681b3008c284852300125dc4110800b00f23a2c0718b2701b2178c0d281dd06960f941fa89511639038e00593d500f1021e01185092ee201e4110800b016a031c2148433010e4f5459340878a4600240118509001601e42f182b109ca021c0138b1c81b301e410e8b17164e2c7c19b8d8c81330eec285408780f2139427a8b1e8017008c07180eb16da002c586807916e6087406c8b7b0e861af427a94ab10ce21a43fc88a1021a021c378863f1d722de404c810100c5021e5bd833d010e20fc031410d8d7a0cb41a2834f0de22d24031863f0c86066c156833316f209fc59f868105ca25ea06cc0e3004603ac5b6800b2ee22c32005cb73001201e405e819709ee002c5b080df28ba31540918b7a80172dcc004843b00f202f427b8197043a24c42818b7b0246339c6b78c5524ee4cc45a4879f01b2036c01887ff0d8649ec9b7885504ea544c271882d021a002a075c0230a1201e40718b73043a00240758111025e0e1422b855b07fa2d841f280df02662c3405e850301f22dec3be877f02ae048c67387f910661e840318b4904b2110c0ca80390e360c3415381c0826706947458941044224fc22f941f00c651044c791711b7504be0718b73004603ac0888b790e8e1424004807908ca529c9ae83f510ce2d2423f843907161d44591816901ba022401081f7161904462848b73001201e40978b7b0a062c340d2822103ba1324139834a81d7008c28480e316e6002403c80eb025e2dec2818b0d018e08842648027269d03ae05a807901c62dcc10e8b792b8e21b43c193b91645038e011850900f2038c22c84b716c22d9c06f84c509862de4028867528ee039405a80ea81cb116425b84c300a251dc5b384c516f219d403c8b6101be039458680bd01d74ac4be28b2281cb089c262800d034a0394a0f83c1127e4e6c2448063288206b42768d231b75038e0118509001a2dec2628b790e7e11740288b6d0d7a116425b8b6116ce51dc33a8b2306ba181c0fc93848047008c0888b7b01c62dcc075850109e62c344a08b6c81d7008c0888b7b2ee2008c0888b7b00f2038c00480c108162c3406881231fde008c03c811116f603041a38b49032a03ac62a412386760cd40318b490cd638ca088c0790046038c5b9821d018210bc075c0dd1645038e03c80230182102c00685f516f6179c07182371619038e01184c516f200345bd85e700f20304205811116da13e43aa800d0bea0da422d84b7203e014434b8723013a23b40f088011f4d008e0718023081603ac2028b7482171d0428283410b2e2264461935681d7008c2f2840b01d6034403c80c1001a13142fa9311203d008e2f2874500f203ac071802316165444590402380f203ac060840b01a200342fa84c3203e12dc9df85a92046004c1248fff117a3bd41db8023200d03ae07587450bca01e40858123001a04cc5a68b27027f531c3e7941c82670394091c10b01c65dc45bb410b81d6179403c80c101c6042c0888b2100f239bc4648b47111e4ed40cc411188161b642fa8221256603941a780630c8646fc2708111204e45d40998b39054e0c5a088c063092a027a085c10b08160da2085c0e302162dac3aa8b1f1cde1e645a2410b81d61d142f280790182038c27c86bd0216044449692ab1062230c46086030f0a225407b86150776116c58c4111865a4aca085c6bd0e8a1794590835d0c0639bc95583cd168e0cf433b80630eda2cf2075c0e301d6012e1a983450dd613145bb804b164103ae0718eb901d61b6437580e516e903ae5be800d16e9038e03c80c100f2179427280e301d65dc459340eb80f217942728915043a13fc8798b6302ce044421580630bfe17f42b196c703222c9432087b081c7179403c80c100f203ac28093530676038a075c07909ca2bf203cc0bf148a01e452b819714b6030c0048a590e9224a429d886714be1fe46738a4d0d860cd49d48a468187003452f828314b61d0405f8a45068201e452b84fd2886230444a810a80f3296c03c80c308b2294c2628a5d08ba293cb54823c818701e4006828314be02fc522850901a217d4061861e80f3296c52c8749017e2914667800901d6297c03c8a530a5e219c94a8ce7149a597c523407981d6297c0918009025e297405f8a45199e296452d8457149e01e4b2e412394b2002405f8a4514b6142406880c30bca140480f40eb817e291452c853b14b502fe05f87532ee2297c52d8a470f32104205fc0eb14b25dc452f81230a1213fc52d80bf00c6297432180790731048ebb88a5f01d6296452e812314b61d2409f8a550cea052c52b81a508ae) (q (ReplayFast.packedGroup 6 0xecc06a80cf12b23dac8dc8d1920e903561b990cd0a6a430a067c95904c2281c1ce86eb001502ae04e80671eea00bc39d8cad2f9e08fc174851d0ada527c2c0406785a619bc0314047808e109c023842900cd029e1a7801080cf019c2ec8047084a0a2c6ff81cd0379019e121806700c6011c21385d9085209146ff8425081610dc024c28b1cce1a8c10488110eea1a0c4d6804905fe5532033c047084e176421482451cce37fc6b1842505460b2c0e3869b0486399c14590cb0d061102029c09d1ac60d846ff806301c6044c185404786d2014c07582430bb2019c0688dff008e10ec04584471359022e00380eb04521a8c73385892b1220743ac877510fa262c0de8497059659ec34180630b5a0bfca944067811602ac033844b01dd022e02380cf1f0e23b41b0808b0e5e0bb44e5408b808e0d840538a291ee64a2c26b843b008e014cab1802f13460764075834f00c6027cbb881d7126a23b40d98243000e18fc2ec808b00223e0c599819d219a4d2451a9347048210641dd88b70046495c4b68807101a116c3ac8861134256242868bd90bc6342a067c24300a603ac2ec81390046125426e4047848603ac2ec8e571ac6392c05380cf01a2011c00a817905c6008a045c08b0cba001c07596ff2ac6034449a809d005e268cb6380630022027c0ce90cd146a0eec15e408b81d63fac6b14053811603ac2ec82451cce014c6ff81c71ac60d8412186a3021a018c18581130b8217bc2e8860d01aa10ec4d69589022b48842ea410d8bb2091412180eb038e37fc733869b0ace358c1518351021a0b644bd830316661fcc3dd83b0821b176407582a3048a090c3518229038e37fc733869b2a0e26b4084c5890251038e6ff8d6300c617041854053848a090c07585d91cce071c0de8dff057247d426e80e300a60722075c009001a17d2071d1f50bb2379c0e38229075a0a2a045c0a72ac6033ca0c84810116011c1b0834f00c61704337408b814e033c023811080570c8c232401f92b2453200cc75324da0422008c0d9000e18fc05281d1065a5dc41108697013a00bc243808b1346026ca7280110032502c08a801f098a1d4c35584cd0992213c28c87e505f225ac00d936b06e21ae48a3827d036a01443288645052d007e045822101b2029401789a31eea0274a058019003e115c8fd401f84420364052802f0116268c04e940b283e5dc47c18f7529ca18fc1968063016a1ea400f875508b225aa00fc0d70032007c0088f03005601cc3f2867101c603ac0868e87087e2bdc57d8a8915762bb427a8912821b33340868c4b1cde3552075c9a101d604342d4869d116622a43c287f901ee194a086cd4518922bc466586e128d903ae3b480eb15d62a1c55c8fd515f103ae2d491b7115622c4450889520121f4c54540e3836a0144328814314f639bc557408b81b2001c052977100c61a5c04e808b17963e0c04f80e3098e130c07587a9030a09f2071c063013a029406c808b1796027cbb88f83090e001c110810d07c2132c07180c916660bfc011c0230a11038e031809d01c65dc40b7920b0246031c599948d05fe24ba091c1d10442033c22b811f84961c844fd410d83a2119c23280c9018e047c10789fb0e2a0432045c487000e027426286ab099a132407584670192031c782842910ae047c00d808b08a9038e15a82a5209103660318697013a00bc947866e814b088404e802f00c6325437e407787c205ea017c0d9068a0d0c36080e32bea00bc3a9806301ce03ac03b820506360c4c1f189cb048e092a03bc0d906860d14360802f068e018c07195f5014a03ac091812f0b6e01da097c75312f627d493689af0655048e00380d90d2e0d141a186c101c657d401784c50012018c1a3830702460c5404f84c905f21b9413e412381b2001c1af8307068a0d1c1a18063005e1b0407195f5014a039c19583711d2a006c4b040a58fe20294059961b06e1038e266802f813a00bc06c834300c60d1407380d101c619bc18a831308ae24141af836113960b9c4b04101a0ea0ae48de40e3805e01de06c834300c619bc18a8345068e02cc34b801d0d820344214821109324b1c31d84830956079423284ad05ea08fc0c486a7048a1602017c0d9068a039c3608343005e0c4c31996390aee038c12582e705d20d7c03b896108a2083a071c0d9068a0d0c01780eb0d8258e411284cb02f65ab2017c0d906860d1c7c18345005e089426583d7099605ec9c9402f81b20d1c1a19525068a039c091925710b234a40998007025e092c0318bcb013e062c0038a350fce549442c802f0bc604d407183eb02020b42017c02f0c7e0344205800b07d60b445fe8bfb17ce01f439f8bd90d2e2764b34413381b20d1c1a1952510b234a492b80631796027c1a2832d016a04cc2f1800b05fe2fec57b8c4f1a963504109835d01ba13f40ae413381b20d1c1a1952510b2018c5e5809f068a039c0a58d2900c602d40998007025e04d4125414b80160bfc6ab4135800e018c26186971e7a1b940da413381c60bfc5c48bff026a314c6cd8afa81c7038c14c412f84860104178872f034d048e06c8343068e3e0c1a280e704820436003824b01d70f8429c40e39612043206cc0e303461e64393832910b21ca41dc8eb901b203ac052876d1bd60a54031952508ea316c18f40eb81c6068c3cc87270652) (ReplayFast.packedGroup 6 0x5ac42c6403d8986000201dc0010eaa089c959906d19d20c7401a834509a211b4179845b0419005e0008017003600ec01e800f88ba000400a824309a2003a01ec19f007700f400b801b0076020a00dc00100364aca041c6310002003426284b7098e090c041857b2d3a14c4af98d5b14021a32041c015008e10e4007403d802e00ec000800d002a044400d81c7015e17d489b801d0ae6102c14982a30cc620443df8e1e8077000400680150922044432781c700370c4483640178002003400b82a3024e02e400bc0cf00c600d400b80670486001c000800d002a006c2fa87df0af65a74298819f1ab6199425b845926121a3413b876d2d8a01440da80591cde163200dc015008e22f400d4035868641b200dd67b002a06f486586a309ba021414540178922019a007c4dd004500061228001002e002400a8dff1cce1a6c01e81c68003090c01a8015002e002400d81bd1bfe003c15186a309ba47d418287f5257e1dcc00082450766005c00480150a9232aa01ac015002e002400d81bd1bfe003c1518035060a1fd43f992bf0f7600ec09681052cde440c12f9018806b006c00b8009002a090c26e400f80c6006c00b800f001200540238dff037a0ae401a81c680d7021c5ba4017802e006c088803d801200540078047006b124421c401b802a002400780472241005e0078015008e005c0049120802f0d7c1b08ce90b860c7444f8245002e222c00d9478802f41b4188834304860d7c1b08ce90b860c7444f967700ce003c92b83472a4a3064176924108ae1352007c00f0792119a007c009002a011c231843b048a090c041803d00d6003c1b08ce9063a0d0c1a383110b86018c00b80b3011611b412b85450cb6094401a408b8996119a00bc0150012118c21d8047048a090c041803d08ce003c188835f06c20c746748bf30686018c1a3806b002e1cd4b0d9307004611b404f84c900c6002400a8047166613bc17f82510355005e22a888b2a4a4c3a007c047001e005c22a878b040e0804105930f17ca5cd497083650a8a0a343a987e2802f011c01e800f0aa60054713824300d6045c395961b09460d9400b857f044a585c011876d02f2018c24a8a330cd208aa007c015008e389c035803d02223ca404584550e561cc42e9961b06ca3af40078017044a0e54bb096168117081c100820b17ca0a3415b806280d700f400a822103b60ee43cc806b0e561e2c0a440838d4626b401c8e671ac6022cac48115038d00f602396070d22115200ac047016a02840038697002a0274017906d1e2e02acab180d113465dc41a780a700c61f9c86190cd269224cc04f803d0706201c24387592416038ca46893b1a22050c04c94510bc6037c26584c90972020c69040e381a25dc404e802f2ac6268c78b834f00c6027c0e88007098a130c3248f830f52451c4b640ab814200541b08f17005e41b404e832d0d2e001c31f8047048602ac071854d0a9e16642ce859f047e170c0a791470d721b5c243802f016a13ac07e8193040e4bb43bd80eb08ba03bc08683d90232313461d97651515046608c8079280e2d3208cc119023e2bd456f8aad15ce1d240748bce823f10349ea8ca2821b002c3b08f7f18a2046420640ef81de002c3b08f7f023210345c688c5189103be2f187410f2e230c460886f112a1a1446489690c2d03ae02881b5184a0fc46c440e3802a028401780ab0d82268c0738697013a090c205835f1e2e41b419680070c7e09049a382d924ae20148a380ef021a215c071800d08ba18b41ab805116a206d413e8165054630946c48893111e2244426929511421f1437794a12a8e1af43f0912681c702ac36080a101ce0904243804701c611bc07585f281c700541af8243013a4d1c02380a10d2e00bc8368f17081602ac36089a301ce090492b8487100a001c8a380e305460d4401f967b2a8e08cc86693fb0b7e1ed45848813140e53cc13084d92361038e031809f04c2038c518410d88ae1dec22c86090b8e1352077d25704161c841f18fbc8157090c20580a1002a0d7c78b802f20da1a5c00381d1018e029c06483732186433410488070eb202ac08f89fb0876113cac49156815700541a7977101423c5c017906d047e3e0c26480aa81d719b405040e384c20a9415a902e815700541b0802f013a018c12186970142001ca729507013e451c13e97710df2039c4e54015805e538c050809d019e18c412180070d2e4acc004967b005e3bdc72580150156102c72b804f02f222bc40887f701c60a8c3c781b30d8250fc15040e3805e570405286c0819f0b3415d80628157090c06892b30012027400a8e4b1cae05e40a68022809f395c77b83bb1cf60c2402740a18142027408840a38192031c78e40a181461c8422880a1069e0362050c09d00ce0d841af80a3040e02ac174851d0e7608fc39082450142090c01794e301a21b04b0f85c12f9e0a8c22c80090b0215b406740d584c2281a067c009081627cc227914704fa070c0ba40ab805e546c39c834f0d8223ca051c09d00ce0d7c1b0802f0146083c17387391959028e0e880d1013a019c1af8f75005e028c0d8824506c208140a88d592c3e090c97694e3008e02ac39884e9241218ec1518351086a160425180cf08ba04ec8a3816516a209f438e80d4819f034421a809d00ce00bc90482a30816538c121824508ca)))) (q (q (ReplayFast.packedGroup 6 0x3ae4110977104fa005400084cd00560c1c01981d9007600d4b038e4904a60f0c47f403b9d720054b6380632ee209f400087530f321334015830700660764110943102261a64904922712d60b6477286811bd610b47d3843b03a500ae03184012aa600ccae0809e802f008401d865d0c7e00ac0398051009211e42338465036a014400b88c914da0bea024c1b500a20d044ee8bc317060874a1c403b80560084124926d002a25ec3a986b70cf600ec02496fb0926017c2c0822308c9012600a827d007a4dec023c4cd2aa500f603185ab006500ee00a83dc806b0c2c6ff40338a6e06848ba402b8042000412580150b46001c0988025036a014419684790c0600cc0158016806706d413e805103860c946778bc11c7e2b12015c02b0c3500860109771004200546738164804301445658cf9043a06d413e841f0042006c03994391859008656580510b463b7427a8cf3185a05a473781991971006e000824a802f01447378cb50a762eba00ac009001a17d422c8009001a067c00e87552d8a4acc1a18021036a00545338ac114f605b45574015802e067c0108c25002a1d142ee8617033e006c004800d2d3a00543479559000200ca010c01b002e00240cf800d2d3a005434795590bba00042d480210c2a00ce44c87850e1e03da010c033004229fa019c017002a16a43a28009001a067c00e969d0d1e556415185f50816177400086030c26224c410824b00e625641df401b802a005c3a28009256600340cf801d0686177400d80bd0066180c01a803b0b52184c4479295007a2af4b2f8ade807b005400b87450066180c2ee801b006a00ec2d48613111e1fe405e8009256600340cf801d0686529455896a9096e2aca01dc0bd001200340cf801d0eaa5b149598343036a01640b68ac0806b002400684590be900ce00d80bd001200340cf801d0eaa5b142fa858d0042116453f402180124acc006819f003a0d0c53c835915161afc00b80150b521d1400086012d520e8454086771dca29da00dc0b5002a005c3a28009256600340cf801d06864eb419687552d8a17d42ee801b17222e042c686bf06b216a481a889108b200e44508fa9065e1bba00dc009001a17d422c8017001200340cf801d0eaa5b149598343002a006c5d78a651766249cb548b0109822ed200dc015002e1d14004800d033e00743aa96c50bba006c09f8a72803739bc00bc009256600340cf801d06864eb419687552d8a00542fa85dd002e02d4117835900362e345fe873f0d7e11645ef965f0c0e1f443ea803911420abc34986ee80370024006819f003a1d54b6292b30686005c2fa80bd0041005e00492b3001a067c00e87552d8a0d0c2fa801b002e008622c876080370024959832d001a067c00e87552d8a0d0c2fa85dd171a2ee412787cd08b22f7a00bc009001a17d400b80dd01be116461b4017842a067c02880092566003400e8343002a17d400b8c1f08b232fc30380f90f021df442688330fda12dc6624017833e014400492b3065a003400e87552d8a00542fa85dd002e314439f8953188a116461b9057098e12dc07280f5187d005e1278016802b0024006819f003a177400a84c50eaa4acc1a18af7189e5b141968cd1049e037418c8bfb002f09c404487ca802b0024006819f003a17d42ee84c525660d3c1a184591f9a003c3a08d89111e4a5400a8add1512597c55d40159f9a50a49d28bbb027e2e3a007cc5317fe334c4918afa8003000400680170bea003c22e801c801f003c31f803500ce0914000800d002e5a7412192b3044e1d54262801b0fbe17d42ee8015046a0a8c1a1834f00760ba41478d5b098612dc2be9365007201349618277045a0084028862d02ca035c041803280773c2444f403580024acc00b802d058a0d3c0008017005a000495983430546091400680170486131400d85f50bba003c31f8015007203b421884591e7a09dc02881b50c5a05946128693251200cc447839b00b100b60068126803700b400bc00f0c7e000400a80470486005c00d808500ce4acc8368245007600d41a28f3d00c6124c890931f1411005e01e800f002a37fc1228e670d36090c3518d63002e012403182c51e7a26b465581088093005c12280151bfe090c007863f008e0a8c02984930aa2113445e8048802f003c00a8dff048a399c34d8567048613740de91f505721272007c017010a00040068015048a090c00785f50862102c04382931e0202bc1dd9547054600f400e4087801e0004006969d002e17d421885dd25660cb41218245098a011c11a809b1796067c2bd83431e7a116424385b50be603ac02881b50c5a1af435f8619116a3072007c24300024acc00b8085002a071c24a84dd010e0a8c163800f010a005412186a3048a399c79e84b11359021e00a8017010a071c24a863d00c50216000800d002a006c2628755044e4acc122824319d20c7401a85c317e6018c2698673092a54949a3809f18320bb4920845900462ccc17f84c309224ff4b4b827c802f005400b8085010e12540e34087802e125400092b3006a018c00d808504da0c2c8ba4085807a0004006801d010a00d49594085802e00f4000800d003a021416592b2810b02142628000810b00f4000800d048617d404284590eb9021600a8001001a00f432780af048a090c00e82a30bea102c13b95468107) (q (ReplayFast.packedGroup 6 0x5401d80a50022036429c90cd21863e0c0c383b5000a455a021c043000200ec4828380808700bca718697002a010c77b80a72199010e064803d013a06cc00a80010076029400889050492014c29c87e720e201ea01ec001069e35e4959803b0e56361448282e3011d00ee04e8001060e4f7c06c403787c20f7c00d4017802a1542005c043006e00f401d809d0016131400b801504924cb4232838708cd010e00b803b013a00f401b8043002a0a2c00587530d6e432c733973d0f21010e00a80072196019435940378076125400584c5006e1d4c00a86b70cf619f401e858125e200ec04e912108cd00de01e803b013a00dc0058753098a005435682f301621aea01ec493007700ec01b835f00161d4c021803d00ce1a64188881b0d2201fc864403d807a00e2021c03d007600041838697002a37fc26e81bd038e0ae418287f3036d00f601b835f001600ec2668753002e00540008249008a056ca3883c70a723cdc04b867b00c2017c3128a1710761acc033403b808600f401d803700161d4c355804b05e5010e021803d001600ec02380370016131400a804d0042014e29c80910fd10136005865d000e131401b8017002a1acc2338093005e028c1ab40438016199401d403d807200ee005803d2d8e00dc1a1835f0076005c00a800100ce010c0268ee5109e1a0414882492146082c0298ecb2659014e00584c501a211943bd8609099d0136021803700ce002c01e834300760d7c3a98017002a058c026820b039e410465686392c0e09249968e1309e20fa2026c03700ce002c01d803d0d5a1d4c1af80cd0086083cb638017002a0924026937b05ee1b04227932c809b00ec01b835f001616c4021820f00ce1d4c2aa81070e75010e005803d000208144278163093100f601b800b0002018c337803d040a213cb0e403d80c619bc01e863b093100f601b835f00161d4c01d80630cde1a6400b8015000209242d8803d1fe6083c01793fd265900f6267820b109e0a7414d82f70c121b3a01dc03700161d4c262801524da27d44bd858100ce17e4232846707ee176c0e58698806f002c00a803b007a358c025961b009a010c01b8724809b033c088825b06e100de01d8015007a358c0258001001600dc04b804d004e1254067404d802a358cb0d82490002016c16e837102221604032818108721d4c314404b815202b201bc491006d00f601d800b1d7201da01dc00b004a006a01cc001060d00de2498110804f0b3c8fc806280430974232400f812a00547f4826d2301002e00b8001001e002c010802715e62a244848a710a762bec01b80d703e203a456e803925c20cb41a8834700c62aec127803b00f218d455582812c0100ee12782170c061d249c88ed510ce1c448d096010b4a169c94a85df00ea0a14ac140398c0624ac56a853b15f6085c3a4801503fa08949b1807915da4e4427b88690e221e8497f81250fde018a01bc53b15f6180c3a4803703fa08941af80792722219c94a808904f64fbc55d40378a762bec10b92e1068e2aec04488672b3d009e0108017001e002c013860301ba00dc9ea8ee0806f005c0078021004e002c01b92cb17ee085449193b9199a1df41a3817e806f005c0078021004e4f540054027801600546258b8f0e9214ec05e8eb118a62c943a7876f065a4d4c28084f71862311c3648887090e10fc27483f52851008600b800f00165dc401b8021004e00ec6298c4b164a1d04758402780165dc401082210282200401c8c2118a6312c19b86bf0bc608749f285411d5230e46188c470272031c013403981ba050c6aa8e6f199900865448afb004239bc0a08801157500de05a97710366005c007800b0072008405d80b70076314c6258997164a1d042f1821d0a4a07d401b914510ce21c409081f101b61fe438d81db18420cdc1868103054e486a01dc01700420374035807d043250e46aa8749228900865798a8915f602fc2f18c988017354457b8c4f01ba0084bb88e87228a002c21f8039816a04e2010caf701ba005418c8bfb2f1e140c3be8d570112339c668400f802e00840078c4f06322fec57b821501ba4acc19693b90efa0224668899300c600f4263800a801f005c010800f0bc6131c01c803b164a2e3c109810b017a30c44a48459187100f605e807d024a4cbc0f8804a8077180c46480dd1132503c3c28583161d00e626380170042003c2f182270eaa005454480c314e200ec4648993005e226403187a5024a0c3c57686d5035e12dc27684b302d2121c2448485007200f43698100801f00345ff8d5702e6003c0068c5315f603744c9806325660cb402584c716f9012e10a80f90efe1e8409281c103de032a010c755001a005c26387990042012c5be8c5315f6334c127807d0432105a010c7550f32131c57b800b189e06e46688219049e00844e08d3280431d543cc8cd1189e093c26381b9044e003400a845900da2ccc0108f2c80974acc1a780630eaa1e642638523002e005400085e30042012c01d8a89184201f435f819d01c2270c0608ee51862310422c8287187100ee7378abb00fa0864a1c401780a2005c00681b5098a1d5401d8799197239bc616403b802e1314565800d036a09f40288bc72792042c10a89490c56336a010d2b30eaa131c1a787990055005e010803b002d012615a805c80771d4c3cc96c700c6) (ReplayFast.packedGroup 6 0x868a69127234a25dc85a401d80620004151929f04661ef440787b50f820014006800f1b8a35dc01490b705b6593428f91a48033409c7d78fff1fa6371c7f28081200d000e006803100020a8c007967b141a08ccaa387b50f7a1edc8a68e911ffe46948dc87590ee6486402a8453055654a4ac4957729be03cc078858702ee18040019288802301b49928465098a1442006c011003200140118007004e09140008351120a0032008c0190016008c04e80090022006e20590fd1f9d00461d9800b000a008c0038027013a0024000800f06c20d0c008932c8033002c0118009003200041519547000a001c013809d048a00c4b3787b50f820d7c1a1826d1f72006c1e7815880373eac7fb8fd912ee3f2a00cc3b3001600140118007004e0274004800105460d841a18021002333a4b0393250a8a04aa006c01d00a1002e00780050072019a000c063001a0004005400d801e168c00d400b800a19bc0038018800b0014004c0130045001601182450016001404e92b3120a00246b184670bb24482005c00500160442002c005058a0002002c0050017001c0114005801a0314006802b0022008c01780370016001434780d10d82578c2058e53053d0046006802b253e003c01f801100c608cc3da87c11026008c12283df06be0d84017834f06a2538c06880e70d8250640da840b004a1b7c24c8dd505b20a4477284832c9a135c85294f3216100ae015800d01b20a8c1a7955d12b100ae0118245001a008c008806307664a7c007803f04661ed43dd800b000a1f043f983430d1e039c36094e32bc64dec86693f905b23b94b26830127ba03548d2402585aa164c4028dfd25f212bc0348cac802314dc0d0914e801b00dc00682a30a6e004401640178da22562006c023001a005ca908023001a002c015828a801b00240069136802f005c0128063001e0d0c1af836108c201b44ac90fd2659005e031828b06860d7c1b085d900da005a012c00f007e4a7c11987bd101e102c21c959d00a5008e00d800f87c2003c0028076801f003c000800f0022018c01280231c4d00960198025001e0044031863d00960d8434c825704a60c7497195248067003c00880630a6e00b601987e7058209b47f340238566012200cc4a11469003e007814707c2008c00680190492003c09e8f370bea264c95982530596011a011c3e108ce00661f08015001e124c00780190a66071407d840b054625644c988ff0515006600781c50012006421291208033003c23280092876071407d824908720fdc0049555092a1eb43179260801f0f84124800f0032008c3c480451c3601cc0d4808d1326364401a4023801e006426395531e6e51c40118459084a089c95987550c4a12443078f092bfe1572011d4711e6e554c6f5872f084a089c9598625090a13a43074019801e131c01680231e6e0924007800d0bea59ec15187891e5608cc3da87c10486264c1298019001637fc21688bd05fa593478889ac80331e2400685f500320a2c4ba81bc805b003c263800f25660a8c007840b0a723cdc4c98253002a00864ac828a803301cc01d400f88ce003c219800f092209240078019099a01cc0d4800905ae0d0c0b0803480331244a388f372aa60b5c033835f00321894026860e801f003c010802d05c601da016c34f00ed003e010840b00120a8c0208959051609ac016800e80830924004967b05463cac11987bb0fe600840b8840b00e61a3c182803b92b2034a010d5531e6e0084020944f0a7200bcb6281830075008602b804f0486092401040579e6e0b5c29c834304a6002412482a31e5628743de880f0816014e4c8828a809f1994124955305ae019c00cc3430031008623280091aca1a1c01084392aca196422585a0809b51c403080ff09aa0e241fd87ac808f37fc01ac1c71cce1a6c005401387aa004a016c34302c100ae34785112b9d00762f081b48027004c00e8511078a124c2bc824903aa1194654848505bd004e00384930222007403380132bc64f8c0068697092615e429883e70ebe23a2009c00d003a0d542c88007092604446cb85792bd21444af180670d2e09140ea80130a6223a418a86d7214e00ac1c587a28057019c190816309d500760038203026201fa008c009001a0072000c02d0056004408e818d0926131c0a2803d0012448423283f908960004023402d8056288c008402b8996004601b8010804b1a3c0054011802200140af801a8023018c1248493000e0094006809d098a089c3aa8365005a0f7c288800b002211b402b84b704ae4f740e3932d005500960318035004a01341ef95e2809b009400385d725f2257201ac00700c60f7c00580110d1e11b428895e309aa095c97c92db0069011e09b807080430f24010404386ce10dc45e403b8076044201ec009004100eeb5080ce806b0054033809d006900160028011002a358c1109204802300041a28011006e002c347932504a605842888512802300441a78063068a0d840028221002a00046ff842d006a071c4b582b9087606f40a0914b286236cc16c854700760ecc1f0823b04960f3c4d6403b8002002c200868f2bd2092a015c643036900460038345069e001400a800104960f840878139005500160178697002a538c0218011000a0d3c01e8041009d0046124803a800b010c1d9800b0d1e00bca7186972ee2))) (q (ReplayFast.packedGroup 3 0x64004800d00620004151800500460914003929f04661ed43e080210236000200cc00b0012000c00e809d003600c400082a30012002c0068003003a001c94f82330f6a1f040078005013a091401080190836078200ec00f049602740214003801602740048003048a00c400082a3000e4a7c11987b50fb600340058005091200744ac9127237a42d415491b0803b0004151801e8007000c004800d001600c400082a3000a003c125967b00de167c11987b50fb6122400e9547224e46c4bdc8288803b0014007824b07663cf2001c009001a00c400082a3000a000c0038245253e08cc3da87bd0f82203c010801d1c6d) (q (ReplayFast.packedGroup 2 0x3c0018001000e119c4c98755044e004435140078046001c2c9800908b24eba004c0070046004c01e40078046001c0098245001e1a0c00082a3253e08cc3da87c10012000c00b4009801e000c0ce80051e323ccc4bb8f608007005400480030016003400c809d00350066007824b001a0f240028f3c801b) (ReplayFast.packedGroup 0 0xf00720004002809d00cd000600a80370046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37976 : (runProg 6 (evenMask 217) (s37976,get4 s37976 0) p37976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h82 h84 h86 h88 h92 h96 h104 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7000,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z4610 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1918,(R Z5418 u87 87),Z1918,Z1918⟩,⟨(R u63 Z2814 63),Z6236,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z164 u20 20),Z3797,Z7144,(R Z164 u20 20)⟩,⟨Z1236,(R (R Z4807 u72 72) u87 87),Z1236,Z1236⟩,⟨Z2125,Z5561,Z2125,Z2125⟩,⟨(R u127 Z3051 127),Z6539,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4036 u72 72),(R Z7475 u110 110),(R u1 Z411 1)⟩,⟨(R (R Z1415 u20 20) u32 32),Z4909,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2363,Z5788,Z2363,Z2363⟩,⟨Z3218,Z6730,Z3218,Z3218⟩⟩,⟨⟨(R Z590 u44 44),(R Z4338 u87 87),Z7695,(R Z590 u44 44)⟩,⟨(R Z1736 u42 42),(R Z5090 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2593 u82 82),Z5996,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3394,(R Z6870 u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3654,(R Z7033 u110 110),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4696,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1948 u40 40),(R Z5452 u87 87),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2921 49),Z6292,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R Z7295 u92 92),(R u65 Z221 65)⟩,⟨Z1287,(R Z4825 u72 72),Z1287,Z1287⟩,⟨(R Z2210 u44 44),Z5627,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3094 u44 44),Z6580,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,Z4086,Z7589,Z459⟩,⟨Z1492,(R Z4962 u87 87),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5816,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6781 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4372,Z7733,(R u79 Z646 79)⟩,⟨Z1791,(R Z5112 u120 120),Z1791,Z1791⟩,⟨Z2645,Z6051,Z2645,Z2645⟩,⟨Z3452,Z6898,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R Z7095 u92 92),(R u65 Z62 65)⟩,⟨(R Z969 u87 87),Z4730,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1996,(R Z5497 u87 87),Z1996,Z1996⟩,⟨Z2966,Z6428,Z2966,Z2966⟩⟩,⟨⟨(R u22 Z263 22),Z3877,Z7413,(R u22 Z263 22)⟩,⟨(R u18 Z1308 18),(R Z4860 u72 72),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u108 Z2275 108),Z5685,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3138 63),Z6627,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4136,(R Z7641 u92 92),(R u106 Z498 106)⟩,⟨(R u22 Z1520 22),Z4992,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5860 u120 120),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3266 63),(R Z6819 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z692,Z4448,(R Z7783 u110 110),Z692⟩,⟨(R u104 Z1845 104),Z5152,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2712 49),(R Z6088 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3498,Z6943,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,Z7120,(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z4753 u72 72) u87 87),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),Z5524,(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u106 Z3005 106),(R Z6483 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3994 u72 72),(R Z7440 u110 110),(R u15 Z314 15)⟩,⟨Z1355,(R Z4889 u72 72),Z1355,Z1355⟩,⟨Z2313,Z5763,Z2313,Z2313⟩,⟨Z3189,Z6704,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z544 79),(R Z4178 u120 120),(R Z7665 u92 92),(R u79 Z544 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5033 u120 120),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2541,Z5930,Z2541,Z2541⟩,⟨Z3323,Z6839,Z3323,Z3323⟩⟩,⟨⟨(R Z721 u110 110),(R Z4502 u120 120),Z7817,(R Z721 u110 110)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5170,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2767,Z6131,Z2767,Z2767⟩,⟨Z3560,(R (R Z6978 u92 92) u110 110),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z7008,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4620,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R Z5423 u87 87),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6255,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3810,Z7150,(R u84 Z177 84)⟩,⟨(R Z1259 u17 17),(R (R Z4811 u72 72) u87 87),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5577,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6555 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4043 u72 72),(R Z7485 u110 110),(R u1 Z423 1)⟩,⟨Z1465,Z4916,Z1465,Z1465⟩,⟨(R Z2370 u42 42),Z5803,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3226 u110 110),Z6738,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z602,(R Z4350 u87 87),(R Z7708 u110 110),Z602⟩,⟨(R u106 Z1755 106),(R Z5097 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2597 49),Z6008,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z6879 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z7057,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4706,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1954 104),(R Z5469 u87 87),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2932 49),Z6311,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R Z7303 u110 110),(R u65 Z232 65)⟩,⟨Z1292,(R Z4834 u72 72),Z1292,Z1292⟩,⟨(R u108 Z2217 108),Z5646,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,Z6592,Z3099,Z3099⟩⟩,⟨⟨(R Z481 u42 42),Z4100,Z7596,(R Z481 u42 42)⟩,⟨(R Z1497 u95 95),Z4967,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5830,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R Z6789 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4388,(R Z7744 u110 110),(R u79 Z657 79)⟩,⟨Z1812,Z5123,Z1812,Z1812⟩,⟨Z2664,Z6059,Z2664,Z2664⟩,⟨Z3460,Z6921,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z7103 u110 110),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4737 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2006 104),(R (R Z5503 u87 87) u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2988 u42 42),Z6448,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z291,Z3881,Z7422,Z291⟩,⟨Z1324,(R (R Z4865 u72 72) u120 120),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5699 u120 120),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3153 127),Z6663,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4150,(R (R Z7648 u92 92) u110 110),(R u106 Z503 106)⟩,⟨Z1532,(R Z4999 u120 120),Z1532,Z1532⟩,⟨(R u113 Z2528 113),Z5865,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z6825 u92 92) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z696,(R Z4460 u120 120),(R Z7791 u110 110),Z696⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5156,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2727 113),Z6095,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,Z6960,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7126,(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4759 u72 72),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2083,Z5530,Z2083,Z2083⟩,⟨Z3009,(R Z6491 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z320 15),(R Z4002 u72 72),Z7444,(R u15 Z320 15)⟩,⟨Z1382,(R Z4894 u72 72),Z1382,Z1382⟩,⟨(R Z2342 u110 110),Z5775,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3196,Z6713,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4186,(R Z7677 u92 92),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5046,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z5956,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z6845,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),Z4512,Z7840,(R u15 Z727 15)⟩,⟨Z1885,Z5181,Z1885,Z1885⟩,⟨Z2774,Z6139,Z2774,Z2774⟩,⟨Z3575,Z6982,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7014,(R u65 Z21 65)⟩,⟨Z758,(R Z4640 u120 120),Z758,Z758⟩,⟨Z1931,(R (R Z5428 u87 87) u120 120),Z1931,Z1931⟩,⟨(R Z2880 u40 40),Z6271,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z194,Z3827,Z7162,Z194⟩,⟨Z1265,(R Z4816 u72 72),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5582,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3073,Z6561,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),Z4052,(R Z7567 u92 92),(R u65 Z437 65)⟩,⟨Z1478,Z4920,Z1478,Z1478⟩,⟨Z2401,(R Z5808 u120 120),Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z6745,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4358 u87 87) u120 120),Z7721,(R Z612 u92 92)⟩,⟨Z1765,(R Z5101 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z6020,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,Z6883,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3675,(R Z7070 u92 92),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u22 (R u18 Z882 18) 22),Z4714,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨(R u104 Z1962 104),(R Z5479 u87 87),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2947 113),Z6339,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,Z7354,(R u65 Z239 65)⟩,⟨Z1298,(R Z4841 u72 72),Z1298,Z1298⟩,⟨(R u108 Z2224 108),Z5666,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3109 108),Z6600,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4111 u120 120),Z7611,(R Z485 u42 42)⟩,⟨Z1506,Z4973,Z1506,Z1506⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5834,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3254 127),(R Z6806 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4408,Z7757,Z669⟩,⟨Z1817,Z5129,Z1817,Z1817⟩,⟨(R u84 Z2682 84),Z6067,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3465,Z6931,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R Z7107 u92 92),(R u1 Z89 1)⟩,⟨(R u22 Z1026 22),(R Z4742 u72 72),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 Z2013 104),(R (R Z5507 u87 87) u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2992,(R Z6459 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3885,(R Z7426 u92 92),(R (R Z297 u72 72) u86 86)⟩,⟨(R Z1337 u92 92),(R Z4872 u72 72),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2286 108),(R Z5705 u120 120),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4158,(R Z7654 u92 92),Z512⟩,⟨(R u96 Z1539 96),Z5013,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2532 113),(R Z5869 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z6829,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z705,Z4476,Z7795,Z705⟩,⟨(R u108 Z1853 108),Z5161,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2738 113),Z6108,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3538,Z6968,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R Z7133 u110 110),Z139⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4766 u72 72),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2105 u42 42),Z5546,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨Z354,(R Z4014 u72 72),Z7450,Z354⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z4898 u72 72) u120 120),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2347,(R Z5780 u120 120),Z2347,Z2347⟩,⟨Z3200,(R Z6719 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z565,(R Z4318 u87 87),(R Z7685 u92 92),Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5972,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3355,Z6850,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z732 15),Z4576,(R Z7851 u110 110),(R u15 Z732 15)⟩,⟨Z1896,Z5185,Z1896,Z1896⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6155 u110 110),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3582,Z6989,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z7025,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z4682 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,(R Z5441 u87 87),Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),Z6283,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,Z7170,(R u1 Z206 1)⟩,⟨Z1282,(R Z4821 u72 72),Z1282,Z1282⟩,⟨(R (R u106 Z2187 106) u110 110),Z5586,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3084,Z6568,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z449 65),Z4068,(R Z7577 u92 92),(R u65 Z449 65)⟩,⟨Z1482,(R Z4956 u87 87),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5812,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6769,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4364 u87 87),(R Z7729 u110 110),(R u15 Z630 15)⟩,⟨Z1786,Z5107,Z1786,Z1786⟩,⟨(R u113 Z2633 113),Z6031,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,Z6891,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,Z7074,(R u1 Z42 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4722 u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z1975 u110 110),(R Z5486 u87 87),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2956 113),Z6347,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z256,Z3873,Z7386,Z256⟩,⟨Z1304,(R (R Z4846 u72 72) u120 120),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5670,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3124,(R Z6616 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z492 106),Z4120,Z7632,(R u106 Z492 106)⟩,⟨Z1510,Z4977,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z5853,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z6815,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z4418,Z7766,Z688⟩,⟨Z1828,(R Z5135 u120 120),Z1828,Z1828⟩,⟨(R Z2694 u120 120),Z6079,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3491,Z6936,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R Z7116 u92 92),(R u1 Z101 1)⟩,⟨(R Z1074 u86 86),(R Z4747 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2058 104),Z5517,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u106 Z3001 106),(R Z6471 u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3978 u72 72),(R Z7432 u92 92),(R u15 Z302 15)⟩,⟨Z1341,(R Z4879 u72 72),Z1341,Z1341⟩,⟨Z2300,(R Z5758 u120 120),Z2300,Z2300⟩,⟨Z3177,(R Z6696 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),Z4170,(R Z7659 u92 92),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5025,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z5874,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z6835 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z714,Z4490,Z7807,Z714⟩,⟨(R u108 Z1858 108),Z5166,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2745 113),(R Z6123 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z6972 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z152,Z3773,Z7139,Z152⟩,⟨(R Z1151 u24 24),(R (R Z4801 u72 72) u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2112 106),Z5554,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),Z6524,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4028 u72 72),(R Z7457 u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨Z1397,(R (R Z4902 u72 72) u120 120),Z1397,Z1397⟩,⟨Z2356,Z5784,Z2356,Z2356⟩,⟨Z3210,Z6725,Z3210,Z3210⟩⟩,⟨⟨Z579,(R Z4330 u87 87),Z7689,Z579⟩,⟨Z1712,(R Z5054 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z5988,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z6857,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z739 15),Z4588,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1901,Z5189,Z1901,Z1901⟩,⟨(R (R Z2805 u86 86) u120 120),Z6161,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3589,Z6993,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7003,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4612 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1919,(R Z5419 u87 87),Z1919,Z1919⟩,⟨(R u63 Z2815 63),Z6244,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z165 u20 20),Z3799,Z7146,(R Z165 u20 20)⟩,⟨Z1239,(R (R Z4808 u72 72) u87 87),Z1239,Z1239⟩,⟨Z2135,(R Z5563 u120 120),Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z6540,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4038 u72 72) u120 120),Z7477,(R u1 Z414 1)⟩,⟨(R (R Z1416 u20 20) u32 32),Z4911,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2364,Z5791,Z2364,Z2364⟩,⟨Z3221,Z6733,Z3221,Z3221⟩⟩,⟨⟨Z593,(R Z4340 u87 87),Z7696,Z593⟩,⟨(R Z1737 u42 42),(R Z5092 u87 87),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2594,Z5999,Z2594,Z2594⟩,⟨Z3395,Z6871,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3658,Z7034,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R Z4698 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1950 u40 40),(R Z5464 u87 87),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2926 49),(R Z6301 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,Z7296,(R u65 Z225 65)⟩,⟨Z1288,(R Z4828 u72 72),Z1288,Z1288⟩,⟨(R Z2211 u44 44),Z5639,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6587 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z460,Z4088,(R Z7593 u110 110),Z460⟩,⟨(R Z1494 u95 95),(R (R Z4963 u87 87) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2454,Z5824,Z2454,Z2454⟩,⟨(R u63 Z3244 63),Z6782,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4374,(R Z7737 u110 110),(R u79 Z647 79)⟩,⟨Z1799,Z5113,Z1799,Z1799⟩,⟨Z2647,Z6052,Z2647,Z2647⟩,⟨Z3455,Z6899,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,Z7096,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4732,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5499 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2978,(R Z6436 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u22 Z267 22),Z3878,Z7414,(R u22 Z267 22)⟩,⟨Z1311,(R Z4862 u72 72),Z1311,Z1311⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5694,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3140 63),Z6628,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z499,Z4140,(R Z7642 u92 92),Z499⟩,⟨(R u96 Z1527 96),Z4993,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2525 113),(R Z5861 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z6820 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,Z4452,Z7784,Z693⟩,⟨(R u108 Z1846 108),Z5153,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2717 49),Z6091,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3500,Z6944,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3747,Z7122,(R u65 Z117 65)⟩,⟨(R u22 Z1084 22),(R Z4754 u72 72),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z5527,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨Z3006,(R Z6484 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z315 15),(R Z3996 u72 72),Z7441,(R u15 Z315 15)⟩,⟨Z1364,(R Z4890 u72 72),Z1364,Z1364⟩,⟨Z2318,(R Z5765 u120 120),Z2318,Z2318⟩,⟨Z3191,Z6707,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z545 79),(R Z4180 u120 120),(R Z7666 u92 92),(R u79 Z545 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5042,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2543 49),(R Z5938 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6840,Z3324,Z3324⟩⟩,⟨⟨(R Z722 u110 110),(R Z4504 u120 120),(R Z7837 u110 110),(R Z722 u110 110)⟩,⟨(R u104 Z1863 104),Z5171,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u22 Z2768 22),Z6132,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3561,(R Z6979 u92 92),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3635,Z7010,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z751 79),Z4628,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1924,(R Z5425 u87 87),Z1924,Z1924⟩,⟨(R u127 Z2849 127),Z6256,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3813,Z7151,(R u84 Z181 84)⟩,⟨(R Z1260 u17 17),(R (R Z4812 u72 72) u87 87),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 Z2170 106),(R Z5578 u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3063 127),(R Z6556 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4044 u72 72),Z7486,(R u1 Z424 1)⟩,⟨Z1468,Z4917,Z1468,Z1468⟩,⟨(R Z2371 u42 42),(R Z5804 u120 120),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3227 u110 110),Z6739,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4352 u87 87),Z7711,(R u108 Z604 108)⟩,⟨(R u106 Z1756 106),(R Z5098 u87 87),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2598 49),(R Z6015 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z6880 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7066,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4708,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1956,(R (R Z5470 u87 87) u120 120),Z1956,Z1956⟩,⟨(R u113 Z2940 113),Z6312,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,Z7305,(R u65 Z233 65)⟩,⟨(R u18 Z1293 18),(R Z4836 u72 72),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u108 Z2218 108),Z5649,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),Z6595,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z482 u42 42),Z4104,Z7602,(R Z482 u42 42)⟩,⟨(R Z1499 u95 95),Z4969,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2477 u44 44),Z5831,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),Z6790,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4400,Z7745,(R u79 Z658 79)⟩,⟨Z1813,(R Z5124 u120 120),Z1813,Z1813⟩,⟨(R Z2670 u20 20),Z6060,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,Z6922,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z7104,(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4738 u72 72),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2007 104),(R Z5504 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2989 u42 42),(R Z6452 u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3882,(R Z7423 u92 92),(R (R Z294 u72 72) u86 86)⟩,⟨Z1333,(R Z4866 u72 72),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5702 u120 120),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3154 127),Z6664,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4152,(R Z7649 u92 92),(R u106 Z504 106)⟩,⟨Z1533,Z5000,Z1533,Z1533⟩,⟨(R u113 Z2529 113),(R Z5866 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R Z6826 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z697,Z4466,(R Z7792 u110 110),Z697⟩,⟨(R u104 Z1850 104),Z5157,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2731 113),Z6099,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3527,Z6961,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7127,(R u65 Z128 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z4763 u72 72),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2096,Z5531,Z2096,Z2096⟩,⟨(R u106 Z3010 106),(R Z6492 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4004 u72 72),Z7445,(R u79 Z341 79)⟩,⟨Z1383,(R (R Z4895 u72 72) u120 120),Z1383,Z1383⟩,⟨(R Z2343 u110 110),(R Z5776 u120 120),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3197,Z6715,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4188,(R (R Z7682 u92 92) u110 110),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5047,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z5959,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z6846,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z728 15),Z4556,Z7842,(R u15 Z728 15)⟩,⟨Z1892,Z5182,Z1892,Z1892⟩,⟨Z2787,Z6140,Z2787,Z2787⟩,⟨Z3577,Z6984,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7015,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4648,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,(R Z5429 u87 87),Z1932,Z1932⟩,⟨(R Z2881 u24 24),Z6272,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z199 1),Z3828,(R Z7167 u110 110),(R u1 Z199 1)⟩,⟨Z1268,(R Z4817 u72 72),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5583,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3075,Z6563,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z440 65),(R Z4062 u87 87),(R (R Z7574 u92 92) u110 110),(R u65 Z440 65)⟩,⟨Z1479,(R Z4952 u87 87),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5809,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6746,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R (R Z4360 u87 87) u120 120),Z7722,Z618⟩,⟨Z1770,Z5103,Z1770,Z1770⟩,⟨(R u113 Z2623 113),Z6023,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3433,Z6886,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7071,(R u1 Z39 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4716,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u104 Z1963 104),(R Z5483 u87 87),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2952 113),Z6340,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,Z3863,(R Z7358 u110 110),Z244⟩,⟨(R u18 Z1299 18),(R Z4843 u72 72),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2235,Z5667,Z2235,Z2235⟩,⟨(R u108 Z3111 108),Z6607,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z486,(R Z4112 u120 120),Z7621,Z486⟩,⟨Z1507,Z4974,Z1507,Z1507⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5835 u120 120),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3255 127),Z6808,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R Z4410 u120 120),(R Z7763 u110 110),Z671⟩,⟨Z1818,Z5130,Z1818,Z1818⟩,⟨(R u84 Z2683 84),Z6068,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3467,Z6933,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R Z7108 u92 92),(R u1 Z91 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4743 u72 72),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2015,(R Z5508 u87 87),Z2015,Z2015⟩,⟨(R u106 Z2994 106),(R Z6460 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z298 u86 86),Z3886,(R Z7428 u92 92),(R Z298 u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z4873 u72 72) u120 120),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u108 Z2287 108),Z5707,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3165 127),(R Z6691 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4160,(R (R Z7656 u92 92) u110 110),(R u15 Z518 15)⟩,⟨(R u96 Z1542 96),(R Z5018 u120 120),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2533 113),(R Z5870 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6830,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z708,Z4478,Z7796,Z708⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5162 u120 120),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2739 113),Z6111,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,Z6969,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7134,Z141⟩,⟨Z1141,(R Z4767 u72 72),Z1141,Z1141⟩,⟨(R Z2107 u42 42),Z5547,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3023 63),Z6512,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z364,(R Z4016 u72 72),Z7451,Z364⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4899 u72 72),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2350,Z5781,Z2350,Z2350⟩,⟨Z3201,Z6720,Z3201,Z3201⟩⟩,⟨⟨Z567,(R Z4320 u87 87),(R Z7686 u92 92),Z567⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5051 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5980,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3357,(R Z6852 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),(R Z4578 u120 120),Z7852,(R u15 Z734 15)⟩,⟨Z1897,Z5186,Z1897,Z1897⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z6156 u110 110),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3585,Z6990,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z7026,(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R Z4684 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1942,(R Z5444 u87 87),Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),Z6284,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z207 1),Z3832,Z7171,(R u1 Z207 1)⟩,⟨Z1283,(R Z4822 u72 72),Z1283,Z1283⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨Z3086,Z6571,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4074,Z7585,(R u65 Z450 65)⟩,⟨Z1483,(R Z4957 u87 87),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5813,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z6773,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4366 u87 87),Z7730,(R u15 Z634 15)⟩,⟨Z1787,Z5109,Z1787,Z1787⟩,⟨(R u113 Z2634 113),Z6032,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,Z6893,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3688,(R Z7078 u110 110),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z943 u17 17),(R Z4724 u120 120),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1977,(R Z5487 u87 87),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6404 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3874,(R Z7393 u110 110),(R u22 Z259 22)⟩,⟨(R u18 Z1305 18),(R Z4847 u72 72),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5671,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3125 63),Z6619,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4130 u87 87),(R Z7633 u92 92),(R u106 Z495 106)⟩,⟨(R u22 Z1517 22),Z4978,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2514 49),Z5855,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6816,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z689,Z4420,Z7767,Z689⟩,⟨Z1834,Z5136,Z1834,Z1834⟩,⟨Z2700,Z6080,Z2700,Z2700⟩,⟨Z3493,Z6937,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R Z7117 u92 92),(R u1 Z103 1)⟩,⟨(R Z1075 u87 87),(R (R Z4748 u72 72) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u104 Z2061 104),(R Z5518 u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3002,(R Z6472 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R Z3980 u72 72),(R Z7433 u92 92),(R u15 Z305 15)⟩,⟨Z1343,(R (R Z4880 u72 72) u120 120),Z1343,Z1343⟩,⟨Z2302,Z5759,Z2302,Z2302⟩,⟨Z3182,(R Z6699 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),Z4172,(R Z7661 u92 92),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5026 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z5882,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z6836,Z3319,Z3319⟩⟩,⟨⟨Z718,Z4496,(R Z7812 u110 110),Z718⟩,⟨(R u108 Z1859 108),Z5167,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2750,(R Z6124 u92 92),Z2750,Z2750⟩,⟨Z3553,(R Z6973 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z156,Z3774,(R Z7141 u110 110),Z156⟩,⟨(R Z1153 u24 24),(R (R Z4803 u72 72) u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2113 106),Z5555,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3045 127),Z6532,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4030 u72 72),Z7458,(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,(R Z4903 u72 72),Z1398,Z1398⟩,⟨Z2357,Z5785,Z2357,Z2357⟩,⟨Z3212,(R Z6727 u110 110),Z3212,Z3212⟩⟩,⟨⟨Z582,(R Z4332 u87 87),Z7691,Z582⟩,⟨(R Z1733 u42 42),(R Z5055 u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2572 113),Z5991,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z6860,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),Z4600,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1905,(R Z5190 u120 120),Z1905,Z1905⟩,⟨Z2806,Z6163,Z2806,Z2806⟩,⟨Z3591,(R Z6997 u110 110),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7006,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4614,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,(R Z5421 u87 87),Z1920,Z1920⟩,⟨(R u63 Z2820 63),(R Z6248 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z167 u20 20),Z3800,(R Z7148 u110 110),(R Z167 u20 20)⟩,⟨Z1242,(R (R Z4809 u72 72) u87 87),Z1242,Z1242⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5565,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4040 u72 72) u120 120),(R Z7483 u110 110),(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u32 32),Z4912,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2368,Z5792,Z2368,Z2368⟩,⟨(R Z3224 u110 110),Z6735,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4346 u87 87),Z7702,(R u108 Z595 108)⟩,⟨(R u106 Z1749 106),(R Z5093 u87 87),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2595 49),Z6000,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,Z6872,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,Z7035,(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4700 u120 120),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z1951 104),(R Z5465 u87 87),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2929 49),(R Z6303 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,Z7297,(R u65 Z226 65)⟩,⟨(R u18 Z1290 18),(R Z4832 u72 72),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2212 u44 44),(R Z5640 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),(R Z6588 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z471,Z4092,Z7594,Z471⟩,⟨(R Z1495 u95 95),(R Z4964 u87 87),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2470,(R Z5825 u120 120),Z2470,Z2470⟩,⟨(R u63 Z3247 63),Z6783,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4376,Z7739,(R u79 Z648 79)⟩,⟨Z1808,Z5114,Z1808,Z1808⟩,⟨Z2653,(R Z6055 u92 92),Z2653,Z2653⟩,⟨Z3456,Z6900,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,Z7097,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4733 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2002 u40 40),(R (R Z5500 u87 87) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2986 u42 42),Z6440,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z269,Z3879,(R Z7419 u110 110),Z269⟩,⟨Z1320,(R Z4863 u72 72),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5695 u120 120),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3151 127),(R Z6659 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4142,(R Z7643 u92 92),(R u106 Z500 106)⟩,⟨(R u96 Z1529 96),Z4997,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2526 113),(R Z5863 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z6821 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,Z4456,Z7785,Z694⟩,⟨Z1847,(R Z5154 u120 120),Z1847,Z1847⟩,⟨(R u49 Z2719 49),Z6092,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3503,Z6945,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z7124 u110 110),(R u65 Z118 65)⟩,⟨(R u22 Z1085 22),(R Z4756 u72 72),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z5528,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u106 Z3007 106),(R Z6487 u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3998 u72 72),Z7442,(R u15 Z317 15)⟩,⟨Z1366,(R Z4892 u72 72),Z1366,Z1366⟩,⟨Z2319,Z5766,Z2319,Z2319⟩,⟨Z3194,Z6708,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4182,(R (R Z7674 u92 92) u110 110),(R u79 Z550 79)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z5043,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u49 Z2544 49),Z5942,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6842,Z3325,Z3325⟩⟩,⟨⟨(R Z723 u110 110),Z4506,(R Z7838 u110 110),(R Z723 u110 110)⟩,⟨Z1871,Z5178,Z1871,Z1871⟩,⟨(R u22 Z2769 22),Z6135,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3564,(R Z6980 u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7012 u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4636,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1929,(R Z5426 u87 87),Z1929,Z1929⟩,⟨(R (R Z2855 u87 87) u120 120),Z6260,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z3823,(R Z7159 u110 110),(R u84 Z183 84)⟩,⟨Z1262,(R Z4813 u72 72),Z1262,Z1262⟩,⟨(R u106 Z2171 106),Z5580,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3068,Z6559,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R Z4046 u72 72),Z7487,(R u1 Z426 1)⟩,⟨Z1470,(R Z4918 u120 120),Z1470,Z1470⟩,⟨(R Z2373 u42 42),Z5806,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3228 u110 110),Z6740,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4354 u87 87),(R Z7719 u110 110),(R u108 Z606 108)⟩,⟨(R u106 Z1758 106),(R (R Z5099 u87 87) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2610 49),(R Z6016 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,Z6881,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7067,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4710 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,(R Z5471 u87 87),Z1957,Z1957⟩,⟨(R u113 Z2943 113),Z6316,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7331,(R u65 Z237 65)⟩,⟨(R u18 Z1296 18),(R Z4837 u72 72),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u108 Z2219 108),(R Z5650 u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3105 108),Z6596,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z483 u42 42),Z4108,Z7603,(R Z483 u42 42)⟩,⟨Z1500,Z4970,Z1500,Z1500⟩,⟨(R Z2478 u40 40),(R Z5832 u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z6791,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4404,Z7746,(R u79 Z659 79)⟩,⟨Z1814,Z5125,Z1814,Z1814⟩,⟨(R Z2671 u20 20),Z6063,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3463,Z6929,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3719,Z7105,(R Z87 u82 82)⟩,⟨Z1023,(R Z4739 u72 72),Z1023,Z1023⟩,⟨(R u104 Z2009 104),(R Z5505 u87 87),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2990 u42 42),(R Z6455 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z295 u72 72),Z3883,(R Z7424 u92 92),(R Z295 u72 72)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4867 u72 72),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5703,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3162 127),Z6667,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4154,(R Z7650 u92 92),(R u106 Z505 106)⟩,⟨Z1536,Z5001,Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z5867 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z6827 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,Z4468,(R Z7793 u110 110),Z702⟩,⟨(R u104 Z1851 104),Z5159,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2732 113),Z6100,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3528,Z6963,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,Z7128,(R u65 Z129 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4764 u72 72),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2102,Z5542,Z2102,Z2102⟩,⟨(R u106 Z3011 106),Z6495,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4010 u72 72),Z7447,(R u79 Z344 79)⟩,⟨Z1387,(R Z4896 u72 72),Z1387,Z1387⟩,⟨(R Z2344 u110 110),Z5778,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3198,Z6716,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),(R Z4314 u87 87),(R (R Z7683 u92 92) u110 110),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5048 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5960,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3352,Z6847,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z729 15),Z4568,(R Z7849 u110 110),(R u15 Z729 15)⟩,⟨Z1893,Z5183,Z1893,Z1893⟩,⟨Z2796,Z6147,Z2796,Z2796⟩,⟨Z3578,Z6986,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7023 u110 110),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4676,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R Z5430 u87 87),Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6279 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R Z7168 u110 110),(R u1 Z200 1)⟩,⟨Z1273,(R Z4818 u72 72),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5584 u120 120),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3080,Z6564,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z446 65),(R Z4063 u87 87),(R Z7575 u92 92),(R u65 Z446 65)⟩,⟨Z1480,(R Z4953 u87 87),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5810,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6747,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4362 u87 87),(R Z7727 u110 110),(R u15 Z621 15)⟩,⟨Z1783,Z5105,Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z6027,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R Z6889 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,Z7072,(R u1 Z40 1)⟩,⟨Z917,Z4718,Z917,Z917⟩,⟨(R u104 Z1966 104),(R Z5484 u87 87),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2953 113),Z6343,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z3866,Z7360,Z247⟩,⟨(R u18 Z1302 18),(R Z4844 u72 72),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2241,Z5668,Z2241,Z2241⟩,⟨(R u108 Z3114 108),Z6608,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z488,Z4116,(R Z7629 u110 110),Z488⟩,⟨(R u22 Z1508 22),Z4975,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2509 49),(R Z5836 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6809,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z678,(R Z4411 u120 120),(R Z7764 u110 110),Z678⟩,⟨Z1821,Z5132,Z1821,Z1821⟩,⟨(R u84 Z2688 84),Z6071,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3488,(R Z6934 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R (R Z7114 u92 92) u110 110),(R u1 Z92 1)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z4745 u72 72),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2029,Z5509,Z2029,Z2029⟩,⟨Z2995,(R Z6463 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z3963 u120 120),(R (R Z7430 u92 92) u110 110),(R (R Z299 u72 72) u86 86)⟩,⟨(R Z1339 u82 82),(R Z4874 u72 72),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2293 108),Z5756,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3166 127),(R Z6692 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4166,(R Z7657 u92 92),(R u15 Z519 15)⟩,⟨Z1545,Z5020,Z1545,Z1545⟩,⟨(R u113 Z2534 113),Z5871,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6831,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z709,Z4480,(R Z7804 u110 110),Z709⟩,⟨(R u104 Z1856 104),Z5163,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2743 113),Z6112,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z6970,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z146,Z3765,Z7135,Z146⟩,⟨Z1142,(R (R Z4799 u72 72) u87 87),Z1142,Z1142⟩,⟨(R Z2108 u42 42),(R Z5548 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6517 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4018 u72 72),Z7452,(R Z375 u40 40)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z4900 u72 72),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2351,Z5782,Z2351,Z2351⟩,⟨Z3203,Z6721,Z3203,Z3203⟩⟩,⟨⟨Z568,(R Z4322 u87 87),(R Z7687 u92 92),Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),(R Z5983 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,Z6854,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),(R Z4580 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1899,(R Z5187 u120 120),Z1899,Z1899⟩,⟨(R (R Z2803 u86 86) u120 120),Z6159,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3586,Z6991,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7031 u110 110),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),Z4688,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1943,(R Z5449 u87 87),Z1943,Z1943⟩,⟨Z2912,Z6287,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),Z3842,Z7172,(R u1 Z212 1)⟩,⟨Z1285,(R (R Z4823 u72 72) u120 120),Z1285,Z1285⟩,⟨Z2203,Z5616,Z2203,Z2203⟩,⟨(R Z3092 u44 44),Z6572,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4076,Z7587,(R u65 Z452 65)⟩,⟨Z1490,(R Z4958 u87 87),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5814 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6778,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z643,(R Z4368 u87 87),Z7731,Z643⟩,⟨Z1788,Z5110,Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z6040,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,Z7080,(R u1 Z44 1)⟩,⟨(R u84 Z951 84),(R Z4726 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1989,(R Z5495 u87 87),Z1989,Z1989⟩,⟨Z2961,Z6412,Z2961,Z2961⟩⟩,⟨⟨(R u22 Z261 22),Z3875,(R Z7411 u92 92),(R u22 Z261 22)⟩,⟨(R u18 Z1306 18),(R Z4848 u72 72),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5678,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3127 63),Z6620,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z496,(R Z4132 u87 87),(R (R Z7639 u92 92) u110 110),Z496⟩,⟨(R u22 Z1518 22),Z4987,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2515 49),(R Z5857 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z6817,Z3264,Z3264⟩⟩,⟨⟨Z690,Z4424,Z7768,Z690⟩,⟨(R (R Z1843 u40 40) u44 44),Z5148,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2706 49),(R Z6085 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,Z6938,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,Z7118,(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z4749 u72 72),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R u104 Z2067 104),Z5522,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u106 Z3003 106),(R (R Z6479 u92 92) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3990 u72 72) u87 87),Z7434,(R u15 Z308 15)⟩,⟨Z1344,(R Z4881 u72 72),Z1344,Z1344⟩,⟨Z2303,Z5760,Z2303,Z2303⟩,⟨Z3183,(R Z6700 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z539 79),Z4174,(R (R Z7663 u92 92) u110 110),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5027,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z5914,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z6837,Z3320,Z3320⟩⟩,⟨⟨(R Z719 u110 110),Z4498,(R Z7813 u110 110),(R Z719 u110 110)⟩,⟨Z1860,Z5168,Z1860,Z1860⟩,⟨Z2753,Z6125,Z2753,Z2753⟩,⟨Z3555,(R Z6974 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z159,Z3793,Z7142,Z159⟩,⟨(R Z1154 u24 24),(R (R Z4804 u72 72) u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5556 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),Z6535,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4032 u72 72),Z7459,(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,(R Z4906 u87 87),Z1404,Z1404⟩,⟨Z2358,(R Z5786 u120 120),Z2358,Z2358⟩,⟨Z3214,Z6728,Z3214,Z3214⟩⟩,⟨⟨(R Z587 u44 44),(R Z4334 u87 87),(R Z7693 u110 110),(R Z587 u44 44)⟩,⟨(R Z1734 u42 42),Z5056,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2573 113),Z5992,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,Z6861,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),Z4602,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1906,(R Z5191 u120 120),Z1906,Z1906⟩,⟨(R u63 Z2808 63),Z6164,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3594,Z6998,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7007,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4616,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,(R Z5422 u87 87),Z1922,Z1922⟩,⟨(R u63 Z2826 63),Z6252,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z175 84),Z3808,Z7149,(R u84 Z175 84)⟩,⟨(R Z1257 u17 17),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5574 u120 120),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4042 u72 72),(R Z7484 u110 110),(R u1 Z421 1)⟩,⟨Z1447,Z4915,Z1447,Z1447⟩,⟨(R Z2369 u42 42),Z5802,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3225,Z6737,Z3225,Z3225⟩⟩,⟨⟨(R u108 Z600 108),(R Z4348 u87 87),Z7706,(R u108 Z600 108)⟩,⟨(R u106 Z1753 106),(R Z5094 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2596 49),Z6007,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,(R Z6878 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7036,(R u65 Z32 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4704,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z1953 104),(R Z5467 u87 87),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2930 49),(R Z6304 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,Z7298,(R u65 Z227 65)⟩,⟨Z1291,(R Z4833 u72 72),Z1291,Z1291⟩,⟨(R Z2214 u44 44),Z5643,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),Z6591,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z473,Z4098,Z7595,Z473⟩,⟨(R Z1496 u95 95),(R Z4965 u87 87),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5828,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),Z6784,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4384,Z7740,(R u79 Z656 79)⟩,⟨Z1809,Z5118,Z1809,Z1809⟩,⟨Z2659,(R Z6056 u92 92),Z2659,Z2659⟩,⟨Z3458,Z6917,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,Z7098,(R u65 Z66 65)⟩,⟨(R u84 Z1006 84),(R (R Z4736 u72 72) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2004 104),(R Z5501 u87 87),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2987,Z6444,Z2987,Z2987⟩⟩,⟨⟨Z282,Z3880,Z7421,Z282⟩,⟨Z1321,(R Z4864 u72 72),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5698,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3152 127),(R Z6660 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4144,(R Z7644 u92 92),(R u106 Z501 106)⟩,⟨(R u96 Z1530 96),Z4998,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2527 113),Z5864,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z6823 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R Z4458 u120 120),Z7786,Z695⟩,⟨Z1848,Z5155,Z1848,Z1848⟩,⟨Z2724,Z6093,Z2724,Z2724⟩,⟨Z3505,(R Z6959 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7125,(R u65 Z126 65)⟩,⟨(R u22 Z1086 22),(R Z4758 u72 72),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5529 u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u106 Z3008 106),(R Z6488 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4000 u72 72),Z7443,(R u15 Z318 15)⟩,⟨Z1381,(R Z4893 u72 72),Z1381,Z1381⟩,⟨Z2339,Z5774,Z2339,Z2339⟩,⟨Z3195,Z6711,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4184,(R Z7676 u92 92),(R u79 Z551 79)⟩,⟨Z1659,(R Z5044 u120 120),Z1659,Z1659⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5955,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3326,(R Z6844 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),Z4510,(R Z7839 u110 110),(R u15 Z726 15)⟩,⟨Z1874,(R Z5180 u120 120),Z1874,Z1874⟩,⟨(R u22 Z2773 22),Z6136,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3572,(R Z6981 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7013,(R u65 Z20 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4638 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1930,(R Z5427 u87 87),Z1930,Z1930⟩,⟨Z2870,Z6264,Z2870,Z2870⟩⟩,⟨⟨(R Z189 u72 72),Z3826,Z7161,(R Z189 u72 72)⟩,⟨Z1264,(R Z4814 u72 72),Z1264,Z1264⟩,⟨(R u106 Z2172 106),(R Z5581 u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3071,Z6560,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4048 u72 72),Z7488,(R u65 Z434 65)⟩,⟨Z1471,Z4919,Z1471,Z1471⟩,⟨(R Z2374 u42 42),Z5807,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3229 u110 110),(R Z6744 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4356 u87 87),Z7720,(R u108 Z609 108)⟩,⟨Z1761,(R Z5100 u87 87),Z1761,Z1761⟩,⟨(R u113 Z2621 113),Z6019,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z6882,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7069,(R u1 Z37 1)⟩,⟨(R u22 (R u18 Z881 18) 22),(R Z4712 u120 120),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1960,(R Z5472 u87 87),Z1960,Z1960⟩,⟨(R u113 Z2946 113),(R Z6336 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7350,(R u65 Z238 65)⟩,⟨(R u18 Z1297 18),(R Z4839 u72 72),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u108 Z2223 108),Z5663,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3108,Z6599,Z3108,Z3108⟩⟩,⟨⟨(R Z484 u42 42),(R Z4110 u120 120),Z7604,(R Z484 u42 42)⟩,⟨(R u22 Z1505 22),Z4971,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5833,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z6792,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4406,(R Z7755 u110 110),(R u79 Z660 79)⟩,⟨Z1815,Z5128,Z1815,Z1815⟩,⟨Z2681,Z6064,Z2681,Z2681⟩,⟨Z3464,Z6930,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z7106,Z88⟩,⟨(R u22 Z1025 22),(R Z4741 u72 72),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2010 104),(R (R Z5506 u87 87) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2991 u42 42),(R Z6456 u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3884,(R Z7425 u92 92),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4871 u72 72),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u108 Z2285 108),Z5704,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3163 127),Z6668,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z506,Z4156,(R Z7651 u92 92),Z506⟩,⟨(R u96 Z1538 96),Z5012,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2531 113),Z5868,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6828 u92 92),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z703,Z4474,Z7794,Z703⟩,⟨(R u108 Z1852 108),Z5160,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2733 113),Z6107,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,(R Z6967 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z7129,(R u65 Z130 65)⟩,⟨(R u22 Z1096 22),(R (R Z4765 u72 72) u120 120),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2104 u42 42),Z5543,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3013,Z6496,Z3013,Z3013⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4012 u72 72),(R Z7449 u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4897 u72 72),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2345 u110 110),Z5779,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3199,Z6718,Z3199,Z3199⟩⟩,⟨⟨Z562,(R Z4316 u87 87),(R (R Z7684 u92 92) u110 110),Z562⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5049,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z5968,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z6848,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),Z4572,(R Z7850 u110 110),(R u15 Z731 15)⟩,⟨Z1894,(R Z5184 u120 120),Z1894,Z1894⟩,⟨(R Z2800 u120 120),Z6148,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3579,(R Z6988 u110 110),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7024,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4680,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1934,(R Z5433 u87 87),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6280 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R Z7169 u110 110),(R u1 Z201 1)⟩,⟨Z1274,(R Z4820 u72 72),Z1274,Z1274⟩,⟨(R u106 Z2182 106),(R Z5585 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3082,Z6567,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),(R Z4064 u87 87),(R Z7576 u92 92),(R u65 Z447 65)⟩,⟨Z1481,(R Z4954 u87 87),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5811 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z6764,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4363 u87 87),(R Z7728 u110 110),(R u15 Z622 15)⟩,⟨Z1785,Z5106,Z1785,Z1785⟩,⟨(R u113 Z2632 113),Z6028,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,Z6890,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3684,Z7073,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z940 u17 17) u20 20),Z4720,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1969,(R (R Z5485 u87 87) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2955 113),Z6344,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3868,Z7368,(R u22 Z250 22)⟩,⟨(R u18 Z1303 18),(R Z4845 u72 72),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5669 u120 120),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3119 u92 92),(R Z6615 u110 110),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u106 Z489 106),Z4118,Z7631,(R u106 Z489 106)⟩,⟨(R u22 Z1509 22),(R Z4976 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2510 49),Z5837,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z6814 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z686,(R Z4412 u120 120),(R Z7765 u110 110),Z686⟩,⟨Z1822,Z5134,Z1822,Z1822⟩,⟨(R u84 Z2693 84),Z6072,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3489,Z6935,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R Z7115 u92 92),(R u1 Z100 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z4746 u72 72),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u104 Z2057 104),Z5515,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u106 Z2997 106),(R Z6464 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,(R Z3976 u72 72),(R Z7431 u92 92),Z300⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4875 u72 72),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2295,Z5757,Z2295,Z2295⟩,⟨Z3175,(R Z6695 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),Z4168,(R Z7658 u92 92),(R u15 Z524 15)⟩,⟨(R Z1551 u86 86),Z5024,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2535 113),(R Z5872 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z6833,Z3317,Z3317⟩⟩,⟨⟨Z711,Z4482,Z7805,Z711⟩,⟨(R u104 Z1857 104),Z5164,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2744 113),Z6120,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z6971 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z150,Z3767,Z7136,Z150⟩,⟨(R Z1150 u24 24),(R (R Z4800 u72 72) u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2110 106),Z5550,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),(R Z6520 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4020 u72 72),Z7455,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1393 u95 95),(R (R Z4901 u72 72) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2352,(R Z5783 u120 120),Z2352,Z2352⟩,⟨Z3208,Z6722,Z3208,Z3208⟩⟩,⟨⟨Z573,(R Z4324 u87 87),Z7688,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5053,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z5984 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z6855,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z738 15),Z4584,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1900,Z5188,Z1900,Z1900⟩,⟨(R Z2804 u86 86),Z6160,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3587,Z6992,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R Z7032 u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z4692,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1944,(R (R Z5451 u87 87) u120 120),Z1944,Z1944⟩,⟨(R u49 Z2920 49),Z6288,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,Z7294,(R u1 Z213 1)⟩,⟨Z1286,(R Z4824 u72 72),Z1286,Z1286⟩,⟨Z2204,Z5626,Z2204,Z2204⟩,⟨Z3093,Z6579,Z3093,Z3093⟩⟩,⟨⟨Z455,Z4084,Z7588,Z455⟩,⟨Z1491,(R Z4961 u87 87),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5815 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z6780,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4370,Z7732,(R u79 Z645 79)⟩,⟨Z1789,Z5111,Z1789,Z1789⟩,⟨(R u113 Z2636 113),Z6043,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z6897 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3699,Z7081,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z952 84),(R Z4728 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1990,(R (R Z5496 u87 87) u120 120),Z1990,Z1990⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨Z262,Z3876,Z7412,Z262⟩,⟨Z1307,(R Z4859 u72 72),Z1307,Z1307⟩,⟨(R u108 Z2273 108),(R Z5684 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3128 63),Z6623,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z497,Z4134,(R Z7640 u92 92),Z497⟩,⟨Z1519,(R Z4988 u120 120),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z5859,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6818 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,Z4432,Z7773,Z691⟩,⟨(R (R Z1844 u40 40) u44 44),Z5151,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),(R Z6087 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z6942 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,Z7119,(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z4750 u72 72),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z5523,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨Z3004,(R (R Z6480 u92 92) u110 110),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3992 u72 72) u87 87),Z7435,(R u15 Z309 15)⟩,⟨Z1349,(R Z4882 u72 72),Z1349,Z1349⟩,⟨Z2304,Z5762,Z2304,Z2304⟩,⟨Z3188,Z6703,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z543 79),Z4176,(R Z7664 u92 92),(R u79 Z543 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5028,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2540 113),Z5922,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,Z6838,Z3321,Z3321⟩⟩,⟨⟨(R Z720 u110 110),Z4500,Z7816,(R Z720 u110 110)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5169 u120 120),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u22 Z2757 22),Z6128,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3559,(R Z6976 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3794,Z7143,(R Z162 u20 20)⟩,⟨Z1235,(R (R Z4805 u72 72) u87 87),Z1235,Z1235⟩,⟨(R u106 Z2116 106),Z5558,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3050 127),Z6536,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R Z4034 u72 72),Z7460,Z406⟩,⟨Z1410,Z4907,Z1410,Z1410⟩,⟨Z2362,(R Z5787 u120 120),Z2362,Z2362⟩,⟨Z3216,Z6729,Z3216,Z3216⟩⟩,⟨⟨(R Z588 u44 44),(R Z4336 u87 87),Z7694,(R Z588 u44 44)⟩,⟨Z1735,(R Z5088 u87 87),Z1735,Z1735⟩,⟨(R u113 Z2575 113),Z5995,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,Z6862,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z743 79),Z4606,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z5192,Z1911,Z1911⟩,⟨(R u63 Z2811 63),Z6168,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,Z6999,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37976 ok37976)
