import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s22799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105560632983568) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 1004413776705437704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 65426781003847) (lf 1062952873400696844) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792886373586534460)) (node (node (lf 11476787339) (lf 85769423487004) (lf 11476787339) (lf 11476787339)) (node (lf 4094107699) (lf 882810541734133802) (lf 4094107699) (lf 4094107699)) (node (lf 942187) (lf 8560280123490093989908) (lf 942187) (lf 942187)) (lf 3244301)) (node (node (lf 12282159239) (lf 1116998268757737512) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 1099000917913403462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 109412288176133265261412394) (lf 9002857882564526833714) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3277139)) (node (node (lf 990895282651873428) (lf 963872582355566650) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630687948871) (lf 9002812823478508863496) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986667575) (lf 8707908158857985982556) (lf 7986667575) (lf 7986667575)) (lf 786467))) (node (node (node (lf 1204363) (lf 136347495825424) (lf 1204363) (lf 1204363)) (node (lf 7315365933) (lf 122608834625548) (lf 7315365933) (lf 7315365933)) (node (lf 16711885015) (lf 6936723450620822208532) (lf 16711885015) (lf 16711885015)) (lf 1007735)) (node (node (lf 11745222795) (lf 963856087936253980) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 1004418177570586674) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852630117) (lf 9002812839971183280166) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 84628054252200188107210760) (lf 138546787516456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570745373) (lf 1044957723861254236) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429788193594314407980) (lf 7231970454783723536440) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3514795)) (node (node (lf 1826967) (lf 16643981390) (lf 1826967) (lf 1826967)) (node (lf 1777861) (lf 8117414143935113560072) (lf 1777861) (lf 1777861)) (lf 70926621024345) (lf 1116976278524854288))) (node (node (node (lf 1543577607) (lf 1116976278524985368) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 882810540257738772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 7969795161945964691476) (lf 1810525) (lf 1810525)) (lf 1827007)) (node (node (lf 10403094675) (lf 864785690750451752) (lf 10403094675) (lf 10403094675)) (node (lf 3825655833) (lf 1044957721445335096) (lf 3825655833) (lf 3825655833)) (node (lf 7047274535) (lf 7969876236634862157862) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 7969822190145161560200) (lf 138550008840236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516151) (lf 6272559592575707807752) (lf 516151) (lf 516151)) (node (lf 7584194665) (lf 9003056044246666379320) (lf 7584194665) (lf 7584194665)) (lf 3441009)) (node (node (lf 417827) (lf 16912449648) (lf 417827) (lf 417827)) (node (lf 1663173) (lf 747678904554258444) (lf 1663173) (lf 1663173)) (lf 136904835801273) (lf 102258474024976))) (node (node (node (lf 79790579942186610048679940) (lf 10201333784) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583834157) (lf 846767993639108646) (lf 7583834157) (lf 7583834157)) (node (lf 778319) (lf 7453331363877431509012) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 702645114753925252) (lf 963870381587218472) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184567) (lf 945863686705791044) (lf 136902151184567) (lf 136902151184567)) (node (lf 13282196226605860044900) (lf 8560136020396645777450) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195205)) (node (node (lf 51129505521677) (lf 95665028595758) (lf 51129505521677) (lf 51129505521677)) (node (lf 581699) (lf 7969741112153366380552) (lf 581699) (lf 581699)) (node (lf 16309182643) (lf 9003056046445689634876) (lf 16309182643) (lf 16309182643)) (lf 3416479)) (node (node (lf 126456052433063) (lf 122609103093823) (lf 126456052433063) (lf 126456052433063)) (node (lf 63228026216531) (lf 1062940778772611084) (lf 63228026216531) (lf 63228026216531)) (lf 16846315707) (lf 963865983540641808)))) (node (node (node (node (lf 548869) (lf 14362001424) (lf 548869) (lf 548869)) (node (lf 1053944579064430763) (lf 1044957718224109576) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 103367511432038939215052822) (lf 1062958370958917644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224719037)) (node (node (lf 15944059559947) (lf 774704905331245084) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852236851) (lf 1004418177033715754) (lf 7852236851) (lf 7852236851)) (node (lf 1925349) (lf 9003074038853966594068) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 13745439023113) (lf 14630469672) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 1044957722653294666) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726059) (lf 8560181060790966075442) (lf 15906726059) (lf 15906726059)) (lf 3539287)) (node (node (lf 86441664369572614215221262) (lf 1135009369001164858) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 7453313342881852227592) (lf 15503909063) (lf 15503909063)) (lf 16712130743) (lf 702645106632753168))) (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (node (lf 15906218155) (lf 122610311200780) (lf 15906218155) (lf 15906218155)) (node (lf 1794139) (lf 7969741118750436147220) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 1140973581) (lf 10469900316) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669491) (lf 1062972119552196658) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443580645) (lf 7969822193439333613606) (lf 16443580645) (lf 16443580645)) (lf 3211559)) (node (node (lf 101715094462601) (lf 95669054717996) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399599773) (lf 1099005867393450088) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906726061) (lf 9002857885863061717048) (lf 15906726061) (lf 15906726061)) (lf 3342691)) (node (node (lf 2214830097) (lf 14362083414) (lf 2214830097) (lf 2214830097)) (node (lf 14564237449) (lf 8560172030501967134728) (lf 14564237449) (lf 14564237449)) (lf 113643749955258445145505848) (lf 783712100156669968))) (node (node (node (lf 4765048839) (lf 95667712540696) (lf 4765048839) (lf 4765048839)) (node (lf 3154485265) (lf 1004418175557320724) (lf 3154485265) (lf 3154485265)) (node (lf 68725987057693) (lf 9002812830075578630164) (lf 68725987057693) (lf 68725987057693)) (lf 8658067569)) (node (node (lf 14161207443) (lf 1116987273641295912) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 1004410481660166204) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638257863) (lf 8560199068592405823526) (lf 15638257863) (lf 15638257863)) (lf 3359035)) (node (node (lf 6107127819) (lf 6863008546213539004462) (lf 6107127819) (lf 6107127819)) (node (lf 1564855) (lf 7231790284410349322248) (lf 1564855) (lf 1564855)) (node (lf 7852679251) (lf 9002893916859104002108) (lf 7852679251) (lf 7852679251)) (lf 3277173)) (node (node (lf 1867908) (lf 117655261151318) (lf 1867908) (lf 1867908)) (node (lf 15906463941) (lf 990873288056143884) (lf 15906463941) (lf 15906463941)) (lf 9187586568371679461560) (lf 6442778640))) (node (node (node (lf 9740061028098951421958) (lf 963853890657894424) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7583637521) (lf 1004411579695415334) (lf 7583637521) (lf 7583637521)) (node (lf 70925010313249) (lf 8707709960891962720276) (lf 70925010313249) (lf 70925010313249)) (lf 3285391)) (node (node (lf 85772108734596) (lf 1135007169977434152) (lf 85772108734596) (lf 85772108734596)) (node (lf 136352328261814) (lf 1044942878508122180) (lf 136352328261814) (lf 136352328261814)) (node (lf 13282196226605860028456) (lf 8560199070791429079082) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3342661)) (node (node (lf 51131384569869) (lf 105565330604086) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 9002758780282980319240) (lf 1630403) (lf 1630403)) (node (lf 8389599349) (lf 9002983993249698086980) (lf 8389599349) (lf 8389599349)) (lf 3408255)) (node (node (lf 3825541159) (lf 105012487356424) (lf 3825541159) (lf 3825541159)) (node (lf 12470512453668770955282) (lf 1062942977795899404) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 68727732019293) (lf 1135002771930857488)))) (node (node (node (node (lf 286739) (lf 16643981328) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 122605478772748) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 1098997064119549964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104127525053)) (node (node (lf 9887652990688889487364) (lf 783712104586002460) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852204053) (lf 1062972119015325738) (lf 7852204053) (lf 7852204053)) (node (lf 1990887) (lf 7969759143044550311974) (lf 1990887) (lf 1990887)) (lf 3490073)) (node (node (lf 31337759285257) (lf 16912449576) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 1004423677276291154) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250155) (lf 9002956961756329164850) (lf 16846250155) (lf 16846250155)) (lf 3244381)) (node (node (lf 1564833) (lf 12885819456) (lf 1564833) (lf 1564833)) (node (lf 14564253893) (lf 8560117987306438590472) (lf 14564253893) (lf 14564253893)) (lf 16577781943) (lf 819738698689216528))) (node (node (node (lf 4630683653) (lf 783709901133512728) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 860278798225293332) (lf 1433647) (lf 1433647)) (node (lf 51133398212635) (lf 6936741465019331723284) (lf 51133398212635) (lf 51133398212635)) (lf 2056439)) (node (node (lf 1204243) (lf 9298140883638609985564) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 882810542673657912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1941733) (lf 7231970444888118886438) (lf 1941733) (lf 1941733)) (lf 3309867)) (node (node (lf 119309428007061) (lf 837764096207568940) (lf 119309428007061) (lf 119309428007061)) (node (lf 139101174472877) (lf 801715503818178568) (lf 139101174472877) (lf 139101174472877)) (node (lf 7584210991) (lf 7969903268128231079992) (lf 7584210991) (lf 7584210991)) (lf 3309929)) (node (node (lf 6509830169) (lf 14630518874) (lf 6509830169) (lf 6509830169)) (node (lf 15638143113) (lf 8707836055084459556872) (lf 15638143113) (lf 15638143113)) (lf 136905775456441) (lf 10469212176))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (node (lf 7583686697) (lf 1062972117538930708) (lf 7583686697) (lf 7583686697)) (node (lf 16980353243) (lf 7453313349478921994260) (lf 16980353243) (lf 16980353243)) (lf 8658034785)) (node (node (lf 7748434236364146507923) (lf 864786790262095912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 1004421476776607804) (lf 8120705081) (lf 8120705081)) (node (lf 16577781927) (lf 8560280133385698639910) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 12550643867) (lf 7896071250339426730030) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 8707529810309797806088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7718199347) (lf 8560199080687033729084) (lf 7718199347) (lf 7718199347)) (lf 3424633)) (node (node (lf 30239724199943) (lf 1117012562409160794) (lf 30239724199943) (lf 30239724199943)) (node (lf 1941725) (lf 765703198936973324) (lf 1941725) (lf 1941725)) (lf 8389615675) (lf 837764092583575568))) (node (node (node (lf 83572078723204) (lf 1134990677303492632) (lf 83572078723204) (lf 83572078723204)) (node (lf 1466419) (lf 1004423674323501094) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450662432) (lf 9002893894868871446548) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3178761)) (node (node (lf 5838659603) (lf 102261024309288) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 1098986074036666436) (lf 1531963) (lf 1531963)) (node (lf 1925227) (lf 6936804531906789441586) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 103914386186389) (lf 138550679928886) (lf 103914386186389) (lf 103914386186389)) (node (lf 178127595151426) (lf 8560054936911655288840) (lf 178127595151426) (lf 178127595151426)) (node (lf 136355885498596) (lf 8560199086184591867974) (lf 136355885498596) (lf 136355885498596)) (lf 878287699444989976)) (node (node (lf 57728185999399) (lf 1004393985495842824) (lf 57728185999399) (lf 57728185999399)) (node (lf 981902380672499858) (lf 1098976173398310924) (lf 981902380672499858) (lf 981902380672499858)) (lf 70926889361469) (lf 1135007169977434128)))) (node (node (node (node (lf 1204357) (lf 1117010363385823248) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 122607894986764) (lf 33538124898317) (lf 33538124898317)) (node (lf 66526963769431) (lf 1062977062656868364) (lf 66526963769431) (lf 66526963769431)) (lf 9445872513899808129212)) (node (node (lf 3154255887) (lf 837755300114546716) (lf 3154255887) (lf 3154255887)) (node (lf 1387172460931465236) (lf 882810542271004722) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1876069) (lf 6789203551122010554406) (lf 1876069) (lf 1876069)) (lf 3440925)) (node (node (lf 84626873552489231146975240) (lf 7516979240) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 1004423677678944344) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792478765) (lf 8707854092572713254962) (lf 68726792478765) (lf 68726792478765)) (lf 3408225)) (node (node (lf 1564827) (lf 1116998268758130752) (lf 1564827) (lf 1564827)) (node (lf 1630345) (lf 7305757404690416893960) (lf 1630345) (lf 1630345)) (lf 66528440295513) (lf 963853888912556048))) (node (node (node (lf 13221666949) (lf 10200875032) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 1004403881905946644) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 6789203541226405904404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023647)) (node (node (lf 3422773267) (lf 1134992876326748188) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 1004418177973239864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 8560136018197622521894) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 7969714099905612644488) (lf 119858310889516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1135012671898730668) (lf 1044909887320064008) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040911023) (lf 8560262128882793775160) (lf 16040911023) (lf 16040911023)) (lf 3244397)) (node (node (lf 12953329821) (lf 917600) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 9003001974662858768392) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 136905641238745) (lf 1134992876326060048))) (node (node (node (lf 13356032135) (lf 9150449835259330035736) (lf 13356032135) (lf 13356032135)) (node (lf 4362444841) (lf 860285396503117862) (lf 4362444841) (lf 4362444841)) (node (lf 1826911) (lf 8707691946493453205524) (lf 1826911) (lf 1826911)) (lf 17249050873)) (node (node (lf 10182728842672787832836) (lf 95665028186152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953443865) (lf 891820491177246788) (lf 35737953443865) (lf 35737953443865)) (node (lf 66528037642343) (lf 9002812842170206535722) (lf 66528037642343) (lf 66528037642343)) (lf 3506497)) (node (node (lf 12550627467) (lf 11677859886) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 6789149491433807593480) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443662515) (lf 9002983988851651575868) (lf 16443662515) (lf 16443662515)) (lf 3187075)) (node (node (lf 88859811120685952352403462) (lf 122604673818632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43435743043599) (lf 891803990382395404) (lf 43435743043599) (lf 43435743043599)) (lf 16980599019) (lf 94565516541968))) (node (node (node (lf 2885787659) (lf 837755296490520604) (lf 2885787659) (lf 2885787659)) (node (lf 133053390700723) (lf 1099000915765919782) (lf 133053390700723) (lf 133053390700723)) (node (lf 876647) (lf 8707809040083765051412) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 12282175639) (lf 12885426216) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 1004421477447696454) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315742763) (lf 7969840214434912895026) (lf 7315742763) (lf 7315742763)) (lf 3490127)) (node (node (lf 846764701413228692) (lf 105565599039546) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459221259480481796) (lf 6936777487219280986120) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121147495) (lf 8707854113463434182744) (lf 8121147495) (lf 8121147495)) (lf 7516520483)) (node (node (lf 7046766601) (lf 1004406080123928584) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 1062950674377408524) (lf 1761367) (lf 1761367)) (lf 68726792364093) (lf 1116994970222805008))))) (node (node (node (node (node (lf 90117) (lf 1116998268757737488) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 1004418174752014344) (lf 102816082665643) (lf 102816082665643)) (node (lf 47834326425623) (lf 1098981670956531724) (lf 47834326425623) (lf 47834326425623)) (lf 139105067245789)) (node (node (lf 11476885643) (lf 1116978477548240924) (lf 11476885643) (lf 11476885643)) (node (lf 3825623061) (lf 1004410480452206634) (lf 3825623061) (lf 3825623061)) (node (lf 876579) (lf 9003001981259928535060) (lf 876579) (lf 876579)) (lf 3260685)) (node (node (lf 14429642887) (lf 1135012667535654952) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 1004418179181199434) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040960235) (lf 8560172053591711318066) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 990895282853224596) (lf 9298140900131284402234) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 47834057990151) (lf 6936804508817045258248) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712130803) (lf 9003056064037875679324) (lf 16712130803) (lf 16712130803)) (lf 917539))) (node (node (node (lf 873778601320824964) (lf 138546787516432) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 7315234829) (lf 122609103093772) (lf 7315234829) (lf 7315234829)) (node (lf 14564384921) (lf 7231871355800711905300) (lf 14564384921) (lf 14564384921)) (lf 974959)) (node (node (lf 11745222791) (lf 117658213859356) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 1004421476105519154) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315693637) (lf 6936804525309719674918) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 84628054252200188107194376) (lf 1135043453861691432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115557187757) (lf 1062972122370768988) (lf 106115557187757) (lf 106115557187757)) (node (lf 13429788191944845590572) (lf 7969840217733447778360) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539297)) (node (node (lf 1826959) (lf 117654187327566) (lf 1826959) (lf 1826959)) (node (lf 1908933) (lf 8560136001704948105224) (lf 1908933) (lf 1908933)) (lf 66527500640313) (lf 1134990677302771728))) (node (node (node (lf 2617319431) (lf 1134990677302902808) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 1004410478975811604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 8117369114535909539860) (lf 68725987057755) (lf 68725987057755)) (lf 9445859000902036996286)) (node (node (lf 12013707411) (lf 11543085096) (lf 12013707411) (lf 12013707411)) (node (lf 8120639543) (lf 1062972119954849848) (lf 8120639543) (lf 8120639543)) (node (lf 6912794663) (lf 8560172046994641551398) (lf 6912794663) (lf 6912794663)) (lf 3408183)) (node (node (lf 1269787) (lf 1116987273641852972) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 6567707497755597504520) (lf 516143) (lf 516143)) (node (lf 8657969257) (lf 8117450201319434911804) (lf 8657969257) (lf 8657969257)) (lf 3457393)) (node (node (lf 1409156) (lf 138555109113976) (lf 1409156) (lf 1409156)) (node (lf 1810635) (lf 801722100888010764) (lf 1810635) (lf 1810635)) (lf 9445854497302812360920) (lf 105557411561488))) (node (node (node (lf 9739988966106397196292) (lf 10201464856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7583670289) (lf 846767995786592294) (lf 7583670289) (lf 7583670289)) (node (lf 1827035) (lf 7969840197942238478356) (lf 1827035) (lf 1827035)) (lf 3195139)) (node (node (lf 85772108734610) (lf 100062001020968) (lf 85772108734610) (lf 85772108734610)) (node (lf 136901614297241) (lf 1004418178778546244) (lf 136901614297241) (lf 136901614297241)) (node (lf 108807751488355205487820840) (lf 8707709972986590625834) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227973)) (node (node (lf 33537050976269) (lf 1116988373153480750) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 8117315064743311228936) (lf 614467) (lf 614467)) (node (lf 9224480056519836713138) (lf 9003074060844199149628) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441021)) (node (node (lf 126455515504774) (lf 122609640030271) (lf 126455515504774) (lf 126455515504774)) (node (lf 50033618214931) (lf 1098969576328445964) (lf 50033618214931) (lf 50033618214931)) (lf 16846250203) (lf 95663954444304)))) (node (node (node (node (lf 90119) (lf 14630469648) (lf 90119) (lf 90119)) (node (lf 1053937981860438154) (lf 1062954524547579912) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311441748167) (lf 1044950569250865164) (lf 119311441748167) (lf 119311441748167)) (lf 139104664527069)) (node (node (lf 24740957921293) (lf 6862972507520915324956) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852154901) (lf 1004421475568648234) (lf 7852154901) (lf 7852154901)) (node (lf 1990885) (lf 6789167522324991524902) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 48929945346069) (lf 786472) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124061) (lf 1062972121162809418) (lf 4094124061) (lf 4094124061)) (node (lf 16040943819) (lf 8707755013380910923826) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 1319067) (lf 9298276008120105762874) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 7748461248061741924360) (lf 14430036103) (lf 14430036103)) (lf 16577880279) (lf 83565568262160))) (node (node (node (lf 4630585349) (lf 8043483061248158040088) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884139) (lf 127558314950668) (lf 130304812884139) (lf 130304812884139)) (node (lf 51133398278219) (lf 8560036929110215540756) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 1140973577) (lf 136349911810076) (lf 1140973577) (lf 1140973577)) (node (lf 101717107859607) (lf 1098983324385181746) (lf 101717107859607) (lf 101717107859607)) (node (lf 1908965) (lf 8560118003799113007142) (lf 1908965) (lf 1908965)) (lf 3309863)) (node (node (lf 101715631349909) (lf 783720900679024684) (lf 101715631349909) (lf 101715631349909)) (node (lf 139100906021037) (lf 1099008066416705644) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676909) (lf 7969876246530466807864) (lf 15906676909) (lf 15906676909)) (lf 3178857)) (node (node (lf 6509830173) (lf 14362214486) (lf 6509830173) (lf 6509830173)) (node (lf 1908953) (lf 8707745983091911983112) (lf 1908953) (lf 1908953)) (lf 113643749955257345633878072) (lf 819740897712504848))) (node (node (node (lf 10134560903) (lf 7084369463003828371480) (lf 10134560903) (lf 10134560903)) (node (lf 7583686701) (lf 1004421474092253204) (lf 7583686701) (lf 7583686701)) (node (lf 1567305453124927516) (lf 6936804515414115024916) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 8658067553)) (node (node (lf 12013756563) (lf 1135001672419213352) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 1004411581171810364) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 9002920926362240368678) (lf 15638257831) (lf 15638257831)) (lf 3391803)) (node (node (lf 6107389979) (lf 100067235512366) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 7305577260705321746440) (lf 1564847) (lf 1564847)) (node (lf 7852679219) (lf 8560181066288524214332) (lf 7852679219) (lf 7852679219)) (lf 3309941)) (node (node (lf 15302230148) (lf 1117010363385905238) (lf 15302230148) (lf 15302230148)) (node (lf 15906611403) (lf 1044916484389896204) (lf 15906611403) (lf 15906611403)) (lf 9445854497302006923448) (lf 7516520464))) (node (node (node (lf 9740061028098951421956) (lf 981868288093667352) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583834129) (lf 1004413778718703654) (lf 7583834129) (lf 7583834129)) (node (lf 12987084341976450695256) (lf 9002857866071852417044) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3293443)) (node (node (lf 3691192343) (lf 864793387331960872) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780440) (lf 1044957722250641476) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16712016103) (lf 9002983978956046925866) (lf 16712016103) (lf 16712016103)) (lf 3162439)) (node (node (lf 85835946946058649289785356) (lf 864791191529979958) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 6567806576947399835656) (lf 1663171) (lf 1663171)) (node (lf 13724936103172250681444) (lf 8707908145663846449220) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3441023)) (node (node (lf 2751782921) (lf 122604673400840) (lf 2751782921) (lf 2751782921)) (node (lf 133605361377491) (lf 846774590507466764) (lf 133605361377491) (lf 133605361377491)) (lf 70926889558125) (lf 12214255632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16912449552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094009387) (lf 122606686879756) (lf 4094009387) (lf 4094009387)) (node (lf 9076798002144061472918) (lf 1044956066809085964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872513900345131228)) (node (node (lf 9887652997286160605194) (lf 7084369465202851627036) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7852236821) (lf 1099000916034355242) (lf 7852236821) (lf 7852236821)) (node (lf 1990891) (lf 8560054953404329705510) (lf 1990891) (lf 1990891)) (lf 3522841)) (node (node (lf 48929945329673) (lf 117654187327528) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 1044957723190165586) (lf 4362575901) (lf 4362575901)) (node (lf 15772246187) (lf 8560262125584258891826) (lf 15772246187) (lf 15772246187)) (lf 3277149)) (node (node (lf 1826977) (lf 138551351017536) (lf 1826977) (lf 1826977)) (node (lf 13356277897) (lf 8707691939896383438856) (lf 13356277897) (lf 13356277897)) (lf 16577650871) (lf 837753097467133968))) (node (node (node (lf 10000343173) (lf 819738698689347608) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1004393986301149204) (lf 3154468903) (lf 3154468903)) (node (lf 67626072694859) (lf 8560054943508725055508) (lf 67626072694859) (lf 67626072694859)) (lf 2056431)) (node (node (lf 3422724115) (lf 85769423945756) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1004410481391730744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443547845) (lf 7305757421183091310630) (lf 16443547845) (lf 16443547845)) (lf 3326251)) (node (node (lf 101715631349897) (lf 864785693971841068) (lf 101715631349897) (lf 101715631349897)) (node (lf 139101174472861) (lf 828737101985054728) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449960527) (lf 8560199078488010473528) (lf 7449960527) (lf 7449960527)) (lf 3342697)) (node (node (lf 6509830161) (lf 14630649946) (lf 6509830161) (lf 6509830161)) (node (lf 1044953874094915720) (lf 9002983960264349253640) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 141303956283625) (lf 85768349646864))) (node (node (node (lf 13355835527) (lf 837753101091291160) (lf 13355835527) (lf 13355835527)) (node (lf 4362461201) (lf 1098983322371915796) (lf 4362461201) (lf 4362461201)) (node (lf 14832853149) (lf 7969822183543728963604) (lf 14832853149) (lf 14832853149)) (lf 8658034753)) (node (node (lf 1220629) (lf 11677319208) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 1044957721713770556) (lf 3825541145) (lf 3825541145)) (node (lf 15503777959) (lf 8707908129171172032550) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 14698127515) (lf 864786793483468846) (lf 14698127515) (lf 14698127515)) (node (lf 141300197728441) (lf 9002677715489687502856) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577896691) (lf 8560235109484052758588) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 88859811120685952419553314) (lf 136347495825504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906611397) (lf 828753594659684364) (lf 15906611397) (lf 15906611397)) (lf 8255266907) (lf 864785690750451728))) (node (node (node (lf 1138699) (lf 774704900767809564) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 1044957720237375526) (lf 3959873587) (lf 3959873587)) (node (lf 843877) (lf 8560181044298291658772) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 5838921751) (lf 102262098051112) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 1099000917779185732) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449976939) (lf 7969822200036403380274) (lf 7449976939) (lf 7449976939)) (lf 3244363)) (node (node (lf 121506572230805) (lf 963870382258569270) (lf 121506572230805) (lf 121506572230805)) (node (lf 178125514752004) (lf 8707628889501600137224) (lf 178125514752004) (lf 178125514752004)) (node (lf 138554908754148) (lf 9002983994349209714758) (lf 138554908754148) (lf 138554908754148)) (lf 10200834072)) (node (node (lf 57727112241161) (lf 1004396184519131144) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089988771729391762) (lf 846777889042399244) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 68727329366109) (lf 12482723856)))) (node (node (node (node (lf 1597573) (lf 7516979216) (lf 1597573) (lf 1597573)) (node (lf 59927477723179) (lf 122608163454988) (lf 59927477723179) (lf 59927477723179)) (node (lf 53332287348761) (lf 1099005860212703244) (lf 53332287348761) (lf 53332287348761)) (lf 9335178535360133824700)) (node (node (lf 5301739535) (lf 9150422815860589019164) (lf 5301739535) (lf 5301739535)) (node (lf 1387172460931514388) (lf 1004410480989077554) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 7315726437) (lf 7231925408891845099558) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 84628054144109948558278664) (lf 136347495694376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094009373) (lf 1044957723592818776) (lf 4094009373) (lf 4094009373)) (node (lf 13429788193594314408036) (lf 8707908135768241799218) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440993)) (node (node (lf 1826971) (lf 14362001486) (lf 1826971) (lf 1826971)) (node (lf 15638143175) (lf 7453331357280361742344) (lf 15638143175) (lf 15638143175)) (lf 70926621122665) (lf 981868287690473488))) (node (node (node (lf 1613957) (lf 963853888912687128) (lf 1613957) (lf 1613957)) (node (lf 855780147877691534) (lf 846758098034458644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 6936777493816350752788) (lf 121510733439179) (lf 121510733439179)) (lf 2023615)) (node (node (lf 5570256915) (lf 9298275991627431346204) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 972882535221231672) (lf 1515577) (lf 1515577)) (node (lf 7449944167) (lf 8707709970787567370278) (lf 7449944167) (lf 7449944167)) (lf 3391797)) (node (node (lf 7969822190145161576596) (lf 11543511084) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1135011022429847708) (lf 1062924286097981448) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 131407344877742) (lf 8707836081472738623544) (lf 131407344877742) (lf 131407344877742)) (lf 3309933)) (node (node (lf 12953329817) (lf 16643981408) (lf 12953329817) (lf 12953329817)) (node (lf 12175328513094792527882) (lf 8707908112678497615880) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 136905641238713) (lf 94560953106448))) (node (node (node (lf 1122313) (lf 10201186328) (lf 1122313) (lf 1122313)) (node (lf 3020234769) (lf 1004400584578973734) (lf 3020234769) (lf 3020234769)) (node (lf 794719) (lf 9002839851673342902292) (lf 794719) (lf 794719)) (lf 17249050817)) (node (node (lf 86321931657363) (lf 1116988373152940072) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023577) (lf 1004411581708681284) (lf 66524816023577) (lf 66524816023577)) (node (lf 62129454243881) (lf 7969822195638356869162) (lf 62129454243881) (lf 62129454243881)) (lf 3522881)) (node (node (lf 14698111115) (lf 136351119769646) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151776) (lf 6936723444023752441864) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577880243) (lf 8560280145480326545468) (lf 16577880243) (lf 16577880243)) (lf 3219847)) (node (node (lf 100617059360903) (lf 122605479125012) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 909818389160312844) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16980599003) (lf 1116987273641295888))) (node (node (node (lf 5033271307) (lf 864776894657396764) (lf 5033271307) (lf 5033271307)) (node (lf 133053122240658) (lf 1004400584847409194) (lf 133053122240658) (lf 133053122240658)) (node (lf 942183) (lf 8560262109091584475156) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 14429659287) (lf 963875879145439272) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393259) (lf 1004423676470984774) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449960523) (lf 8117414167024857743410) (lf 7449960523) (lf 7449960523)) (lf 3539279)) (node (node (lf 990879889489084564) (lf 12483166266) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1876165) (lf 7231925392399170682888) (lf 1876165) (lf 1876165)) (node (lf 8121147479) (lf 9003002018643323879512) (lf 8121147479) (lf 8121147479)) (lf 7516741672)) (node (node (lf 57728185999369) (lf 882810539452432392) (lf 57728185999369) (lf 57728185999369)) (node (lf 48934106587207) (lf 1098979471933243404) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658419772) (lf 12885426192))))) (node (node (node (node (node (lf 155653) (lf 1135012667535654928) (lf 155653) (lf 155653)) (node (lf 96218878664843) (lf 1004421473286946824) (lf 96218878664843) (lf 96218878664843)) (node (lf 103367511432038939215151174) (lf 1062957271447273484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139105067245757)) (node (node (lf 13624369291) (lf 1134992876326158364) (lf 13624369291) (lf 13624369291)) (node (lf 7852204083) (lf 1004411579963850794) (lf 7852204083) (lf 7852204083)) (node (lf 106994141370981130044981282) (lf 8707908119275567382548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 14429905047) (lf 639016) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1004421477716131914) (lf 1548349) (lf 1548349)) (node (lf 16846266603) (lf 8707746006181656166450) (lf 16846266603) (lf 16846266603)) (lf 3424599)) (node (node (lf 270359) (lf 102262098362426) (lf 270359) (lf 270359)) (node (lf 12027736546106338197510) (lf 7231952413996934955016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712130791) (lf 9003074085033454960744) (lf 16712130791) (lf 16712130791)) (lf 16643981347))) (node (node (node (lf 1089541) (lf 1135043453861691408) (lf 1089541) (lf 1089541)) (node (lf 59927477723149) (lf 122609640030220) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711884953) (lf 7305658332095684329492) (lf 16711884953) (lf 16711884953)) (lf 115457138689183988937637950)) (node (node (lf 95667109314694) (lf 119857237147676) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 1004423675128807474) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 7231952430489609371686) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 101715094462613) (lf 6862972516317008347180) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115557187741) (lf 1099000919389798492) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429788193594314358828) (lf 8560136028093227171896) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3162467)) (node (node (lf 8191210140627507527822) (lf 119853210615886) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613961) (lf 8707709954294892953608) (lf 1613961) (lf 1613961)) (lf 113643749955258445950812216) (lf 85764591550480))) (node (node (node (lf 4764803079) (lf 94568200896536) (lf 4764803079) (lf 4764803079)) (node (lf 3154485289) (lf 1004411578487455764) (lf 3154485289) (lf 3154485289)) (node (lf 53332555816989) (lf 8560090972305744085012) (lf 53332555816989) (lf 53332555816989)) (lf 2105473)) (node (node (lf 14161191059) (lf 963864884028997672) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 1099000916973879352) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040927463) (lf 8707745999584586399782) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 3959660571) (lf 1135001672419770412) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 6789068426640514777096) (lf 1581247) (lf 1581247)) (node (lf 13577380161132323242088) (lf 8560172059089269456956) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3482023)) (node (node (lf 1867948) (lf 981902372954128470) (lf 1867948) (lf 1867948)) (node (lf 1941707) (lf 828743699054886924) (lf 1941707) (lf 1941707)) (lf 9445854497302812360888) (lf 327696))) (node (node (node (lf 9740061023700435124228) (lf 136349643374616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362412049) (lf 1004406082137194534) (lf 4362412049) (lf 4362412049)) (node (lf 1827031) (lf 8117414150532183326740) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 83572884127876) (lf 100063074762792) (lf 83572884127876) (lf 83572884127876)) (node (lf 136902151184537) (lf 1004421477313478724) (lf 136902151184537) (lf 136902151184537)) (node (lf 13282160193960349040680) (lf 9002857878166480322602) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260741)) (node (node (lf 51129237020685) (lf 1135002771931398190) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 8560036922513145774088) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 8707755023276515573828) (lf 2007157) (lf 2007157)) (lf 3359103)) (node (node (lf 126456052375686) (lf 122610311200831) (lf 126456052375686) (lf 126456052375686)) (node (lf 12470512453668972421186) (lf 846770192460890124) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846119099) (lf 95665028186128)))) (node (node (node (node (lf 155655) (lf 786448) (lf 155655) (lf 155655)) (node (lf 1053944578930204810) (lf 1062972116733624328) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 9076798002144061571270) (lf 1044953867785797644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664527037)) (node (node (lf 80999653353768227677749252) (lf 7084333436405832597532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094107669) (lf 1004423674591936554) (lf 4094107669) (lf 4094107669)) (node (lf 1876163) (lf 7231889380094826070054) (lf 1876163) (lf 1876163)) (lf 3375385)) (node (node (lf 48929945346057) (lf 917544) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107771) (lf 1099000918181838922) (lf 8389107771) (lf 8389107771)) (node (lf 16040943787) (lf 9002902918560800620594) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 1319063) (lf 117660629778496) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 7969822176946659196936) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577880247) (lf 774702701744422928))) (node (node (node (lf 1409392645) (lf 702645112269930520) (lf 1409392645) (lf 1409392645)) (node (lf 15906349229) (lf 129757338238988) (lf 15906349229) (lf 15906349229)) (node (lf 51133398278171) (lf 8707610881700160389140) (lf 51133398278171) (lf 51133398278171)) (lf 2105567)) (node (node (lf 18143082815497) (lf 138548935098396) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669479) (lf 1099000916571226162) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443613413) (lf 8707691956389057855526) (lf 16443613413) (lf 16443613413)) (lf 3162411)) (node (node (lf 101715094446217) (lf 100067101294636) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021021) (lf 666607512983797768) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980484269) (lf 8560172056890246201400) (lf 16980484269) (lf 16980484269)) (lf 3211625)) (node (node (lf 2214797329) (lf 136353804124246) (lf 2214797329) (lf 2214797329)) (node (lf 1777801) (lf 9002893888271801679880) (lf 1777801) (lf 1777801)) (lf 136905775554793) (lf 837755296490422288))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (node (lf 4362461225) (lf 1004423673115541524) (lf 4362461225) (lf 4362461225)) (node (lf 1567320846287716380) (lf 7231952420594004721684) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 8658067521)) (node (node (lf 14161240211) (lf 819750793317302312) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 1004413780195098684) (lf 4362543145) (lf 4362543145)) (node (lf 16040911047) (lf 8707836071577133973542) (lf 16040911047) (lf 16040911047)) (lf 3506491)) (node (node (lf 10537361555) (lf 102266258800686) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 8117233999950018412552) (lf 1581121) (lf 1581121)) (node (lf 7986896979) (lf 8707755018878469062716) (lf 7986896979) (lf 7986896979)) (lf 3252619)) (node (node (lf 1368103) (lf 1117010363386036310) (lf 1368103) (lf 1368103)) (node (lf 1810629) (lf 1062930883167813644) (lf 1810629) (lf 1810629)) (lf 9445854496202495295672) (lf 136347495235600))) (node (node (node (lf 10268778631) (lf 9150566928849641881624) (lf 10268778631) (lf 10268778631)) (node (lf 11215908652483279650832) (lf 1004418176765280294) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 106390194929471084095537184) (lf 8560172037099036901396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3318163)) (node (node (lf 5838675991) (lf 12482723880) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475160) (lf 1062957277017636932) (lf 136351858475160) (lf 136351858475160)) (node (lf 16712016101) (lf 8560280135584721895466) (lf 16712016101) (lf 16712016101)) (lf 3260743)) (node (node (lf 85837127663781805736280084) (lf 9150449851752004452406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 6789167505832317108232) (lf 1728707) (lf 1728707)) (node (lf 1135043461982863588) (lf 9003056050843736145988) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506559)) (node (node (lf 7046766631) (lf 666607518017028104) (lf 7046766631) (lf 7046766631)) (node (lf 133605092909203) (lf 1044932977064558604) (lf 133605092909203) (lf 133605092909203)) (lf 70926889558109) (lf 963870381587218448)))) (node (node (node (node (lf 1106053) (lf 981902372551442448) (lf 1106053) (lf 1106053)) (node (lf 3020251149) (lf 122606955347980) (lf 3020251149) (lf 3020251149)) (node (lf 9076798001593970114710) (lf 1062970465587003404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131196)) (node (node (lf 9887652997285959254020) (lf 819740901605031964) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387141674337452052) (lf 1004403883919212594) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1990851) (lf 8707628905994274553894) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 48932092846101) (lf 117655261069352) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389140541) (lf 1062972121699680338) (lf 8389140541) (lf 8389140541)) (node (lf 9224444023324234301610) (lf 8707836078174203740210) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163)) (node (node (lf 1269911) (lf 963875879816708160) (lf 1269911) (lf 1269911)) (node (lf 1777863) (lf 9002839845076273135624) (lf 1777863) (lf 1777863)) (lf 2039929) (lf 864774695634010128))) (node (node (node (lf 1122437) (lf 837753097467265048) (lf 1122437) (lf 1122437)) (node (lf 25841409253391) (lf 1004396185324437524) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033349713947) (lf 8707628896098669903892) (lf 50033349713947) (lf 50033349713947)) (lf 2056415)) (node (node (lf 5570207763) (lf 1134992876326617116) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 1004411580903374904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2007269) (lf 7969840207837843128358) (lf 2007269) (lf 2007269)) (lf 3211569)) (node (node (lf 119309428007049) (lf 9150449846254446313516) (lf 119309428007049) (lf 119309428007049)) (node (lf 139100905906333) (lf 846751500762972168) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449731119) (lf 7969939296925250109496) (lf 7449731119) (lf 7449731119)) (lf 3506539)) (node (node (lf 6510092321) (lf 136354072559706) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 8560280116893024223240) (lf 1663051) (lf 1663051)) (lf 141303956283609) (lf 85769423388688))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (node (lf 7583834159) (lf 1099000914557960212) (lf 7583834159) (lf 7583834159)) (node (lf 16980353181) (lf 8117396136133673811988) (lf 16980353181) (lf 16980353181)) (lf 8657969249)) (node (node (lf 1677893651) (lf 963865983540641832) (lf 1677893651) (lf 1677893651)) (node (lf 8120639529) (lf 1062972120223285308) (lf 8120639529) (lf 8120639529)) (node (lf 9076870068535266164902) (lf 9003056034351061729318) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 12550627475) (lf 119858445107246) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118368) (lf 6272640657369000624136) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846332147) (lf 8560262131081817030716) (lf 16846332147) (lf 16846332147)) (lf 3506553)) (node (node (lf 88859811084653856798556166) (lf 138546787516512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129757137682628) (lf 846767993437601804) (lf 129757137682628) (lf 129757137682628)) (lf 8255135803) (lf 11543085072))) (node (node (node (lf 1006739467) (lf 783712100156768284) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319406406267060242) (lf 1062972118746890278) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 876645) (lf 9002920916466635718676) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 10268893331) (lf 1116994970222805032) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 1004413780866187334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255283307) (lf 9002839868166017318962) (lf 8255283307) (lf 8255283307)) (lf 3260747)) (node (node (lf 121506840682645) (lf 100063075106870) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221259480481796) (lf 9002776794681489833992) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 138555110105316) (lf 9003056051943247773766) (lf 138555110105316) (lf 138555110105316)) (lf 85764591607836)) (node (node (lf 3825541129) (lf 1004400582565707784) (lf 3825541129) (lf 3825541129)) (node (lf 1089990970752647314) (lf 972878680487821324) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 68727329366077) (lf 963872580610506768)))) (node (node (node (node (lf 1138823) (lf 136347495694352) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 107764957872140) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882073) (lf 1099008059235991564) (lf 66526426882073) (lf 66526426882073)) (lf 9445872510601273245884)) (node (node (lf 5301723147) (lf 9297996768450533867548) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 1004411580500721714) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 7453286337776762372134) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 84628054252200188107210772) (lf 138546787385384) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 1062972122102333528) (lf 8389107757) (lf 8389107757)) (node (lf 110016824881924623630630956) (lf 9003056040948131495986) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473761)) (node (node (lf 1237135) (lf 14630469710) (lf 1237135) (lf 1237135)) (node (lf 14564253833) (lf 7748479262460251439112) (lf 14564253833) (lf 14564253833)) (lf 66528306077785) (lf 83569326358544))) (node (node (node (lf 1105927) (lf 83569326489624) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 846758100181942292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 7231925398996240449556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1958111)) (node (node (lf 5570453523) (lf 783720896249823272) (lf 5570453523) (lf 5570453523)) (node (lf 4362543159) (lf 1004421476508172344) (lf 4362543159) (lf 4362543159)) (node (lf 7986815079) (lf 7305793449980110340134) (lf 7986815079) (lf 7986815079)) (lf 3424565)) (node (node (lf 7969822186296669536392) (lf 11543642156) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532543) (lf 1098953083653816328) (lf 532543) (lf 532543)) (node (lf 62129856946281) (lf 9002983986652628320312) (lf 62129856946281) (lf 62129856946281)) (lf 3342701)) (node (node (lf 319523) (lf 16912449632) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 9003056017858387312648) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 136905641107641) (lf 95660598951952))) (node (node (node (lf 22541666164743) (lf 117657945423896) (lf 22541666164743) (lf 22541666164743)) (node (lf 7583670313) (lf 860288695038050342) (lf 7583670313) (lf 7583670313)) (node (lf 778331) (lf 7231970434992514236436) (lf 778331) (lf 778331)) (lf 17249018049)) (node (node (lf 86321931657349) (lf 864791188308672552) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279021593) (lf 909834889686761540) (lf 66524279021593) (lf 66524279021593)) (node (lf 66527500754985) (lf 8560118005998136262698) (lf 66527500754985) (lf 66527500754985)) (lf 3547567)) (node (node (lf 14698373275) (lf 138550143057966) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 7231871349203642138632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846315731) (lf 8707854098070271393852) (lf 16846315731) (lf 16846315731)) (lf 3375485)) (node (node (lf 127005875364007) (lf 122606687084582) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 972868784883023884) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16980598971) (lf 1135001672419213328))) (node (node (node (lf 5033287691) (lf 10469310492) (lf 5033287691) (lf 5033287691)) (node (lf 133053390676114) (lf 1004403883382341674) (lf 133053390676114) (lf 133053390676114)) (node (lf 843843) (lf 8707836061681529323540) (lf 843843) (lf 843843)) (lf 3178765)) (node (node (lf 12282159251) (lf 105559559241768) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 1044957722384859206) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8255266891) (lf 8560136024794692288562) (lf 8255266891) (lf 8255266891)) (lf 3162451)) (node (node (lf 8117414157133615939732) (lf 138550948364346) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613957) (lf 8560090965708674318344) (lf 1613957) (lf 1613957)) (node (lf 8121147447) (lf 9003056061838852423768) (lf 8121147447) (lf 8121147447)) (lf 14362001443)) (node (node (lf 1400875) (lf 1004410478170505224) (lf 1400875) (lf 1400875)) (node (lf 65426915254355) (lf 882808885621522444) (lf 65426915254355) (lf 65426915254355)) (lf 114852675792889672658288700) (lf 963875879145439248))))) (node (node (node (node (node (lf 286725) (lf 117653516173328) (lf 286725) (lf 286725)) (node (lf 129204361732267) (lf 1004423672310235144) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215151126) (lf 1044943972181000204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719069)) (node (node (lf 13624500363) (lf 94568469331996) (lf 13624500363) (lf 13624500363)) (node (lf 4094058517) (lf 1004413778987139114) (lf 4094058517) (lf 4094058517)) (node (lf 1892581) (lf 9003056024455457079316) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 1253401) (lf 14362001448) (lf 1253401) (lf 1253401)) (node (lf 4362575931) (lf 1004423676739420234) (lf 4362575931) (lf 4362575931)) (node (lf 15906726091) (lf 9002893911361545863218) (lf 15906726091) (lf 15906726091)) (lf 3490135)) (node (node (lf 221207) (lf 1135009369001033786) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 7305739390291907379208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712130775) (lf 16912449571))) (node (node (node (lf 872488965) (lf 702645107438092312) (lf 872488965) (lf 872488965)) (node (lf 12684992683) (lf 122610042732556) (lf 12684992683) (lf 12684992683)) (node (lf 136354006220952) (lf 7453232284685629177876) (lf 136354006220952) (lf 136354006220952)) (lf 2105595)) (node (node (lf 9346855575561) (lf 10469769244) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 1044957721042681906) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906709733) (lf 7453313359374526644262) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 119307280507029) (lf 7084333445201925619756) (lf 119307280507029) (lf 119307280507029)) (node (lf 139101174472891) (lf 1062977070374420584) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980484331) (lf 8707709980683172020280) (lf 16980484331) (lf 16980484331)) (lf 3309923)) (node (node (lf 2214830105) (lf 119861129461846) (lf 2214830105) (lf 2214830105)) (node (lf 15638143173) (lf 9002857859474782650376) (lf 15638143173) (lf 15638143173)) (lf 113643491687329514818043960) (lf 774704900767711248))) (node (node (node (lf 4764917767) (lf 9150359763266782461976) (lf 4764917767) (lf 4764917767)) (node (lf 4362461229) (lf 1004413777510744084) (lf 4362461229) (lf 4362461229)) (node (lf 68725718605853) (lf 8707664924895688933396) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 12013723795) (lf 94565516541992) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 882810542942093372) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577798375) (lf 9002893904764476096550) (lf 16577798375) (lf 16577798375)) (lf 3522871)) (node (node (lf 6107144219) (lf 9298276000423524368428) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 6936642379230459625480) (lf 1564859) (lf 1564859)) (node (lf 1990771) (lf 8707746011679214305340) (lf 1990771) (lf 1990771)) (lf 3178869)) (node (node (lf 15302230148) (lf 9150566962934502342742) (lf 15302230148) (lf 15302230148)) (node (lf 14832722117) (lf 846758097832804364) (lf 14832722117) (lf 14832722117)) (lf 9445854497302812229816) (lf 117653515862032))) (node (node (node (lf 9740061028098481635332) (lf 138548666662936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583834153) (lf 1004410480183771174) (lf 7583834153) (lf 7583834153)) (node (lf 70925010313305) (lf 8560136008302017871892) (lf 70925010313305) (lf 70925010313305)) (lf 3252619)) (node (node (lf 85771907383428) (lf 1116992771199516712) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897432) (lf 1004423676336767044) (lf 105565532897432) (lf 105565532897432)) (node (lf 13282196222757368004648) (lf 8707746001783609655338) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3293509)) (node (node (lf 51131384569877) (lf 102266795671606) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 8707610875103090622472) (lf 1614019) (lf 1614019)) (node (lf 68727597867123) (lf 8707836088069808390212) (lf 68727597867123) (lf 68727597867123)) (lf 3383707)) (node (node (lf 1035927981531652230) (lf 127558314950719) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12470512451469747699730) (lf 972870983906312204) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2072701) (lf 1116988373152940048)))) (node (node (node (node (lf 155659) (lf 917520) (lf 155659) (lf 155659)) (node (lf 1053944579064422538) (lf 1099000913752653832) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8191327264458147414166) (lf 1062968266563715084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104664395965)) (node (node (lf 9887580933094851559428) (lf 95667980976156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852236857) (lf 1044957720505810986) (lf 7852236857) (lf 7852236857)) (node (lf 1925351) (lf 7305676356389798494246) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 18143619751945) (lf 16643981352) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570860077) (lf 1004421478253002834) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846250187) (lf 9002920932959310135346) (lf 16846250187) (lf 16846250187)) (lf 3539291)) (node (node (lf 1319055) (lf 119859653066816) (lf 1319055) (lf 1319055)) (node (lf 1630405) (lf 8117396129536604045320) (lf 1630405) (lf 1630405)) (lf 16577781975) (lf 783709901133381648))) (node (node (node (lf 4630618117) (lf 774702701744554008) (lf 4630618117) (lf 4630618117)) (node (lf 129754989961386) (lf 134155384815628) (lf 129754989961386) (lf 129754989961386)) (node (lf 67626206978123) (lf 9002758786880050085908) (lf 67626206978123) (lf 67626206978123)) (lf 2105535)) (node (node (lf 1140957193) (lf 963856089681149980) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 1004406083345154104) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906676933) (lf 9002839861568947552294) (lf 15906676933) (lf 15906676933)) (lf 3195179)) (node (node (lf 119307280490633) (lf 102266124582956) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557073053) (lf 747672307484426248) (lf 106115557073053) (lf 106115557073053)) (node (lf 7584211023) (lf 7969885253729721565240) (lf 7584211023) (lf 7584211023)) (lf 3260777)) (node (node (lf 4362346521) (lf 138552827412566) (lf 4362346521) (lf 4362346521)) (node (lf 1908873) (lf 8707773004689676255240) (lf 1908873) (lf 1908873)) (lf 136905775554777) (lf 864776894657298448))) (node (node (node (lf 13355786375) (lf 9150404799263056248856) (lf 13355786375) (lf 13355786375)) (node (lf 3154452497) (lf 1044957719029415956) (lf 3154452497) (lf 3154452497)) (node (lf 1567320846489067548) (lf 7305739396888977145876) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 8658034801)) (node (node (lf 14161436819) (lf 837765192095219752) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 1004418178241675324) (lf 4362543129) (lf 4362543129)) (node (lf 16040911015) (lf 9002983976757023670310) (lf 16040911015) (lf 16040911015)) (lf 3522875)) (node (node (lf 10537361547) (lf 105564793733166) (lf 10537361547) (lf 10537361547)) (node (lf 4362575929) (lf 8559955857719852957704) (lf 4362575929) (lf 4362575929)) (node (lf 8255332435) (lf 7748542341442337062972) (lf 8255332435) (lf 8255332435)) (lf 3375481)) (node (node (lf 30239724216359) (lf 1135024762163953750) (lf 30239724216359) (lf 30239724216359)) (node (lf 1941701) (lf 1098959680723648524) (lf 1941701) (lf 1941701)) (lf 8389615707) (lf 138546786926608))) (node (node (node (lf 10268778629) (lf 83570400690200) (lf 10268778629) (lf 10268778629)) (node (lf 11216124835161132335144) (lf 1004421475300212774) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12987084341976450695200) (lf 8707745989688981749780) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326211)) (node (node (lf 3691175955) (lf 963872580610506792) (lf 3691175955) (lf 3691175955)) (node (lf 136352328261784) (lf 1062972120760156228) (lf 136352328261784) (lf 136352328261784)) (node (lf 136355080093924) (lf 9003074050948594499626) (lf 136355080093924) (lf 136355080093924)) (lf 3293511)) (node (node (lf 85837127663781805736230924) (lf 12214730806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 7969759126551875895304) (lf 1613893) (lf 1613893)) (node (lf 138555110105330) (lf 9003074065242245660740) (lf 138555110105330) (lf 138555110105330)) (lf 3539327)) (node (node (lf 31338833174537) (lf 1004384089891045384) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970954113218) (lf 1062947375842476044) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 70926889492573) (lf 100062001020944)))) (node (node (node (node (lf 1138821) (lf 117655261069328) (lf 1138821) (lf 1138821)) (node (lf 7315234859) (lf 122607492284428) (lf 7315234859) (lf 7315234859)) (node (lf 1777753) (lf 1098999263142838284) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124)) (node (node (lf 9887652997286160605188) (lf 837755299040804892) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1387172460931514418) (lf 1004406082942500914) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1089999768121016514) (lf 9002776811174164250662) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391773)) (node (node (lf 48932092846089) (lf 1135024762163740712) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311917) (lf 1099000918718709842) (lf 68723839311917) (lf 68723839311917)) (node (lf 1941613) (lf 9002983983354093436978) (lf 1941613) (lf 1941613)) (lf 3375457)) (node (node (lf 1269903) (lf 963875880890449984) (lf 1269903) (lf 1269903)) (node (lf 1908935) (lf 7231970428395444469768) (lf 1908935) (lf 1908935)) (lf 66528440393833) (lf 10200743952))) (node (node (node (lf 1220741) (lf 864774695634141208) (lf 1220741) (lf 1220741)) (node (lf 96218744414351) (lf 1004400583371014164) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626072694811) (lf 9002776801278559600660) (lf 67626072694811) (lf 67626072694811)) (lf 2023663)) (node (node (lf 5570224147) (lf 1116978477548830748) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 1004413779926663224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876165) (lf 8117414160427787976742) (lf 1876165) (lf 1876165)) (lf 3162419)) (node (node (lf 6789122479188201341064) (lf 9298023798844391161900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864795044787617948) (lf 990866690986311688) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040943791) (lf 8117540271112959230008) (lf 16040943791) (lf 16040943791)) (lf 3178861)) (node (node (lf 10805813401) (lf 138553095848026) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 8707854069482969071624) (lf 58829979639883) (lf 58829979639883)) (lf 141303956283577) (lf 1116978477548142608))) (node (node (node (lf 13355901063) (lf 864774698855563288) (lf 13355901063) (lf 13355901063)) (node (lf 7583686673) (lf 1004396186532397094) (lf 7583686673) (lf 7583686673)) (node (lf 138553297944732) (lf 8560117993903508357140) (lf 138553297944732) (lf 138553297944732)) (lf 8657838145)) (node (node (lf 1946361877) (lf 95663954444328) (lf 1946361877) (lf 1946361877)) (node (lf 8120639513) (lf 1099000917242314812) (lf 8120639513) (lf 8120639513)) (node (lf 1908841) (lf 9003074048749571244070) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 14698111123) (lf 11677728814) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151800) (lf 6567788562548890320904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443662547) (lf 8707836083671761879100) (lf 16443662547) (lf 16443662547)) (lf 3539321)) (node (node (lf 88859811120682653817520134) (lf 1135043453861691504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 882796790993436684) (lf 61028197556295) (lf 61028197556295)) (lf 16980599027) (lf 963864884028997648))) (node (node (node (lf 1812045835) (lf 819740897712603164) (lf 1812045835) (lf 1812045835)) (node (lf 102266796662930) (lf 1098983323579875366) (lf 102266796662930) (lf 102266796662930)) (node (lf 827459) (lf 8560235087493820203028) (lf 827459) (lf 827459)) (lf 3260681)) (node (node (lf 10268893319) (lf 1135009369000722472) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 1004418178912763974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742795) (lf 7231970451485188653106) (lf 7315742795) (lf 7315742795)) (lf 3293515)) (node (node (lf 121508719730837) (lf 1135007169977909302) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 6789203534629336137736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121147507) (lf 9003056054142271029322) (lf 8121147507) (lf 8121147507)) (lf 327715)) (node (node (lf 7046897705) (lf 1004403881100640264) (lf 7046897705) (lf 7046897705)) (node (lf 8929206034056095482002) (lf 1044936275599491084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727329235005) (lf 102261024309264)))) (node (node (node (node (lf 1204359) (lf 138546787385360) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 122608700391436) (lf 4094009357) (lf 4094009357)) (node (lf 66526963769369) (lf 6789149498030877360148) (lf 66526963769369) (lf 66526963769369)) (lf 1056887)) (node (node (lf 5301723143) (lf 864776897878818844) (lf 5301723143) (lf 5301723143)) (node (lf 31339772796967) (lf 1004413779524010034) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258181) (lf 8560090982201348735014) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 84628054252196339615170568) (lf 136347495825448) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389107741) (lf 1099000919121363032) (lf 8389107741) (lf 8389107741)) (node (lf 13429734148749317144620) (lf 9003074055346641010738) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490145)) (node (node (lf 1564823) (lf 786510) (lf 1564823) (lf 1564823)) (node (lf 15637995657) (lf 7969840191345168711688) (lf 15637995657) (lf 15637995657)) (lf 66528306077753) (lf 83570400100368))) (node (node (node (lf 1006706695) (lf 83570400231448) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 1004406080929234964) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 7453286327881157722132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1958079)) (node (node (lf 10134659219) (lf 837764092583575592) (lf 10134659219) (lf 10134659219)) (node (lf 3825655849) (lf 1004423675531460664) (lf 3825655849) (lf 3825655849)) (node (lf 7047274567) (lf 7748515307749944885286) (lf 7047274567) (lf 7047274567)) (lf 3506485)) (node (node (lf 7969822190145161576584) (lf 136350985551916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516155) (lf 6124985639985762959368) (lf 516155) (lf 516155)) (node (lf 70926084186217) (lf 8707908139066776682552) (lf 70926084186217) (lf 70926084186217)) (lf 3285391)) (node (node (lf 352291) (lf 16643981424) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 9003074032256896827400) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 141303956185273) (lf 100059182333968))) (node (node (node (lf 22541666230281) (lf 119856968712216) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362444817) (lf 1004403883113906214) (lf 4362444817) (lf 4362444817)) (node (lf 778327) (lf 7305757411287486660628) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 702645114753925252) (lf 12214255656) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288719513) (lf 1004413780731969604) (lf 106115288719513) (lf 106115288719513)) (node (lf 66528037642281) (lf 8707691958588081111082) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 1286173) (lf 963865985285799982) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 7453232278088559411208) (lf 565315) (lf 565315)) (node (lf 16846315699) (lf 8707908141265799938108) (lf 16846315699) (lf 16846315699)) (lf 3391869)) (node (node (lf 100067236438150) (lf 122608834625599) (lf 100067236438150) (lf 100067236438150)) (node (lf 1728595) (lf 1044926379994693644) (lf 1728595) (lf 1728595)) (lf 16846315739) (lf 11677319184))) (node (node (node (lf 5033517067) (lf 963856087935942684) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322962) (lf 1004406082405629994) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 843811) (lf 9002983966861419020308) (lf 843811) (lf 843811)) (lf 3195149)) (node (node (lf 14429642899) (lf 105560632983592) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 1062972120894373958) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 8707709977384637136946) (lf 7181262891) (lf 7181262891)) (lf 3227987)) (node (node (lf 990895282853224602) (lf 963872581281824826) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630279) (lf 8707664918298619166728) (lf 1630279) (lf 1630279)) (node (lf 7986798679) (lf 9003074076237361938520) (lf 7986798679) (lf 7986798679)) (lf 14362001475)) (node (node (lf 90068884478223274941366282) (lf 1004411577682149384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106587159) (lf 1044938474622779404) (lf 48934106587159) (lf 48934106587159)) (lf 114852675792889672121417788) (lf 105559559241744))))))
set_option maxRecDepth 524288 in
private def p22799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104a208c46508210ad61a482b49b270d1c6c9438d86d20e321fac36d07e91036232840c881f11942074357868a0d5a1acc34506b10d561a28354887b118c21e443f88c610fa720c3691c8138fe2118e3e9c3f0db470f4e5d896a05026f5c1b91bd536c62328db09b830d246e04e5b823a1a3e38d84cf8ea61a3a11fc1df03ca133c11f4e599b2a079426583b29caf1a540b64e558476028c0384e538062374a728c4a909de393e248856c8e0f1c8438346c58ea61b12726c20305f9392e0a881789c93058c59d41e183be078400a84870391391e373874a9c8b06e41ad4e4383760d6a028c0510142078a2e6c04d0b99390602c84d30719028605180a10045200612d825d10010fce1b683f29c7f03ec2c7469d83561c8c0b686dd0d3938f671e87bb04c21f2a71ec25f04d6231a238c45b08e132d66148cb502c62f72158c34901f20ac271dc71b0ea31d4c3a84e3797462ce40b18b4e966f38dc59b816702d22cb259bcb4d02c62cda71cc4cb09dd38de5a38b3502ca2e8271ac04d006601c2719c4b7038d0fce2b083f29c63053c0bc458f88ca163c1c4841287e7033c1f94e2f86d6144c24b4301868e0c02716c18b032a04da715c035009a01c2359c4f900f212140ff87290da21aca714c193034204da713c0c507e9389600f80709c4711942134e21809a079270fc46308ca0fba70ec4d1099e190a70dc5dd0601086e27c81bf0436199a70cc36d07e5385e25f804509ce019c33cc7310e2a19e270ac4cb03c10c0e1a383029c270d1c2ee83029c2305440bf4e0f8a26021c1064e0d8c8e15a42fe424186960902705c34503720d52704c4b503952f965f48be5042e30025f4c22104262fa2671c21f19c5381e24f84e69c0b02bc3de87c304aa1f2a701c23d0a6f14e429b8496840306fc03c820086f308741bc4e01871a0eca1bbc49f06ed37fe01b80de9bfb07e40f58bde9bf72d9c0f68bba86eb00bc1ba4df98316065409c4df7868e15542ac82fe86f3128c27c835f037e01e401782011b720de2373c7150dcd37d625b803b039137ce25a856c9be3183c2b74def8dd21a2e368868a838f00ec0e34d9589a636526f6c65b0c3137ae1998de98cb60d6a6f3c64d06a137961af837589460dd2380c4a10e01378e69a86590c85377e1b48465071916c62d885bf0c85377603f81fe8d6f1d6435b4141806e072209ec13d031a05026ecc0cf07ed0a961a082a49bab00ac1ba80630cc319843704dc58956071a6e1c02b06e936f61b48053071936ee1538d949b5b1c6469ec7610d2d34d62ec85d7092d33ce285853a86bb0d1432e82e106b9314e1a2835c8e7312a42dd84ee8e3f1c8438f46ad81f206ec16f813e8ce717540a582f483071584067827a830306040c581828ccf12146ee85228ccb130c02483868cc31d6c339443b887612ac69c45cd80b20eca21dcdd5171a12dc6958661087634c41b18499096234ec1ba86e30cce1ce427b85410a3e088c5fa45c98b9a18a42e446618056371221dc43b06be371221dcdc50d5a123424483bf087612d467986e30cce1c443308c53078a10a469b8d3d1a7617cc226816517e91986214843b1a6e12d469e86ad19e61b8c33387110dc2199433986df0cc21bf46d68dbb0162376406283e91a6936ee6ea8b8d096a34f424684b1006e34ec01185f3007a1134033815f020e037a6d6cdd503f22e3221dc4b51a7a33cc36f86610dfa36ec214843b1b5a34d4629854907d202c4229803701cd36ee356848d09120efa679c49906e91ab624c84b71a560dc46dd86df0cc21c9435684b71a560d7c5fa808719b636f40df8073004212d469e84f91bbe370c6794de18be6148a6efc48b04020bc413e4ddd8e6e1d643924ddb8a82147a6ecc5490a9634d40678cf29baf13dc28f4dd5896a34f42588d3b1b9a150425b8d2b096234ec24c8bf5042200bc6e986e30cce1ce4290851f0bea13e4691822719b5374e1af83789ba317d42904dcf8a8213926e6c0350385372e1ba85231b931b8c6e3c74d0e71371625b8d2a9b7336e43564dc384e2070424c848d090e2aec2a58485097e13046978ca900b20e340f28dc18b26041415a4dbf89160be413e4dbd843a36ee2588d3a8de31bc46dcc7590dbd36de0578b8c9b6b059404a437186be0dc26d9c4a500620de26d8c593020a10426d7c1ab031211b434f87670e2d36b6214843b1a6a0d942a480b507d11a2639f86889b5716b42d986429b53059404b4da78bb610f2074c4ab0389038e074801901c5369626582ab0a4b01540f245218a4a11d42904da389ee148a6cec0c1017e0692353cd9d0d4d18761a5823e8c37186c313861c9b4312ac25a8d6c8ddf1c543774d9f8eb21bc2375c6610dd536763ac872a8e5b1d6435647018bea148a334c6690e011bde332872c8d531d6c354423b869608ea336c66d0ded366e3ac86a69b331304273410381fe040c01140fd820203f40114d9781ee03d4011435b868a0d6a6cac05903c9364e19281b906b515d6061827a8adf15d4245856e92db25b416882bd059a239a4b6cd9312da0afc4804d9385860b5446e484b9b26365416b82c3109536566c9896d058221626c9c2d1057a0b3c4274ce3844608546714d919022203420c88089b1f030c6c6c55904f5362e0c7819702fd3626317862d00a201540d2437386be0dca6c3c1b506a1) (ReplayFast.packedGroup 6 0x2bc03242eb820e0baa787c015003e0392317c349068a18ba786c0450222019a785c07901213c261a3834b1e0f144c043820e9e0b1c1c3934f0389f21212780c41f13891bb633486ec9dff106c4e84efd86920d141734efb80f6025277cc691023908261a3834b04113bde24d8dda9deb156413c4ef38e6e1472778c07901293bbe2f385729ddb0bcc27c82009dd71b9c6e94ee58c1615ba175c59505d5389e23c84e294ef12fc7034a5d8aa202f41f34a59818a0392317c62f05d118ee2ab8e268c5f18bc1a4863b068a17142e1813105cd28c67728a590c5e0d2431d83451dd629dc1458285146229740a082e705d213b409885c29dd73b9452c819f03220d241a28e5d096a28c40e48283006a297417382e90b7a04e2774c0351dcf12d40e44ee5868e0d2413c827709163b8e00c81c88e5310743944ee1862a0cf276fc18f032e05e22afc3ed0829156e2af855a854715f413982c3054517fe2e885fe9dbb03ec09c4ebd8886173c32581ab1cf60c7c75e4edb83760d5276cc0430056019c76bc66106e53b5607686511da706c408e84cf0e3611c2768c1450ba20bd26d4c64b08860eea6c4c32f06b51d0e3158d8904810c86190831112611ca6076857b080d1b2e36587288e3b112448846019b521802311c71b0e3a1d443a185a90c461512767c41d13511c7e2bd870f0eaa1c7c3838471030a101a766c105082939be0d88e6e9b5f173c6d74e4783620482387c57b0b4905360a681788193033406481a48d9f06bc18a864d059e0d42339c5cf0cae052c21c870f0e161b6c367875d0dba19cc14285fc8b0312946e98e470ad503ce07985809d47005c0e546999d46374a0b5c5590ae102ae05181db048102a60a2833f035202ac0b580a9015e1a5634b84cf023102ae34c8695099e19bc05581189d97010c0eb469b8d3605b2764c3291c213b1e13986729d8b300c0578ba69d87030c13b4ec1820a104a75fc0fb08253af66d485fc8d8f1b1c3124daf8c9636ba75dc0a1048116062c082a49d730a143394eb79d6e26fa37dc69f0df53ade134890e8d371a6c3664eb58262038a759c49f1ba5117e224845e9d6309c415a4eaf84c624fa284c3230a113ab66e98eab81223aa634386e89d4f1ba46e94ea58cd61ac2751c4e71d431bdc3704e9f844e187274ecda908d93a6e25485709d3303e409d4e978912124c2b84e95896a0712749c0351cef12c40e5470d8e1a1c62284ce7704060d6c0c5818f0a113a4602680229d1f05340a780229d1b18a431886189d171a1c39e4e898a6a0f6a2adc55b0c853a1e0dc8e109d0b00dc7044e83806e072a740c36b07a939fe31582408db31b6438f84709cfb154c2b84e138406399c0cb8e129cf7112432583ba9cf3196c7214e778406189c3158303032e399a284ce670c660c0a104c509041139d639f86d49ce71b443934e718e0a1022737c4710d1e0482736c19d026d39ae07e82b69cd303e415a4e6784061872732c18f033a04e2731c0f9056d398602681e29cbf078c15c4daf9b5e0eea726c4cb03c5380e25881c49bcf00d40e44de18cbe1b7a6eec0351001375634886d89b970c8c13e4dc3833a04fa6d7c5ff1b531cfc38c4d878dce1a825f4c037100312ac0e4476f8cd61a823b6c4a709dd1dae0c487268ed300740384767894e38e229cc2410a7213ba3b2c0cf0ac209f23b0c015003e039a359c1bf0d651d7e22d8dae8eb70d7c6e547598696380a3a9c35f1ba91d3610f8be88e9300b46d4474589423782390c3471c991c5612c880086ef00ac1bb433d867a379a37cc35f1b8511be27f8ddc83ff06fc0ff43bb88b611ba1c3c361070d075e0de81d683a706f40e941d5837a07520ecc1bd03b10d061b183ba85470d0415142a186820a8213ac1c104e91b7619e8d8686a30cf41a8445d80620dca1f3c36507cd0e161b0838487cb0d941f2443988ba10e21edc46107b51a7e36e869e8db71b7436d46cf8dba1b3a363c6dd0d8d1a4e36e869283131c840c4469b8e421a6a368c7210df11a46390869080271b4400946878da21a1a33dc6d10cf519ae38a866a8d0b1c5434247438e8a1d0a35ec7530d791c163a987048e7f1d843af470d8ec21c32365c7610d951aee3b086ba8d4b1d9c352466f8ece19ba385c7670e151c0e3b387028d931d9c36446c18ece1b0239ac73f0e911c4e39f87128e231d3438846f38e9a1bca340c74d0d011ad63ad86b4890b1d64242465f8eb2197a37ec7590df918963b786248e531da431247278eda1892392c76b0c491a963b286248a031cd428044858e4a1212351c72909091a86393848483131a8c0c4469f8d4a062234bc6a1031119be34f8188802719bc009466b8cd6004a331c6630025197e32f801288bf06ac22d846f0e321d8434b814502da1d7c2e885fd0e2e1d9c364828b05eb0cfc17a42f7867e0bda202c45f0809101e22f84068813117c20443dd88c20f721dcc36307710ef61b183bc87d30d941f4446d88b611b2235c45b08d5369e2318da69c370d1c70d4e2786da389a6ddc4d31b7537662b08dd89b670d7c6d94673867e19ca332c3610cc9368625b8da0877f00dc0e1423d869608f2121c34b04850dae1b583be85670d2415942b786920ada15cc34905710fbe1b683ee85ff0d1c17f42fd868e0bf21fbc36d07ed0fc61b683f0882b119420a441388ca)) (q (ReplayFast.packedGroup 6 0x26dc22289bc8feb244c547863d0346064c0cd87f5149e0f14593821d122a2c844ca89c502fe2504197861d139217cc72e8b289393264c4e0825512b925067428b290be625024e2c7f5149e00dc23180e700420dac24481c8932b1fd452783c5122a18d431689819cba184a4b9c4a30eb524561c087f5149e0f145938913151e087427c8365122a05dc4b985e70c1e2ca425083c70a462bac4bfc73b0dce0dd24b9c46308ad245659389130c6a066c5698303122a244c547821d00f213e42318457078e057c06d8aeb005e02547768687154e1cf413e87010ab22ca248ac9130c6a18b430a822f1d09244e2318087810e144c1b548fb818623162ac827c8433086443fcf6715a51fd605a802d0fea2c9c1e483cb15d62c840b280d90d121b941b947f58fea2154433c3c115d5215601680b506ca1b1c1ba48498c1e115a3fac16507862c82293c4630807179c22b43fd880610041ec83d70ed50e061fe8b1b0a4e2c241c0839515f9149e1e1852687030a8c3fa8b1310922bac515852707020f44593438180f600bc1b284a309ee374c36f86e71b3e3d141de838107c21dcc3504849879a149a3face1f08ca3dcc527855716520fcc29ac28b154d0ff643385d50fea0a8c46285cf10ce159423185270bce115c22089e70c7a068c2328193033611641fd83fd15fa3904430885b0c9621540bc83050bfa1d7435285350482212242ac639082e18b443f85cb118a219c23185270fea179c22b817710aa2b4a462c46310bd215615d85650c6a066c4308e75061a215442882e11b1e0c02433c417118920ee7b98b128feb149c4338a4f10762c9c1e183cd161228ac57584f7005a128c6e986e90dc61a1c6e38da30a36098c3fa409f879a2baa04ec09d013e197a433c86711f6149a43fc2a308ca109c43f8b1a91f7115407148c5854618b431c8b1b0b8621fe432841910c120ee1e885278a4e2c8423188610886217a415c19303363d9c0bd452790ce149c5908193033605ec40348199c462c6a403c463100d205623284631edd149e07185270c6a18b419a8f671d0a184a293c193033605fc293477181860392293c0e30c6a18b430b861915a62c8423281930336118c527817d02ce0a1c4158771154e3764589852d0a4e10ac7048b09002e0daa403c85f10c2111441447ed851a0a045278f77154d1dfe15b82788d9710942b742a38546119442e86cb0efe2bac1e686cb88c611944d389a90326066c590844511461b2c584842b16263dcc0bd46cb9642119423189a71352111445187ed0d9618d4316819303360f140bd817f0c26037419a8e088eff1dfc1e18b088eff11943bf862d032626ac1e88b2714560dd401786e90d0e1fd41358c5313191fd61118f488fdb119423187d78886269a365c465135d1b1e6f780d88bab3dd458942a3907611943eb82a30baa265c40b846504ca24522eac465139218b40c982e506b60c8c6c489cd060a0cc44c088af0ca2117c4e742a393ce18b40c986cb0baa0d6c1918d89060a0cc4363826913ce1b2c2ea81930c5a0d6c1918d89060a0cc4363825105ca0b7c32a82a28d8f195423288ef10fe117c48b45d588ca175436382670f8d1b1e23287fd0bab09a413588fa854718f40d1846508b2118c40388150fc21fb440c852f0482399c2be81cd0fea0a8c2ea86c68d971194365899504ce244a365c465134614bc23189c50c5a064c22c82df05ca0d6c191897313960c144bf857d0c9e17543658ec68faf11944d58465118a1f5c12e87c68faf11943eb88c584d2098c462486980861d4a41dc46510d2119441d82690f3139d60da86570b9e110c18a8ee11cea17f27bec23303a93d8e7918f629ef7119423185470a9228947b8c0c507ed3d8e5088f63145e0a4c7be4f63942228ac7bd85950062127c6e986e10dee3dc47b14f7b9ef63df67b58a1a9ef7284425685710ab23de61438a169ee711942318f729eef030c6ff4f758aae387a7b9c0c507e13dc60fc8f6d13d53dbe1b68dd89edb12c46f34f6b845a380a798c4e51e6201927b4ca211c82284a7b3c22d1ecb12c47414f63893e119453b8a211c8236645094f61915a3d7e22188a48bcb17940ae83029ebb13dc7adc4a31b913d660dd82e518a53d5e71d85a49eab3a842724f538b4607c42734dcf83f2373a7a8c04903a93d3e2658f429e9b12041f446838d121a0a713c3e7001a0e1a28ece270a393d2e0578f4980f602427a2c07b1e893d1e25f804507093d1627b8340840313e410e82009e870a9c0f24f418bba185279fc4c11d95198e35486629e7b0a9c13d4ecd8b263b32369c66f0da53cee2de8df09e7302f42a883e89e6f182c25685729e6b01cc1074f338226019a798c25703a93cb627c8522930716f42b847578db61d5a44ec983130e111444e4f2983d23ca23a5cf2d0e953cbe27c851e9b93374c6e4851e9e5b1b9c6d94f2b80863c6277ac34706923bd2761c34706923b0a794c233069e09b2137c23304dd3c9e27c87449e4b01ec21583bc93d327a40158027143927a64fd802f13d13c8e25881409e431504111851e9e2f12fc2724eed9dda1ac43428ef094633c5c5184f1f8be6368a78ec557092d3c6e3308dd29e1301e403d8a811e122b7278cc02b1ba619840324db99b72374a775ceeb0e613c5e1a4834b03c13c561358257129d3c4e02280669e23) (q (ReplayFast.packedGroup 6 0x2a9c0a08287149d04865608121154e0a0c140887f149d048603e816b020e064c0cd85590ae63cdc3068ad302fe1fb204fc09f02d601f42328107084e16f45608219149e04441d68a08821701242618384813f374c03e8f75162605ac2328b1b013e26a41fd8afd0216293c08983991411042e04f846502d62c6c03e8f75162626a41fd86e50e261ba4343810701c6057c08585e7089e1154590410b80fa05ac08380e308ca2bf47208a7308c626c47ba8b130c7a068c4de810b164210ac5848913151e090c11989568217057c0bb853514562b4c584807b063a025204fcb1b0dbe01f47ba8b1302d6279c316846508b218e4231841b083e266c3be89a7135a172c04f89af08862c84090810b0432293a085c1b106ca02d4085809d0d3e1c8c6d4409f857605ac20d846508c6269c3be899b036201f47ba8b1306ca279c22c809f013a0864527810b01ae228c11583050c1e0ccc590898d085a119c36983508457064c0cd845502f9086672e807c813f01f47ba8b1302d6041c05880b50fea293a03ecb2900fa2bac04f83a9095e08641e08b08843308641e68b2084330d9c232846308560e04589409f813e2c2403e8866813f282403e8aeb013e2c841d0816b163612bc089842b0455027e03e809e838f119423183f11c3e007c2488dde80fb01f40178a2a82970d6c177407d965212940b5862d0c72374c36f86e50dfa1cd40e383930a92086405a83e70af215ac14880d705262b4c0a5857f00fa105c20d85c3137515fe2f58f6b164d052e5948b21088617cc453882b164d01f62e7816b1ba61b7c37e83e701da1ba4343835f13ce116422081210a6a2c24515807d00f6267c3c0808f076e027432f8485035a1a5c1c1857f1ce1048621a814b1612244c1e58a8f164e0de4515407d836211b438d8717099e1c2c3378121087201f4053808e8af305ac59483930a9212946e986df0dfa086405a83e7020e175229ac91307962a3c5938a2b046b087477842198432293c59483930a92071c2528dd30dca1c4c36f86fd1b361bac0b5810705ae15a429a8b21085610b45848913151e08d437f844e846b05ac20f8ed508ca05ac20f86510362279c22c83e7001a02dc08e868d0d2219bc3aa85a90af215f41c38afd1c8229cc11a81d88a6b2ca40b581070a6a05dc5698289154e030c3fac03701c914d60b5810701c508665278b29072615240e384a51ba61b9439a86e90d0e05ac083856b04322c8429a8b270bea2b4c0bb80e28dff057c071421988c610ac22385f316122c9c489850706d62a3c5158073043202521c9cb2908ca118c1c941c79652119423181c707270e4c58946f38e0a1a5a257c16b0c5a119431c84631636170c2578eff138d12be2328463083a3c021c9c36d070337645538f730725071e59484a51ba61b9439a86df0dfa05ac083854907ca0fa405a81c7095e0e042b585d58b2a107440c44af82d6041c316863905761714257841b103112be23189b0870305ac23189b101da06c420d864b1cb611b20e3cb29094a374c36f86fd0a920fa405a80bb001e05ac1f280ed0dca1cd43748687020e279c31684590c72118c4d8899d095e06c420d8e230b2a17142b582bb08920474346866f1456026c047416b8fea2c240b584f7038e2bac1c08b210baa2c4c21586f310762ca42a483e9001e00141de86f11bc91bce27b86ff0cd21bcc37283bd0006379241dc83b11633974527483b838e2bac1c08b210baa2c4c3fa8b0902d613dc0188de50dbe367c7928a2a8bab0e04590816b038e2bac232846306da37645538f73149e00c40598de50dd21a2c06c81651455013e0278dde87270a2c527438188c60e0422b815f038e2bac515802f0fea2c2403d816b08ca3794374868b0d0e02541128ad302ee293c42a80d9162602c41f84381838e2bac515802f0fea2c240b584a309ee179c6f286e31b8e088c291422b9076293a0e3c3cd04562c4c0e38b2902d6145c3fa8b090c6a18b42318b210c2610ac151c5f3136d08ae2318465038e2ca47b98a4f06ce08aa0e3c5d5038e0e8458d41c787020a8c0d08193082e0fec57e83931cba04e20b5ca2b164e1fd45848381038e12b41e88b21079e2bac0178f75162610ac4588f7516260dcc36f84250dfa05ac79c8aa69163118c4d88381054618b431c8b1b083226d42e582e51366202c135898e913b064c0cd846301a605940bd842b1149071e59381c70a6b0f4459044af88c626c431686391636170c20c89b48457376429a41c796521fd4584807b164e227454784af038e08ac5278165012a1a1c37489c4845712bc0e387f516122ca403d8463079e2bac2528dd30dd21a1c04a816915a608ac7b98b13085624e2257c02f079e2baa0e3c2111652119423181c7095e2c4c06283f709163a0a257c7f5161210ac23189b304c6202a0e3c211149e22c457584af038d22c60b2828b1b662a9c37488150d162c4c05a80d8913b1fd45848b29113a085459387f51612250437189c51ece293a44ec1fd08822ca431a862d0326066c2318ad3060605fc30b81690bee227445882f308562a9c40a8b12938b2c9c6d98aeb052612dc569803b132b08b40e5494189fe01ec34086f31e4a2c4c7b98a4f005a36d248ac21d1e4d1fd623284630fea2c4c48a836b00420fc248ac7f51626124c70f47f58fea28aa456c463115a) (ReplayFast.packedGroup 6 0x12740178dd30dbe367c03d8193033605ec20b832d077a13dc52884fd09f6120c24083b906821bac1b183d9011602e41c38045075a27ba05cc49d005e374c36f83830172197a045ca4d0326066c0bd8463114a022c19940b981e212740178dd30dca1c4c39a89db08ca11642318a4906da376451b80b902c215ec2b585f70545058620387090e0a1a7c392816108d2112a196c341093a00bc6e986e50e6a1b7c375836313b6119422c8463085610bc524836d1bb228dc0e0854b065a165c2cd848509f60edc393870707261014203804707090e4e23289a3088a22821a0c465098212fc5198e4114890cb62a5856b0be617dc52882a39ed628fa05bca55149a01f43168639016d042e52a807d0c5a18e41d080b79496170c2ce8431137611144554011870212bc00880b7074218b431c85c30c6a18b423189b51376110c4e183cf0c2502de2578381002202dc7b983a108ca118c0858691163d042e03e86350c5a118c2ce8b0f08560f3c30982a3163902de03e8b0d021602dc2cf859d156e2c14140c1311c45042e31686390742170a05bc0b707422c1205bcf73160611941c78af5014f0fec4d64011895e0e0403e810b1ee600441af849f005e02dc0538b03161a15246e986df017612140df8a870af20f5205dc465098212fc5358e4115e9029e017807d093e0d7c7b9846508b201ec1c989e3162e02ec1bb80a70dbe1ba437086eb1b36367c33d86870dee0ef41a080ad085e07e41408af71c8229b426080431e7e075476c84e709ca15f429880eb0b360cb2140c4bf008a0f5c1408386872700bc79286f11ba502ee7b98392816f12bc1c0810b002201f47b980b7160601ec27b8b1501760e4e1d68a0281773dcc05780ba8503139c03385970b363c1439440bb805e127c6e986e90d0e023c0b48f67159d029e017849f1ba61ba434380a6816f1204257838102160044017807d093e11646e986df0dd21bac37e868705022784586866914020e4c1f4800f016e02ec1f18533015a0f6c053c0a70d450f6e37d83da815b00bc0b080ad011d0f8e7a3866c87272784017849f1ba61b8437b86df1b361bac23c846508b2174c21683931e8e2bd47208a6b008607cc79f81d51db2139c78c84e50afa14c4075859b014e02b43b543938ba600bc24f8dd30dbe1bf437586e909060d7c34983e307ca027403c83928d2717b4336c39515e90f9623283e307ca004c57a80431c8229aa334c3ad02150e4e29983d50a2e0e4a312c6930c4917b624084791c4d0f961f183830cbd0a061c084f709fe0a04595857915250a061c084af02160044240802f00fa127c6e986df0dfa10ac1f283e901e201ec14086e10dee1b9439a86e90d0e11e420b862d0c72118c334856b09ce17dc2f6866d0dea171415d885f13620a540d88ef90d7d1bd623189d110da11241698e6f0da7017c047466d884a26d2334c4ff09ee01f42cf866902622b0c2bc8a7c8cd3120421583e90162064c0cd8dff02fe3d9c1ea40119ee601f456f8af315c612742a4870b0da610ac1b18f250dea19b433486a100220fa2385c465098212fc37fca671c822b6a369c4f709fe2bbc2bc8a82821712bc1c0807d0c5a18e42e1810b15be2bcc572859d086210ac7b98ae28863118c4da432d886210bc3b5410b8c720e0431685c3095e01f424f802f1ba61b8c6e3810b065a167c2ce8b05157a1b4c37f8a0503e6010c502807d093e02bc78c46ff8066070c7b682111e3e2c72369c46514de390437f46a3812217ae10883be8bab11945378e4115f1042e03e810b098212fc346410b80fa2c7c017849f1ba61b7c6cf8b0d0baa1b8437b86e90cf61bac1af86390c5a170c2328463065a168c56286a30bd61244369836d1bb20dfc55681c1090a042c53c86ff876604b471a410b86fe118c332810b083210741db886b025a0eca369cd9b00fa1a345808ddf073200f450781f31e611a8e58f846508c61a4658b842b136210644d3468d88ca29e47208b00865b0cb45868f7308c62c5c21589b48bd711942318f708bab119423184810a8e3c947b88b16865b00bc24f86350c5a118c6e986e50e6a3dcc4da89bb088611142b589c31156151c2a585490c2e0cb41158aa0895f0e04257802f004e2b9c2bfc3a5140d12be5928f731622152403e8535093a2c1c03d83630c5a119431c84630afe0f5459184f70742170c58c859d135a26d43c283e307f61a8c25780128aff15fc1e78ae68aff17547b98b110a9214d424e8b0706c6374c36f848509fe15fa2eac1bf0aff2a342bcc4b104523a0a29ac465098212fc280ca711c822bea257c46715f50e0603e8e5d0701119e2328e4114e20e640218a06889f00bc04a86871d4d0e4e1ed86d10a010e067ba81930336118c5268a4702f629242158333114a291c5268f75149210ac231808b8116202a199c42b08c624e4215833314a2126c27b8f251b3e1cdc6ed4333866605a41168a3e8667118c452428188563ce2121c6f709c108ae061827c843308740b5cef11d523792090c7510e49027e20f8ece80fb01f4458809f15d605ac0908b1b02260e945044121813e2bac03e816b020e11941d48427141216f40888ac0813f01f4090809f006222c2090c07d02d611940c9819b0932128c593812114563dac56982190ab215c479b85bd164205fc58d81691146106c453421995a6)))) (q (q (ReplayFast.packedGroup 6 0x374c36f84bf098211f423f803f0cbe01d419f4281897e13042ea842f05020d042de8df50e1600ac20284bd08e611ec23284591eea109c1c98107016a374c36f86e90dfa1a2c33d83e707d203640a3804109b613744df404180d6019c0d48041007e1bcc204442f89ae004425f84c106a2016c0698e29022212fc260842f0d1a07ec2ea8df50e1600ac202847308fa11fc2318f751c460e4c2ca80b51ba6218442d885f0dbe1ba4370809d0d1619ec37b80d900ce13a40a38445008219543af442f89ae0a44008440789ae0042202c46513be39044ee43e594d201347a143e39596390453243b9953a390452d439388ca29b47208af68707377c01e8066870311944ff8e4113e10d462328ab51c82297a19fc4651ed10cce6cd8670850316f4140421b854e09e2053ca47122628d2008c011000e284472e8a2f00fa0cfc51084bf06a20ccc516849b1ee6289431684650c72086c0bb8eb50b86289c2ce80a6843728b451783831ef63dcc51283650c6a18b450d8615043628544898a2309ee08843c38666867f0d441998a2d00fa0cfc2328e411426126c7b98a2506ca3dec1c08747070615ac2ca859d0502289a1c1c4630bce17d422b817714350e0626081bd0936121407884f7142a244c511435194320ccc516807d0c5a18e40fb85411cba1714517859f123d0cce7b183d3143d03c60df849b1e05004631a862d002203c44c080f10022001c1998a29145a17cc19fce5d145d0cce008800700fa27042a08a2c848704746ea835081e3001c5084011800e3d8c1e78a1e800f001c1e2800700fa090c00880f10022001c4898a35048629341998a5507060f0452140f1922628d424d83c7148600bc07843338486004425a8007122628d427c821d00fa0d0424d83c1148600bc19f875b0a8e3bba196c447089226c2008c243000e0f0c00840f19ba613e410e8079005e03c201ccea11c0d00466fa807d0936244c1968011151a2a0c1af8f7315120dd437287350666152401c43339226397454940398be615aa008c21d037e37d403e849b12263dcc199838107262b8c1b280390e6e00421c9c07d1bea3dcc199838109360cfc2a38e5d162e15441bc8aad05e208aa1c0c07d098212fc72e868c867f0d7c27c81bf067d0cce27c81bf09360ccc1af83830a6a2c442a4833f9b0e0dd2199c4f9043a06fc24d8ae30e160cfc573432d9bea01f424d8913065a3dcc72e833315062b8c3858ae715e606fc10e84f9067f0d942f985490ccd0cce24d8913076a00bc6e986e90dc61a1c6e38333151a2a4c2cf8a7d0262088c231874509e20dac0398021012a057c6ff4333805e08741c9838109f2087403c802f09361164231875b0666374c2f785e90aee1b7c37486e30e5a1a1c6e3820103fe3bc4785851f067e111c22480990a7a26947398e8887030e045924393843a00bc7b9838316221524199432d922601f4196859d15162b9458c838386be25fc48a438189f2165424d875b0666179c2a38df2865b01f44898e5d06590cce27c81bf09360d7c6e986df0dc612146e384d90a3d0cb624d8af3152600bc6e9821d09f21b8c6e38dda848701f4528832d093a090a196c32d005e0cca196c07d000e0cb46e983339bea2bba196cdf50dc21bdc374868714a200dc15189131522118c577832d09ce16541998b2b096a3a142b8821109263bc41b5815f0042039a199c5950666167c58e828115850cb636f8f73162a0d944898a91037e0a8c2318e5d1656152424284f106d6007401086e90d0e1b7c37e86eb006e070c0e48211090e3bc46ef815f15fe037c2f683fb163a04bc0988a0d03f62b0a151c465098212fc05b408b8dd21a1c785403989f21cb424282010aa215241788a9b11f62bca008caef150613e46ed400988c6115c0af8094800f0044045803907a201f40178f730726001c1e68ae2800f0f3424d802f0012000c003846515be1c2c27b85410446376c39b8d9f090a0ef41f089aa80730044045807d0c5a18e401c82a30aca0cb458585eb07022c742e1838307270f3457743838b3a01ec24e8dd30dd21a1c75b8090870301f41d68a0d03f202bc3e2433388ca16747038a77098202da196cf2301150a8e008808b00720f44121ce5d165505860578eac8073022c008807d00723dcc0b082a30a82090a151ce5d162d090e27b807b06c6126c23284630446376c12187370e76367c34283bd012a057c22b85e71ba61e0c4d583e10cce0f3438541619cba2c3201cc07d093600440458f7302c200e458180bb06ca15242a083cd15be24f46e987830dbe1b8c2428dc709f2148454385f5044e2b3201cc07d09363dcc12182a3007212dc0e442a389ee0d8c03e849b1ba62b8c38585490a82376c39b87830909090e27b807b01e3118c37486e30d0e03c20b0c5eb0115042e12186e081e3371c04a852302be100a019c0331c4a0392077c4c1008607cc0ea40b988ca011402180b795fe390453a40ad82ee118c424408b8022291c1e68a43005e01f424f8dd30dc6371c1e88a5109ee3c82008c07d08ca064c0cd8459070200445268a4713b605ec52a836300f612740858a43005e374c36f86e90dc2366c6cf867b0d0e1bdc05b841706820cb41de848309f613f40458a451c820e7451989ef008602b40f9865f1c0e019c0eb80ef0b2e167c2cd86250239022e52a8a4d1486) (q (ReplayFast.packedGroup 6 0x193c7748a03008a3c4c1c387290e1e1c0c3a741499eea3ba40fc8a02811f135c003802d007e127c6e986e90cf605240fd808e829300b4786808f9dd2280a023c1f91dd227da004c4d70022002453c808f0a8e011c2ca84b50ae1011e19f8a67093e00fc1a8808f001229e426b81491ba61b8437b82a314da011c537846508c629dc0e389ad07c226d20e3c1a10c7216f452f82b7057e1094426408f867e299c26b8149093e374c0e386e90d16118c1a880d902be023c11a845714e10d460048a79007e0cfc53384d70292127c6e986e10dee011c53781071c4616542de8a7705a6297a11ac5e7067e299c26b8149093e374c36f800914f21b8c6e3808f14e20d44307860b14d6299453a831b1b45023e004823514f1002601f833f14ce135c0a4849f1ba61b8c6e386e50e6a1ba433d86df0dfa0a8c53681c7008e29bc232854907d20a44149800914be29942f383770ad629ac2ca842b084e29c408381350c2227c453a8f1309ee137c28d4009807a0a8c536833f14ce127c2a484d70292374c36f86fd038e0fa437086f70dd21a1c345804714de118c1498a6506ee29ac2158a7108ae057c06c8a13020e01ec0478e230012165413184e086ef00fc19f8a6709ae052424f8dd30dbe0d8401e84631226295c0df80f1090a29d427884b1045a3a8c1b5433b85f2089c19d4351807e0d8401e89130796295c0788a74846b0cfc53384d70292127c6e986e90d0e1b7c37e8d9f054629b422081c708c6284c0b28235095a0d0453589130a0e295c1b58ef1002e08440e5434188563d347924235942629d41ea8913046a295a19fc047074229ba151c46508c60a8a0e3c46508c602d40598a6d1ede296a0a4c0310021011e50981c714ce127c01f84d7029229ac4ee803d08ca11642318007005a374c36f86eb0dfa011c53682a386da37647ba8a5b051629e2023c0b507f626a44d3899b070e0f9c21a843307b20f5c023854d101226ac0d986550ed5071e50984170342064c0cd84d7000e034c1e68a7102f60e940b289f10272044c41441498786135c509800714e2244c52b83c114ce127c0188dd30dd2284c3438165042a3bc205bc0b709360f445774109896a260a05bc9fd0052034c7148ab31c4607ec08885951c2d02761088e3280bb2afc503804180523c3201fc03f093e0a8c24e868d093602dc26b8011071e0f4c19f83c915f62bd47ba889d072500fe6fa804109ae00fc15183b306be00fc1c083770dc21bdc01e846500ba109c2ca81f91c0d01761af803f07020ddc37086f70dd21a2c02084d700220424014803d020e036402e868d052605247b58dcf016d017626b8011013a0cfc0b18165029237c457d404189ae004401f8381007a071c1c9836500821a3425a8341002a00ec6ef82a309220ddc36f86e90dc21a2c37b805d013a15c21a0c0411dce1a3204ec03f070200f42ca85bd1c0e07ec1a8405d86ca04241c0802901a610140d084650326116423185d50272044c42e886110b6217c3b980d907c20ffc04e8485028e06ac1db853307b501060e38393007e0e040fc836900ba135c0088109007e0e04014840508b20d941a085950b3a165c2ea8e23020e0e4415183770dbe1ba437e868b0cf60f9c1f480d9028e01021a0c36900ba15942328e41007e0e0401e862d0c72135c1a085c309ce1cc4373837707220a8a1a0c03d09ce26844dd8463136a1e1401f8381007a1cac398872f090a1b9c39a83b706ee15ac53582a308860f1c53840b788ca02da151c4650dfd0a0606180e6821302d40598109072615841a041e7854e0ba20a4c46507c504262328463016202d41fb83928177034c008405d88ca118c2a4854b072637641a0403f807e121c6f3403f89ae00fc1a0805d06a2004477482910d1900fe2038ee905161a3201ec4d70972130425f803d0702013c01f801080bb013c1f2403f898212fc01e83810972379c774848b0d1a0a44149828b06a201741a0403d83f200fc25f84c108fa11fc25c80bb068204245348ddf002a00f420380290516044c14380b30d1a0e0c53284b50ce2072c32f8227067e01e452b4109807e135c2328e41082e016c6fa83b2817700fc20b805b097e13040d0862d032618e426b80bb06a204fc2e581170b46219206ac01f04f502ee01f841700b612fc26081a10c5a064c31c84d7080e034c089813901761a342e1859d10c902ee01f841700b6064c0d0840701a604e426084bf0226156405d830501a6064c0cd833f02f2058c41340bb898212fc40a8393080e02d401f8113005211f423f84b908ca01747208ddf0706299401e801f0ce20cfc32f827d00f20be452b405d8c7a068c5348acb054e09ec13c801f05f218740f3403f89ae004425f84c105021a342178df50e1600ac20284bd08e611ec25c847908b20a2c6e986df0dd21b8c37e868b0cf6371c1a08815072600fc05a83e701b20fa40a3804109b6017400a81c9038612c4108851f054501766ef8f4314d100fe26084bf05021a341458341102a0e4c6fa870b005611cc6e986df0dfa11ec06a83e9021e12fc2608df50e160a0434680d5007e10140848459097a11ec01584731ba61b7c37e828b068220541c983e708121c2434f87050dc21bdc25d847d08fe10b40a48435086e14d432f80bb0e4a0f2c02e859b054614fc274434188ca0ee201fc02b08e6) (ReplayFast.packedGroup 6 0x321c1e18031183635dc7a486870dd2394a199cd611a8a319c2f980311b66356c37483c30d0e2ffc7a48d50861312d418443218a8a16a43a887408613087c18484ab077e0c666c2829319090c262558d5e843f12d4184821f0632135c31b862b0b8a085c110854106ae0c840fb88ff123e0b1c16d859f11ca20fc67280f904160ada190c22104462fca18cc4b506310c7618a89448633150431583571266135c31986370c2a17144a28943088e0c5e2b482d11a510c2625a8309043e0c6410986330c5618541ab831d062e07dc190820b19bd0c7631586330c2a0d5c130825d06390c6626b86370c5617141ab8d631a4e167c0fb891f04c22402184c21f09ae18dc31584b50b8a18cc30a835706660c2418c847d064307b40fb8cac863312d426b86370c56171419986330c2a1234105830302b2055418c81f703f22e4c01a8e9086130c8418484df04ce24d2184c8c111960c2445f43339ac6349c2cf81f7119103be015804301de0ccc032431d863a240a23dc0ed1cdd0c66465847b117e062c0a8835b063111ee184831111823914439431792420c5c47f443d89161224319820b087a0c0c15380cb04f5117e7aa8dd2888f18cc31584b50c2a117a10fc447096e12d41df847b0442087c3a68c05183a2f341058db317c21b7c0f68d9b095e03bc19f8b3b00920e64604447b877e12d425b849503da07e423d822317ca082c5ea44958c6618ac30a8499095e12542a082230ef624843bc88d917ca300c5fe8bc70a3208e46d98bd50dbe1b8426086f709c6159c24244959802351c6b18c6919c636cc10586df1976366c24a44af8912121c118853a892b03bc19f8ba500920e646a6420b8912121c1054447888e1254319862b096a185425781ed03f212ec2a089450bea37345b444bb9b9a2d9a257c3bf096a231c2a084af1b9a120a257c8c70a8212dc2348489090e30145f083d70982010c36f8d9b0a7608c40ea4495888e12540f681f91b9a2d6a24ac8c70a82300423d8469815e1eea223c4690912121c319862b096a0efc6e6861508fe07e424185410642111c21e4483977e0a4c5a8447f8c56232c18f88731c8a11f671e88c088d318cc31584b50c2a12dc25a847d0a82231c4a281f91b9a2e5c59a8469005e0f0c7ae8b9a88fb230c0fc847b9b9a2e9218cc8cb10e60c6446040d5854e03547a1446f84ca24ca234cba70be62e8222fc94506420c5418f89331b262222190c94512620c841848e45126511661eb80430dbe1ba43708d9b0cf61bdc798420b8472078c00e820a888f3d0c00a81c2887b18cc17f83010472020c10544379c8a0c8413487a70fa20c443ee432191120c844a2427f8916121c1538f43003e09fa218c49f0d3110be20c871e885b0c54339442b843a1aca1c5c58b0715102624d8dce880f110c6d74405861a117a200c49f1ca50ffe0178dd287ef128c6d140a381461d0a1e4c21d07910f962c5855e87c70c4476843e1835639ea1bac35f06e90f760df846e87b7195c36e43d9806a3712004c00914e50f5e24f86f8879301e427c81fe878f12946e943b9806e05dc073438b892a040c011838b08250ede2c98ec0872713142638642870706e46c442a58afa0a921c0c15308790dde285836a86a3014c0d2433f89820752151ce5d028212ac317409b813614bc1ee42358cb2170a0f3c65d1eb102de0dc8358808f2c344898a92800f011c05b8f7503ce289c58783cd09ae001c58c889d07822c120f3c0b71eea079c11a83cd162108d626b80bb007e02dc1fd83cd09ae004402381e71dd2068423281930272281c089885c83cf00fc05b84d7046a0fec22084650326066c15188a302f6034c00381e708560f0451142a387f611940f38445135108d622080b71eea011c0c9819b09ae289400380d302f60e9406981a1032604e45018113100d079e232846307f6269a0e3c3fb14b9052616f813a8243241c20c890a816f011c01f837f09ae3ba41d9408f8ab215b2023cdf509ae004404780471eea002401f8ae3016a3ba44fe802902422acc0888f0d0cee1a2406c8a1f02ca02dc573412180223ba44fe84b50c7a068c2de81c5143e04840a482270c3a3812090ca1f01a6064c0cd8ac902f2058c43e408f808e37d477481f913f901767b088a6808f011c02e808f03f6135c0908010811f017402384d70022023c090cee9051a27e2047c02b007e127c78d8f0c80bb048402382bb011e00fc24f803d09ae00447748031016a374c37486e10d1619ec37b8f0d09ce27ac2ca8df100ba059416b80d8824307dc023c0470b7a04840048df106de18f40d18463096a3b9c7b581c5002a005c113861d03c6123c74041498c7a068c25a8ee7038a005411383310c3a37cc24881e28243023c26b8047002202d42de8121001218b40c9835b03ce064c316835b0062127c6e986e90d163ba4177810701b205240fc89f88293058c7bc4047808e048601f849f09ae04840088ee9006227ac6e986e90dc219ec37b8148824300fc01e849f09ae001c0168dd30dc21bdc27384e50dd219ec36f808f016a105c2b283611dd205244ec81c70c9e119422c8905120e14bc20081210e1d071e37e854f07d2174c3bb8484829300f427385951e26041c711408f807e127c7ba84170aca00f426b8a25000e00b46e986df0dd21b84375867b0dee023c0a484e709ca))) (q (ReplayFast.packedGroup 6 0x11b6328846c8b37166c4dd4105820a36c2361c12903490cce19989b88d771c4437146b384ce2562123c57d09be091a199c33310c51a8e41c890f083e242a34fc4ab09891a76024876e81df08cc0f980ee8d3701143a946999b2e04fa28cc6f900561462339c5610ce51a4e286853a87e303241f846918226312a2cdc9ad0836219204fc09f0b36218226ec36906ce0eca266c20302a20ca418142f5899a14ea152c65109b9061e152818705e915ee2b486cf0eae15ea2f4c0eb0bd110763b28ecc84871074121456385ae158a2c7c58f092d1a3e18f89868d1b069c06b83e28cf30e547664673819e0fd2336c66d10060b5c3ca466d859e0b443d04669866237b2333cf1512b2094c4c8462f8cce18bc3f046678cce095c12989968ccf2544135895e8caf1f7c3fd8255101d18be3fe8255102d189631280af16de08cc5b0462597ba08cc5f3462198a6063415b43e384e60f8a2a7c4490a9d0a8607582a0863b128c18e461f804209f2305c28719e90db66948c4b051633c2081c36d0205090e07682428c03380426683b28bff128c78c45fb88463afa2cdc41910b9037e06280de820b04142cd82b88bdf1ae414b455f8ad219442af4563883e047225dc5691025092625d824887d70fac2b145ed8922124c29d4101856a0acc08081e2823b192c06b8449023917ae4928307124d17a618580a88bab062c1ad45d3872a1052184c309127516a632381ab0b5116ae347846c8b530c7c2d4416d872a36c208ec1a708da1c6c38c84cf1a7a05b408e45a9889215a42afc55f08d9169e3ae85fc898b131427743e387c60c440a2869a8b470b3c121459f98fa150463d4243835e035c189824286db0db41b4840c8b370db42b0849686130c2442245238a462112081c1030825165e2ab85708af716ac30f85a68127024c0e244af895e24f22bcc15307e915de0a9817a8773030c1dc45678ad224422afc71b0e321d4439f85a50c4238322a7ce9d0bfd10163a8873f0ad210122a6c0d710f9151625b84b51add05be06b816e8a7f1944238453d820a0ae20b7c31f02dd14d632885690a6711241f0831f0c0114be06b88a88a47035c443451b8d3a0eea237c2e10b89111e0d881ad0f9110de328891e880b17ec31085a4864310dc0c242478c9e0c82091c123048e111c499824d1255024e25880928667106c4d5421f843e3c5a184c41f127d05760ae815507e906162618f508247091c22388c6823f048c0c2811e82db061c0b6416f88920f846d6816e848b091418488c70fb2093c495425984b20ccc463846f0fb10986325840484bf39046de823a84bb0b0446e424b84962e440f68b58849707e40f58caa848b0914131824b04ba1ef212cc25f0e2a098413187c2848f091c130824b04ba2342123c25911fe091c46c405980b2078a28cc66100d5141e3f3878f083e1f8a27ec6bb0d8513ee4df8863083e26e226ec5691eae11c2049c4dd0492024a274c56913810926407825b1219091612487cb048a1f92124c24904b6236226cc1b1083e15f4075865109b1096612c824512a5097e12f87150f95137625d809289b311c438d84cf0d8a1d44152811d0516169225dc25d04c61f12025c04d00960ae2257c8c308fb09a43ea44378d561bbc332420b846610aa0dac1b5086d024e49e820b095612d4049848b0c5618dc25785c50666314c0dd81b9038612ec00c8037006a11f426c87bb0f1a1e9c16a80d718ad136e6be8c7b0516344a257c093041612ac25a848b077e070c00a8019006a0ccc25784db08fb2ef45a78569051611f45be832704f9136e24584b50956070c00c87d509b309a40578c1b08fe15a413e8327119512be24584bb05c209ec25784bd96fa2ef41458b4e89773abc3ed44af8916121c0f2827b08fe02bc3dd81eb08d230ac24ac28b193d11fe60d8bcb05162fb2223c44704aa099c45e444791820944493420b8416150449e443d85162d5a105c20b095610f425a8d851a7e070c01b8291190910f625584b51b0a121c1df81c3190a005401a8c19177602bc3dd81eb0516334c7a18d1a8417082c49e44378cae1b641ed421f8cf20192105c20b095612d410f431d808a3c6218bcb93015e2fe210fc6370c56171410f88c90666314c0dd81b910e620bc07182d701ae3162184c7d504ae24a2105c20b1186087e13484df0fb5082e24384ab0386005401a833305c20794461809783f237ea049c21f0612024c110822309562ffa049c21f0612024c31583570c6618dc25a84ab0c2a171404b8933128a250c105834f0bea3502105c4b5062d025e23e862b096a18dc25585c5012e0d5c2fa8d41069e12d41df8446812f12ac1ab8d25012e24dc1688946812f12d425584b7063a35842f98d5b17fe0f0c6a88d45005e3d2434386e906e9024e25a820a8007025c001809284bf097c12d88fe86670c743e982670f750c76134826b1181082e319862b0c2a12ac105822304422ffa105c3bf095612dc1058447066611fc133831c866724f413582670666232a105c4ab0c56082c23f8437087a070c01a84690bea11f44a2446999aa07ac5de420b8956358425584b71a8a1254670820b1972070c01a8bff174607ac2344495877e319c6d986e90d0e00c40e1803517fe2e8c0578f0a88fb232c13487dc888f12ac25b8499126624dc4608269066617e42fa8d831b42) (q (ReplayFast.packedGroup 6 0x1e523abc52b0a52125a3aac62918a51d363a6883e8e9f063c315861c8e9b1e7c13288568e8f1e2c41b826b107d1d0e1978e0a84ab197412a474193a625d44ea815b13091bfe37f874104d2099c4014741904209944cc47358e761cd413482670ff51cd639a87c48e772434407826513211cd613588f88dbb1b7449088f3123e056c472470d91b6095c3e646dd91a61b5e12b87c48dab161c2c982ec8d67196c7a046b1844e373210bc217046613e419f800b03fd1abe1988e788d530dd40178eaa844308846e84685992e167464846638b0e1042324c59d198d18ee31d824f049a1fea31dc6b3129d17be0c7824087db0da41c480ff08220fb424b45eb805e01e4048867d0d0e1cb437481ff08ea374a29fc7651b8114f60d9853e8a4b03e429244e38b2614f201cc03907ad13060dd86f4858f13047a9426f8c3a39820e7c1cf1c81074e0f685410446130424d846704661abc35486f70d6a074c27182c704dd087e013821e8bbf08c41e4457f8466234a1acc65d06b1107620e8dc08a3f122424985728a0314043e7826b1205140613382691009119e11983c88873155c2b9443586620d6a219c2ef1b81067e2568994832306440cf8138873f0eec386843886c7218c41c82690f2d0cde2ee8dec85e70cc439842a3890e12442b9415b861a056a14fc6330c7a18ac1c9873884ab0b842c485ca84a73aa400142098946127c2528d8483ab123c24484ee839f36c46ca41999d1e05e2091c66303a901ae50e8a31039e0664540806b15da10cc1e486af0d5228c40c28ad903322a040358aed08660f243968737024613e41088ef715d20e7c0cc8a8100d62bb421983c90d621a147848123042227ec4f481d1815e02420ccc1230332089c563419983a20664518834906960bcc54c8209119a0a8c21a4209850e29020e8ca31039f07ac0f689fb1bba2ba20ccca3106920d140cc824d04a2073c4b54199943a3c24091821103a2095c1298227158e0bcc54c81990e761a1404a8255148102560168163012906660358aed024608441a583471e0e2b7427b8227158e06440cc83450e02148457885e71cba05e436e41d18246089c56382f3153208240918227158e074412ace5d05122bc20e8cac706960d1c7838add00d62bb450e8f0909ee0d8c0918211146206f40c8819906920d145208179005a02cc0b18f490cfa1a1c32f873d03a2147c12a8892841301ac57684a109362bc45748ef5153237741a583471e0e2b740358aed143a3c241b18123042228c40de89fb13d2010c7a4867d1b3e197c39780bd016610a4570863b1481048e1a58345024501ae1a3834b068a01ac14f8209150210cc10985ea853f01ac1148a8108660a7c54c82f39dea3b0c578829314810a7e50e830514620d1c0c8819906920d2c1798949053e2ac41518a4102f2058c445406b958e08b45638347032206641a28f67067201ac19b4435853e2ac2219ca3104662a02202c02f06e50ff67548372821f043c5038a290afe2b9c2f7807d093e00440188dd30dbe1ba434386e31b8e0ff4583803500f6101454683d5045239da202c57f15ce17bc0088031080a01f401e849f06be06fc27f865f090a119c2ef8afb164a012437743fd8e5a15fc57385ef002200c403e849f12260f1436a8a8d14522c8c1e48f0b04ae3cba087c57f15ce17bc03e849f002200c46e986df080a0d7c280810f160e244c5468a29070b06fc03c865e821f14042bf8ae70bde01f424f80110062374c37086f70dbe366c01e810f0dde07cc0ea8f1904ae1392087c5010dc21bdc37287350dd21a2c36f86fd0dd615fc57385ef002200c4202807d007a127c4f28465164a177c36b828b01b22a940838113021e205458c8b1107d20f9c2198435084e0e542ca8afb09c215ac1c2864907f91b5e2f7807d00221404374867b0afe2b9c01880d703f2019a36ac913078a2a34514821d164517be2bf8ae71bba281c01583730dd217bc10880e88bdf28a46ee8a070d0e02bc2f7457f8afe0e8c03e457f8daa15fa34ec1bd0d391b5636a838f15f51b5651484d7002200b41e78b23043f02bc10f45ef81223c2c03d8a8d12262c1a2f1ceab0df114062328043008a1402202c0b5016610122efc54b0a921016552881516210cf632682d1067a1b5c20286d4830f20fc06b888082b70b0c13985d10ad217bc36086c9030d055e0ad815686b30b940dd835882af055c011446188c2267a2c7c5df0bc6125a1bdc00f01190d9e1b3837b0b1d1bce22a86f28e63196c1ab472f89ee0ef2394cde70e4f121c730472586921624321471f8b763a6a38ac22701d11c4626581e48aa715542a986428e1716ec6f84709896a15ca2c2cabd157606922c1c5850b06125a35dc4eb0d75199e32a86668d7713b469a4667836611c2209c5211d16000a035c61102f501a62c38412800301ac0008068889b36cc35d844c8caf199c32b47078ace243a382cdf902f51c0e01180a1009a090237fc9010f9a09ac48f46fb861a0c544bc46f581f204da379c3350a5a186a378c0f905dd1bbe003807c8a0b129c24785050b6213ba10fc0450a82126c0fc821e8dcf21d4440825510f51b7643d8903062223aa36cc1e903ee32e2367c0291ba515162588544878f00ac1e3405989a601621f2c0ff07c90ff623083fc89bb1374700460189ba1802362c0311eb9) (ReplayFast.packedGroup 6 0x6840c9813903da11dc0c38541141911de196810f00861ccc23b849f0936287c5728aef0eae0f2c33886c515bd1cce021803d08ca19b450f8ae5015e044c3ab879d0f3219ec20c873309cd19b601e84588cc319843ab46418516283c1bc807d007a0a2c1388df51ed62bcc40b83d70adb1b8437b840886f30a2c06982710c7a068c6ee84ab01d21c546fa81c91ed6084430e801506f215b45174379865a043c0d081931e7604e41bc456d81a6219c40b8a9315e6283c1dcc4a300f205821bcc32d021e068431c860f0b7615b417684911cbd02ee05d883103df004431e81a31bba03a438a89ef10fe187451a8a11046607ac05787bc826f3a9423340bb947e2fa405d8a3e808318b40c982bb18a607bc0208ddd034218e41bc81370c820ad442585b90cda292c4f78a110772045c05782bd0f2119b60d082bb0c720ad40208ddd0506285c4fa80af02221e4415e87948c8307bc02084ab0c8218f431a81a30c5a19b43fa81c50392005400c81e31cce2312336c1ef0ab201040d082bb095618e415b8872877327bc0c981a1057604dc3168c5308ca2844057866d0ffe1ff43ca85b9083620ea1bcce5d03df0104255814103dd07c619683b9021d07be15d8639034207c40e682b7008237743168193026e0de4507886b03de20cc15e8c53106d0de602084ab039200646fa8887057618e40d081f1039a0adc1488285051e290c51b8a11147e09dc113822d05e228d41bc8a50910f03a402041f1808203a402081f105220a3c5f4887f895618f40d18a33147e132c11381c90c3a21b600a81e283e30104255863d034629e45f484cb14aa0724146801515ae3a7c0f140418c7a068c03e80bb00220a4414681f10dde002401f8ad70082089c1168a2f0c3a2cac10f8729141d01067198af308021ba433d8dcd057621ac0208a0e83e307c431c82bb0c5a17140d081cd056e064c629896c83e30044141828d096a01f40f881cd057621b42ca887f152e285c4438227045a29ec0e98aa8910f00f40e58e33006a2a6c01c89f490ff12d431c81a1056e1564439cee304f521b6196810f1be215c42ac8a96905717340f2404183f600a40338041105521ae562886b14a90d066cf86fd068121ae0888a0e90cf219c018802b13dd219e521802913f90e3623284c907191bb61fd88650dda297241dc1a30342064c0cd883a90cb0fec332486188ca118c5548f6f1629201e4fc811315a11b1603d865e888b2bcc59586c516190cb6403832d0dde01f40f684449077161450281111495201e2228861075e0cb441d81a30342064c0cd83ab100d217e2548e9b092213ba403c13f01c6201c42f82d30b09218619684a90b7615c419684910e71217e23283510b76217451c811713dd2176089811513ed201e41d8806888b20ec23184448c2f1194090c121121d184e45184191155111643e890b088a2422196c62d0c6a110419686170c250cb641d832d1159185e41d832d115a18d431684411ed6185a196c83b08c60cb47af88a6865b118c19643b18342064c2dc8e23076204da42dc06d0045215e2a385490a96387c55048498832270a41dc4410326066c0bd883197d202ea415c043007d20660768ed2902f2aa41458b2a8d87010c022803e8af72b8c40a8a9a881f0b5c2bd440d802e0074041807102661b0a07fc40d01fe103a047c4a90b76023a378c6f105710bae27382eb00cd1f463e881388b3712a42b94351813e166a02bc05706a1202627684eb092d200e0db8e2d02f11fd60e68e1d09961bba0aec60f0aae057470d440d881a0edc2c5827a8fdb0cd40c047e5899612a42d98dab0aa6144424b47e1896a1f7677188c48eaf00a4799433f9b360cfc32f82311e69006e00d87568fb7006c75d458f8036163a0abc01b02ad066600d81988e07006c38147d980363a3a35dc01b0d75160e00d85828fab006c735469980361a6229bc01b0a6d014600d80508eb3006c3ac47d38036378a07ec01b01f91f4600d8d968047006c01144978036125a329c5f30a41153e0d5854e8c7f0cac709429f8c7e0a7a121c65304851dde32e87768f9712941ff44c185be1302050c01b0141146e0d5851a8a9f192c2a7424385b6090a08ec31f023905be0d3816e8a67192c299421384263ca2217c651085d10b6221842c8f7700bc778477d847618ac0c78c5285ff017c08f4119835a017c08c42fd85fa062c3be82fe85cb0b942b745b5883e157a2d7c5af0b6a190a363c0310d8d1d3631b862b0b851d1e01880b50d8f1b1c6e9469d89861a72235c7470e990f6e328846a85a30c5416883da8f4f01ec00944358cb610d23c7c5890b8d19362e7864d0bf90ace2c482b28f0f12942508d668f0b19f46cf8f248f0302bc03d84a30bc51d5632e835689b30cbc1ac42ad855a0792246c1bb05be03e43aa82b485970b2c26c401b891a006c0e4477d8c4e0d6a2eac65b064e175470d477b982e02bc5dc4779918a1d940658da68eef0b841ab455d85c2162415a818d06b90fbe2ae83ee85c70b8c74c4577836e15da1fac5db07e91dce13588fc8edf0ca4725475d8eba24623b5c879110a056c43b475f8356111428d42fb8a220bec107425d859e09723aec7c90cc7095c46b436986d20e2478e86628ac70c7c2b1475b845a3a4a2f7c83104ae1e2a2c9c5ef06b504161c4859302091d1e3a3826904ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc3d1879b0f3a173c32585fc8023011c196810f0c1e02b402780070022023c51b4047800e019c0238f75102a2ab2023c067000e0cb40878047155a2a8454b8ee9096a27d403f807d0dde029c1e68a9a814f07cc01e8831000e28dc014849f08b101fe4188007146e00a405a83651bea03a40e48a9b042200541c68a17153a058c02280f314f6244c1148a9f0f022aa2023c067106218d40cd807f008e0c0c0538ddd095637d407481c910ce084400a8019071a23145808a55162e28bc5498a0f15e60d8402280b502c603ce1c2867d0f75029e31a819b008e0c0c03f8067065a043c05380f3002200b40b1810900fa1f8458b8a93141e2bcc1b280b5037e01e43618de107ad04267748df51b9a3db45498af3042205ac59540a78c6a066c023830300ce029a079ce3307a608ba053c7e1145d011e03f80671062064c0cd8179014e01f400880470dde073431e81a30c5a064c1ad82410cad011e48981fd008e28bc0798a0f1bea37347b682111656150422240f382c61b0c016807b162e02d41b28df515e6127c1eb86df0dd21d1c32f86870da61dd2053c1fd00ce20c46ee8df501d2219c1088229014e011c5178a0f15e61e0459540a7809e156438f407f80ce013c4188acf147e2b5c1b280b50ab21c7c03f8a1b12262b3403d8831147e019c56b8ee913f200a40038041052e1ae4360862d08ca064c03e86ef007a1b0c0f981bd024619ac11886ab1d9603cc1ad862e80ff019c56b84b50c6a066c18187dc80cf20c4232846300fe3dbc03380110526286c2318465106201fc7b7806700220a4c56780b50a920d9403e849d007a00b40538a7f037e01e408484850d421b7c33586c313f237d47b68ac906ea2b52084c32d021e13e427f8ad507962b32053c46308ca20c403f8f6f00ce004414980a71bea2b22053c46308ca20c403f8f6f00ce00441498913159a01ec016807d093a394c3718dc7014e27e46e68f6d04222b542a08dd6814f118c232883100fe3dbc033807d0d861b8437b86e90cf61b7c2318465009e20c403f8f6f00ce00441498acf016a0d9403e849d007a18b40c9865f037a0024153835b03f20baa03fc007152e0a4c51b40678956072400a838d01d208446ee88311bea219c0338293159e27e45648a1b15960d9405a84a5008a374c36f86e90d0e0e1453f89131e962b32033c0e9042237744188df510ce0cb40878a3f13de290c50884a51ba61b8c6e3806714a20f2c1148a47146a01fc0b04067894a17d41fb8f2d014d013e020804f158a019c557829314722fa4008406780ce1c5402080671bba27dc0038a9503e228e4014846308ca3dbc55c80b5095628641b2863d034629f4074822d1586187405d8a5f099621b40e440bb80f206fc021813680cf01042318465000e2a547b78ab9009e2b142a48365065a043c03e803d093a019c50c80bb14fa06fc0848ac3079608b455b8e3309fe2acc24286df07fd0426020804f158a00f42318465000e2a547b78ab90a920d94196810f01e21b7c1ba83cd156502ee3168193044e0be4629833880cf01042318465000e2a547b78ab9009e2b1405d8ab3065a043c3088ac300ce01f401e854906ca28641ba86df01e229f411382f90396005c00c820d092609f205dc041065a043c3088ac30bce013c562807d093a00f42318465000e2a547b78ab90a920d947198211044e29f42a080f109f23bca033c04f00822b140038a9500ce0cb408786111586122403e803d08c611947b78ab90a920d9400884b7156636cc36f80f114fa089c17c8dbf00420832033c04f0c7218b42e2807d0082118c2328007152a3dbc55c81a30342064c0cd8011096212dc5618ab300ce057c50c8855020e0d44213858480cf00f4020846308ca001c54a8f6f1572013c562854906ca36cc36f80f1067629f2027c041000e2a542ac86390342013c37781cd056e09ec00c8ee6809f010472e8a390336068c0d081930762161409d8ddd10ba0d8a003c041000e0a241438067009e397451c406790622952027c011075600442dd8305034218b40c98be91dd2013a003c2710382010431a81a10326066c05d80d301660a2c0038aaf06022b5c7ba8ee9159e27e42a88029029601f4377803d03e6010c08488070272019c3388d9b1d9609cc42841099dd227e402181f3007a0cb40878f75159e0d942de8e2302123b94083849315aa019c33880f1067e29fa0a5c0d30b760eac77481a10c5a064c027c1390295001e05d828b01a609c402081a30342064c0cd8639009e0ad456284b5000e01f41d88585033e297c01cc0390e21067e0208f751572067c3768ab4833f12d41c68039802a0722003c04105162b147ba8ab9034606840c9819b000e0de455a80390dda161201cc00700822864016832d021e12d430784631be2115c2ca815f007200d41d481cb033e2acc1088227158605ac53e4039807a01044fb81f3007237d45594379800e00f4020832d021e0de46f8839d0b2a27dc0f9839100722aca1bcc4d7065a043c31686390b9637c2027c0bb06f201f401e828b0166070431e81a308ee3ba43588df51bce18745498af3090e28bc394807906be00c40278a79160208cc0f68049024511de05d837900fa02cc069827103820cb408781a10c5a064c31c86411e7612d43778139039a0ae46fa8f6b038a0b9c1c180d310ce) (ReplayFast.packedGroup 6 0x3bc6674431995207ac5c6442d8196019a12ec25d10710b667a48e8b1bad0b1616c82c5109910ae69281f91705103665181ed1a490cf6471891d1236056c47843118622153a18ac315067910263198618817328c405c43f18e3a21f21f6c59d02150dc624f8eeb09c1042e24f810b06e10dae16982cd05aa21621a3c34700cd055e2438e4e810b02140ab836a87d7358c634828b19fd0fa60d687b287cb0cec15a43cb833a369412042b986760ae21c5c38b07da0f921dcc0f10e710ec6328864713a90ea631b862b0b8d0e9e2c185c2873b256c4a6895d02b6252a1c9c1b10b690e4629f8db082d719740b542eb9c660f5213fc01d04fd070e0e181c5002a0baa07fc18301fd09fe00a827e871b204c40887eb02b61fca1bcc80b0886204a000c0af00010d262c783ea867f26ec4e1844911550cee2c8858d092d0c8666783211ae50ce6287807c81a3034405042e78a5e0d8a10dc1f90435045608a8117822e0b9a052c08101490cb60db817886030d541ab818f1cfd0bae24381e4855b13441564115968e04545cf42e78222318a15bcb830d22348a14bc6590c2903f60f287d901fa019a13fc01f0e0509c608986cf0d8e1ba4006867b0ead091632d85928447043c24b421b893e117a10ac1330252019a105c7d900cd07ce259843883e31e5c06b87b083df163c0e041d1890213c41f4842906d5072e064827a8383143c1b541a58bf214820acc58f087d02ee05d802282ab05640aa8022834704440fa85188343009c0e8419f831e39b20cdc34901f2019a0c9c49d1b31020e041806682d716242374057837205441928178800f001c02b4161800e1f920a5c007081904de00385ae8247001c1f8410f800e154a084c0070a0903ce003872481e3001c1c940c9800e156a05dc007019102e60038e1c815b001c2d840a7800e1f4a04fc0071b5501fe0038d9c80fb001c3214067800e0692027c8391216106c4834005801e00140484047828e1d7a01fc48b09dd00f62a480f0802312442b84009865e0bba003c0071bea0042003c007008e18f40d18ddd0d62379c004861d0e4d00460038067008e0c1441881ef0c7a068c00880e90e2a12ac116861d039200541c68e4d14de27c453a8a67142629a408984a3015e1a6a008c1a100ce064c02788310272001c00880470c5a18e403e85c3001200fc7b582ed054e02b2003c1cd034618f412080071bea068403381931062016c09c81eb008e0c140f7803d022620e201ec1eb008e0c1441881ef0052019c0088b1f15ca1294336807d0e2a15fc54540079bea07340d1863d0482019c00880470c5a119431c803d000e37743588f6b00fa170c05c81ed0466236446d88d711aa150420c8b1c800f019c0238305106207bc0088007065a043c0d084650326118c5028139141e029c4fe84a50a92115c04f85e70e9615aa01ec1cd034618f41208df500ce00443168639007a27ac5138a2f1bba01f42e1859d03da243a01ec067008e0c1441881ef002200b403f80b90d621c545028a0f13fa01f401e859d03da10c205cc067002218b431c8a8b13e6377403e85c303da185a03fc2150466011c182883103de00b4196810f02be064c23184551de2255c494895512ba19f4197876f0e5a253c4a683dd0859019e0238f6b1bea019c1bf839d00fe02ec0e2407f80ce37d41ce837f090e377c00a80bb0385019e023807f009e20c431e81a30342064c31c80f30916019c01a8dcd0d6204d4197876f0c3a0b9c39482b91c4a09f2033c0f30916011c03f84ab1bea1264027883110ce01f401e815f060a07bc05c80671ba61d1c37081070dee388c2ca84e703da00fc00480ad04360a9c19282e680cf011c182883103de02d40088adb15e6152403340f38756379c6fa801100fa03cc5958aff145a2834577849d008a02bc0fc8f1881e70714023804f0c7a01f46fa810900fe20c40088007032618e410882270ede04dc07985470246135410d8857155903ce07985410f0504de196810f09ee13e41e18a8681e7126c01e848501e5048e196810f008e18f411386350a8e125c1e1851482130d7c1b08ada81e71cdc77b407f80fe03cc074807d007e068c31e81cd04820912079c63d0346011c113861d065a043c0c9846308ae10d432b40bb81e601f401f803d1062004443380bb16562834577849d021102ee4188867007e011c113830503de001c09189fd0af6287c5418365016a02ea091c03f06be126c01e8047044e00440038109141e029c4f589f30a92082a084c1ed08b103ce0238227042220c41cd83a713fe2bfc5108a8515b6219c1dc407f80fe0eac03e40b9800e029c0238305106207bc01e8df51ed615ec430856d0801029e232846313ea3dbc501407f80fe20c41d083ad10ce011c18281ef1ed6029c20086e90dc21b8c33d86f71b8e03cc50680b9145a07e478840f3807a15042048521044627aa056c047060a20c40f78011000e27d440b821f142d029e0238f6b13fa287c10f8aee80ff0cb4293810e80cf0d840278047060a20c40f78007065a043c1e683d107862a6c50f8aef15be00b403d84f70d3a299c15381e1046210ac541822705f209fc0e24011808e0cb4087860f002201062ac8708802315940038041008e0c1414b86bd0ec60044196810f0c1e02b40278f3b0342064c2318aa3142e3ba409c89f50226)) (q (ReplayFast.packedGroup 6 0xaec1e88197082e16f42108057023a0d2459b805f06c50da613489b886930d8c02f826905ce11ec45c85cb0be22d1a08ec1f10f622cdc21a81f9020a2f2a02bc11d00ae14240c383f10b95015e02b84d310fa2cdc06b80af0b962f2c2a1854e823b04743c541978cba0d6c0c685290a560d141d983a709e20da41148196820b05940b48c6680b318541e881810a5a15bc02c86130c221c1c3bd87cc80b30aec296861507a206042b782ed0e6a145c1148059082e109c08283790cf1041617e81050bca0d244dc858704d2159c76243498a7a0fc422288a910c6158c4e0433b8e0e111427441058f8a07c425d8b5303f2321a02cc52d0ade14a429582ed067606041d980590d460d4408283891b76006c1a4841e80b30ecc02c81051b7603be2fe8d5918fe0a1c68b405980b2065c26e80ee8c2f028411d44dd897615a4312895c803f09dc13c801f0922137230ac3d10e6a0d1401b80e30372362c03f4195832a22ec186889a8b0f161c185868e8c270cfc21a88aa8baf09a42eb45f783da07e45b4441f86c6107c02e8435114d16c60d5847088f722cc23d882c886b10d459b81f90b61153e2a78bc70bee2f3a2a7c54f10851846491891b0892220a2afc30d0abd153e2a7891c8bfb17f4149828b19f117f6620828918c517962f2877b18ca0a2462145ef903e1fbc0ad87f68bdb1e443d0879302b61e8a2f2c77b05260a2c67d45e38fc6094440d447b910211ec45745d79122093c44045cf8ca21692298c269049e2582123c7e3103614c412340ef98222ecc05780ee8b972d340578bc881830394060817e860f002c22c425f860e21e20cbc0590eb2124412f40d18476065c0ce80d08b870c7c2e145c792460c7c44145c580f611622e1c30d10f116d6106864b0caa275a174c6f105d105ce0ba817300cd11ee02f847a848f1fbc3e48247103916ce3248cc287df176c1f745b1990216be0b18c128b57264c4e0826b1025167e37d8993060e25f22cdc5830892184a1f8c3f11215111626f844486f30de43394591921e242c46f89110a6a056c2c28e1111d90de62f2876480bb06041bc805f166e01722c4c52d0add161e45a830d112d032e065827a8b0b22a4447825110f913c6296852b0a5213c22c1c9af109226f22bfc95d1026095c4e0457b900a11243d7408181020a441428c3a810331ac1418d00800f001c03380810045020e04080828ae736dc5fa411d8f9e1f2408e87a48adb2d9c1198b728ad700bc7ad455389f23d6a1bcc379101915461448293187114fe0d4879c858706cc0d58788849b0934161451185660972286c1e903ea2d7226dcb9303d632b2240c4ab09dd0af646f82bd11f111be19388be887306ec34c442d831e370a13fc27f077e04f2078c0f1092d064e3538192868f040470a43098056018a162c8090a1a144404f427f858a092413f830908760712199c2d7121d0b0e1998841058620ca199c2d709010b2627685b30b5a029c087859a858b3a5407485c884ff154416982d5108d0956025827c816f197405b424d85a60b542a9419586160c7c4c54179890e3882081c7d7135d031e0ca81788097031c21640338066012a02bc83d00ae209a038c32f0301012e1d6804b0a06012c39a83ad1b9a379c715853f09620934283843a80af20d413088428097012c1d683af08de040c12a865d00ae00d46e68f6d1bce38ac77480710706122c3a6827b04fe061c2b584da80af015c02583ad075e00d477480710e9a09fc199410380960eb41d780351dd20b2202bc04b075a10e41cc8587006a040a025cee9075a0e6417683b705de0ebc2378351006a37347b68de71c56122c025827d00ae14240c3859f068e31ea025c071075a0ebc26d82c5009618a41c181870ad7167c1a3cc2903da24320c3c519030d01fe03f80e48197032c063834704f1156e1fc8e188aa70afc427448185a60b04473404f8902013a2a8c8c905ae20ba2a7c45f122d14fe01a8e550603089c1804187830e17bc06b85278f4a095c43a451983e209a417345158b76217a283c2d705aa14162f7883e8a0700d44008de7096a1722278c3a709af15cc19cc5ed021d072e285833881270d140e5827704f613c40494333809e070626b833281e707041bb80f2823f047c0d885aa89ff19741c144f18a1217b2231c65d0b12118a240c2d306c5093635184fb04d209442834207849a120413386e683bb081c0ee44138bf205a420944e784d2139a164c74d09e10936126889e858b11bc21c80710e0618dc025403f892200fa12ec25d058a25a4164836289e310e423787030cad139e13387fe89c7229c451841b105112c626884b089ab135412882690fd1135e12882690fbd1356411824f12c9134e440892112320c4447944d189a2094413487e689a3258c127882089631c3448f424d8dce093444844818dce0944446447789c6109a0eec1dd092d11be00c8e2480b30164269825e88cb12fc085446385c218820bcc18d02f1117e20d881887eb175c1fa4219805e08621d8c2491ded09b6124826c841b193c1d841cd85f2122c11384890c3e083205cc1cd017109be0ce826e86d30da403444598056178a222c64f0c45041608283b686d706dc38241098a06042216dc36b05b510e600b8768829702040a542db921e23e416d8838886b2e840fc8d5a81df33ac5d98d7d1ad2) (q (ReplayFast.packedGroup 6 0x2fc40428cf51bba34740e983b119421cdc394872d0bbd00065f880e91c66341c017808519ea34746e68b8103f602ec1eb8c490dd2044433d8000817738cc68381a31ece02ec68f41a3834634040428cf5051a0efc62441a397e2068c5c08ddd1a3a3db46fa8de71a3e341c24c802f0426374c37086f70732150478b8d0c8427377468e808503ee33d20d1c027010a33d410982291a3e02bc6fa8d07094602ec68e8be903463122109c2170422336401380af1e161a1c374867f0d6a34040428cf507ae34740fa834f042609b46508231032f065c72640859bea0214094c01f1c05021610b8d1f02522fa468e8085170204ce01580ba825302145c08d1f025234045f881331a3a03a438a8df5042233646838079015e0eda099c133042f37d468341339a3e02145c08c49005202ea094cc49010a2e0468f8bf1044a058c6fa8d0709461be43748687015e000a05dc5410936092410d84791b9102160428ddd1a390216019806d026a345c19d8c49026604a412480351a3e2aac24d8541017632843948de71bea1224683803108023d743718d0f1b8e085c0428066842f092411b8f2f19b102ee1cc8d0d0a82126c55581ed1e2e1cac39686eb1b36085c432818519b2344411880ba88d317dc234422b898208ac2464471806210d60178bce826f01f409b8e7c810f021c1ea43358aa2182c62d4123824606dc21342bf8bb2083a15ec2bf0579043e19a86f31cba10d2078c6070c06043c0784223975607ac6624011802212d4111445580f6113a06ac48b090e035201ec36500790b4639186db05a110de22a8655086d115648c864f12350a5e35d8296888b144416d43a98752131221fc2d31c8d10263158408848b0cc4122443588aa060220fcd9b1ef90e2e2e98426812f025c1c54303860607e40f68b5a882b058c602440d80f633a21e9c5b910bd0ede2518458859b13ac34980ac857f0b3415f89688023121c00843a78d0603621c9c28b1ac1082610483931ada12846b54393893612746b74389871231ba1c5cbbb03d6334a1c4c2931add0de60158ed706110c6618c8d5e86db069c29f436b91e6233c12b87c086d3352467b828b18b90d6e325847086932ec40f58ccc867f339c03c8c0480bb01740fc81ed16c503fe1db80fe8323064477e433b825a00ca188c47d12790b2e00d8e02831701b43e841018b76394200dc22d0a5a0c44114818b1dd212b40a0810100360b2c39a41018d9604f200dc18b095a072400a8ee904520c4428b82a303c6006c2ac81011bee195c2b287550e863944126824b067a040c299857e86072e8c0f58cb8831737d4181818b003e3b6c39a430386060c466fa801e86071d5439a42ff85ae0e4a10bc1ed042d0bf619386b285bb122c1c542778db2103210dc02b0435062e1148df5003e1cd41aa818b06ae189c18180331c160b2c296827685970d5c3a78354823f194408f42c385ba0bfa152c7d902fd09ee05f841484ef12c42bf85690a0e34a45ca8bfb063e0c3405787ac836306c416141018922163408041db8a6e1872055c0ab03b618dc3ea423f80de216a0e0c5c311ee0c2c44241879c7200fc3ac408181020db2025c04b04ed05661e9801e82af006408ecf3d09223d0a05dc14b014a02ea084c135006503261028616803f3db400f40c18f7e1f040ad87ce80d303040c0405d976a07ac668405983d62d2202bc05700b2207200fc01f0756007c39a8345021214b4253811d03ce16ec2df82e109d620241c180e3045208b4400835b002a062c0c6818f047e08ec0ab839707a201a41e281590a7603241b1805d038217f46bd415781c60f4429d87c501920fc42f2411d803e1cd429684a70a2e1d9c3b684c5007e13240ab83d117d208a41168071047a200400c811d05be0edc1a8857f096215a40c38c7e823b055c15d82ed04f606ec71f8e4305fa19141c685850b2217940d4833f054a047429842a58b360da2123c7af04d2227a0cbc0151001040e3b58882803f08b400f40598f6e209413087f880af17b42f782cb0f56158c3f8401f80ae007c081841700b1040e1e88f2306d5016639a8057003e01642968e430c8a0b7c1ac851705760e3408182690e8206cc4df811d88e21c6c3a88445067616942be896e8207243c19e81b308e21c6c3a887070b4a15f446f405987a23a1a00fc73500ae390c31582df06b214b400f8059082e0ecc6ca8103023a08a411e8530823b0cf4284875c82071f2440e85ef0a12178a02cc2df06b214b428b82bb00b20d6416f836912320cf4284866280b3207412385090bdd007e39a80571c86189c0dd82df06b214b428b82bb00b2105c1d983d1078a04740cb82a504523c8c2c48df91dba184c181843f003e106408185e4854b365408382a50b8e184465b8ba11db2350a152c53510f9065e20b852d1e463b742c1411d882e3c8c76e8d9080b3390c32283590a5a145c02c81b3023a065c4df85a9054a15f444a41978366095c13481971106236c188850911e9065e2d482a50afa21da08ec1b308e21c6c3a8852d023a275c4bb857d09d2169208ec1b308e21c6c3a88269124623a42be87070b49016602c811d03561edc3d287ab0f6a056c12887ad0a121ea208ec471032e04743da41978a6a204208ec7b7088a1e9202cc7cf104a1ee441184450b61015e39a80590cba0e0c30a852d0a2e) (ReplayFast.packedGroup 6 0x35ac0fc87c480cb0734030c28b1a0900366ee88011bea03a400a8019004a08440328167001a2eac602808f0e2a339c19f80af011a19f46cd806b1ade02cc682811d198a01841ec839b1acd02ce6fa800d00d635bc145816680d737d4006808f020201ac10b408f9bea0034035816700ca200400c80e917d2351c07880bd011e02ca078c3891a8d02f611780e881670a1c682400d9bba003459d806501d208444008025002a02cc38a8b7300f23bc4227867d08ea1cb40ff82311c9a15b2059cddd001a2fa45d2848301d208bc0068ddd174a282c0b38065100200645f480b3011f088c462808f0302080c0ee40b3850e2dfa006c3ab02ce019407482111002009407880b303ae02f40c880af0019064668a828b1afd02f65f48ddd03220ec42dd8be91bba06440748801002e08bc05e856f08123a341748ded048a175415f41d781662fa46ee819102ce01940748801004a00640eb8211015e00346bf8223118a023c20987ed081218fc0eec1df040d075e40080b301e237740b3806501d2084401284a5015e003466683491e5502ce078816700ca20040128019181e2f840f5804302261d5c13886710cee11cc2528d9b0d1230740eb80d9053a02cc6c68bee81e3059c400801509963d3c0788bef05161ce460e400d82260774031800b001a0e9c04641dd8cee19d4344868106f60362078c0e91002009403280af042203c20b3c06501d2084440080251bea2fa46ee8b5118de2f3405780f187fa000a032cbe91bba059c5a88bcd015e019205ec4ab0b7603c2032cbe902ce37d46ee8b511002009405e8c2d008607ac6378ed700c902f62558be91bea200400a8167179a0a7c63481fd186a03a463787111e9e393414e8c4703ba151c1bc8c79017a101436f86b7061609d21bcc557069f0a2401d41fd853e03a40fe822e853f2fa40b38bcd1bea31bc6ee8b5101d2084440080150e2a30d405785eb046208cc7268c2c82cf0eac0b3828b07720de41a740f19ca20a7c0ea80f086f316ec20081671bba0f1c6fa84ab1c720de21e3ce4917490de608983c702c602bc65d8d4700860de21e3c28718010ee65f48ddd03220ee41d88c1c87731c542008ddd01d208444008025002a37d41dc8bbf1ade33bc05783c71c9a08c42f543b997d237740c883b18202085e30486050771059e10b816700022fbc1d881650e1634620b3c40117d237740c88801004a006400a80e91bea04740b38715082630741e38bbe88272314195808e878f044c6b78cd719de010c05781eb10d2018c239841f0ce1059e0b38223069f358c0b18c1c8447023c30386030771085e2008801003200546fa8be91bba088c1828163042e0ec459d83c7023a1ba45f0867b008607ac3ab42238802200400c80151bea37741a78413082a05941118b3a869f0ec45d28d4718020d3c08e8113197602bc4344413880237d46ee84150446104c5db441596fe34145f78113094a02bc3a98045072e342a209c7150802377407482111002006400a8df5023a088c5d58b730ada36cc36f872d07ba0f0c5d742239002005400c811d0e2a03a410880251bea37740898223015e105403c8060844730145f083c7008607ac330406182261054111806108262f8220acce7192a104e25288688447044c2098061998a088c021823300c219c43968d9b03fe11e47be4413894a1162200cddd1002006400a8df51762359c607816302ca355c6bc80af0802345408e8ccd0692010c2098d7f0f0e3c62209c60f011d100660781631aae05946bc828b0e1635fa1cdc39b1ac90fce20c846c87b3011426181eb1ef90f5e11284f700f61c04745809482cf0f5c0b3816318290f5e60081651ab90ec667f816317dd0b662a080af05b10e761ce816702ca2ffa1cec5af1ab50db60f585fe869f12842528d46866f09240fc834e85330a6c14c82bb1d610b7624982dc864f128c6eb41df864e0cda0d5c1ab06d9076e0f28491090e076c0ef4381844a104a152c1b705490dde1c6824f07390d1619e841911c2245c0ad88ee852f00b46e986e90d160a5c2274307805a02540b18297801e0362114c0d51bcd00ee11482cb19120a5c643803b06890a5e5e783af16a60c1c0fa8c5b03d630bc0cb8231095638e407484cb04920ddc01d8c71059632242518a53015e374c2f586e9186e1a1c1138239000631ac14b80ad02be05a42c7845719050c1e1d78b53049200ec63882cb1912128c5e780af060d0dde01d843518e10d3e057834b893e0c1a01dc03b069608a61148b5286972f3c643834b079e32221a5c541093602bc013824905b20f0463a4307860e3c6201dc03b10010d160998c70845337341148c71045b12dc6f3422988e20ebc64382291912150424f82491ba6372437184f909ee371c61b8c750a42089c63585f90786320a114c3af190e127c1248229045a30dc6358bcf00f2113c0b483d119050cb6319838106ed014e02983b2814f3a3420480a6826f18a43188637026d09b61a583450cad08fe07f83f2829b06dc196814d047e37e210dcee90279085e20a8c6e84271974170878e83f710ac0e9c1f703ea2e8a0d1c01b1c6502ee1ec827e810b11e41d8400183460004108822d044e347c5f88cd909f202145c08027015e3c2c33e86870e5a1cf423383c90762328411881971a3902160d18001045a347c1138cd909f2)))) (q (q (ReplayFast.packedGroup 6 0x5ca003c26d000d043613682c8821709b412a410184da072a07ec26d067103c613680fc815b09b4056409f84da027a03ec26d00f9019e136806681ab09b411c8160819309b416240b1861600aa04ac26d0106083a048ce95084a08d2046c1f503d22cfa045c287069d00f600b803c80bb09b40db820a807b0084064402384da135a009c01300ba00cc0458df5007a0cec011808d1ada373439a81e70d5e0244268856909a9024601982df1bce122c6e6850904f20a2c68140239bea31b2009c08d00ba00cc0458135067600f41cc8013185600ec6398c7b098601247b68c8517960dd436f86e30e5a1bac6cd8dc708ce21946198c770d62319c110828904a231140ec829d0305004e02e80130932379a009c03106e61b7c375808d00ba00cc0458135067600f41cc81071eda004c0118bdf180e30344328c0b047e11fa011c03106e61ba4343868b0dbe1cb412480bd060e356c6c08cd10d62119c67640138e6a017404583c31b9a3db401883730dd20d7c046833b007a0e641248033020e0b7c01180b100260c64048809518360a4c5ff40958d0e1a2c1838cb91aa206f402487a6812335d46038d7107ae352a009cde7091600c41af86b1064609e423f8091002635d41458d088123327c1458cd480271ba436f81bd0092004c1c2840c804709b402e80330116373435781e705be01b47b680350046052c117861706460dda046cee900b9022e6fa805d007a3db40458d3f03d2334a045c05d1eda3ba41048dcd007a092404581e919862f7c66a802f1ba61b7c374872d0d0e02341138c930792093c785408d851e32e2045c05d1eda3ba41048dcd007a09240198d2d19562fdc6a0802f1ba61b7c371872d1b8e119c66e822704ee3b6c2fa82210a020fdc30d83c31a6501861498d40807b07dc0f6803d17a6017419d839903da018401e80911dd237d45f18be117b22f045eb859d0a8212fc018837080c300f40f6805d0066018409a8bdc80c300f40f681f717a500f6048803d03da07dc02e83990066041c04a808d01aa3ba409a8df5196a01840b18c23007630b4612859d011501861248cb1197629846598a630056150403040d59946058c60f4095807a07b40fb805d006604b40978edb1952397465785c90b3a1bfa046c095012200f40f681f700ba00cc06a8edb195a1504036808d036e066206ac26d00ba00f40488033026a3734117814b029a03c42eb820301a903c63da826709be091c0f387b681ab0994134889f11321abc16f81e71172225404bc15b116d025601a805c81233db402e403d80ba1d6c01e4061805a12fc24d83751eb6042c37180bd09e613d42d0859d0b32371c35285a70a4100f60f681f700ba092401e8cad0a8201843588c8a80c313e46fa856b194900f602e8ee903da0e6401986b1026a379c6fa8499012206fc04a8061198e330465e854109f216cc1b084bf09c21cac3968485007a08042a58cbf05e21d9464d40959bce12640198135005e01e40f682491ba61b7c374872d0d0e3c2c1278269079207fc66b8ccd08f20fb2048cc8d192a323c342808b8a82119202ec24901e20354017808b012207b402e8f6b012e15042a98b55044e0efc74a81c5167e11a40e6843c80bb02440f680f10116035401782490606025404b854106ea3d743718b5f1b8e14842fc805c812b02440fb824b012a03c2048c08b01aa03c45b281e9049604040488dfb012b380c1b7801e81230c0c5b2824906ea1b7c3748d9b0d0e02442348e5d1dce2d3c71b8019012a000c005824f04d215ac143847916fa076414e8d8c81230dd43718dc70dd21a1c36f8d9b005e092414982210e020a245a7826904a211e45be81410122122c0058575053a0762080c08b16ca03540788f6b012e0dd436f872d08ce2dc411383bf1d2a07140e684bc811703c406a802f049207d40fc80af03d6092c08684691d2a04047b5822719a6324c0458374820307e40f580af020230ac1b782490606058c08b8cd304a60dd208bc01f1d2904360fc81eb01e203540578101185609240868293060504360178f6b19a60dd437486871e163d246498cc9044e383c17c8494820300bc1248f23077e334c1ba86e90d0e3c2c0018f4919263324113830302d201761e1805c81e303c40fc81eb1bea330a078c0f103da37d45ae40f19bea2ea206acdfd167237f40f68b2e817b059414b407581aa0722015c02b1bea3172015cbc700ea319c05e8c690a8200ac5a380350732317c25f83ad18c6128c1ba86e10dee1384773859d007501de2518db907b901d60158ddd168d00ae05e8c69005604cc633402b8956092401580bd18d2128c51d8a3d0df21b7c37486e30d6e19ec3438dc7178e02bc0d0800500063d2478580f1001601dc03a8c61186230842ff83090a26132c0fa81a7092e312c2a38da5100200543888f4f055a0a7461d82750756318c086866f1cae1a5c0c486bd0d9a0a6417b84f50e8903c6021836c817b0f3c62e81291896092400d8bc71d262d1c0fa80af0696319c1d5813d022e1e3205cc57d0b9d02ce6dc8466811f180c30380b8811b227c13287b480d7132c1a3406582ca2eda030c061044e0efc0e28c6f00ca1512030c00d1ad6339c0358bab1dd235bc19d803318de0e6409a8d651ace16740308cc503da08cc0c9818480c33ba46b7822900c101ae0068c05015e) (q (ReplayFast.packedGroup 6 0x36c1df80071e460724244812500a604b4098832f003a0a92029c177022e08bc0508094803b2fa46fa8053003a049406e81c909123c8c6fa810d022e054c7404007877e036c06e81b702a20ca40658131025a04946fa8be91e46001c11740cb81960efc3a1865681970efc194815101b603740db80a1099a1c840cd85e1019505f65f48012800f001c1d940ab802a02aa0b5c05b0669056e2c582dc82ab12ac71c413385761112085c18d033a042a05dc49f017504ae155823700cd04762a483fb07cd0436092812b00cd040607181930a3d03f672e821a81e712cc2cb40e7818a155c07340cd83261b2a05dc2c71d423aca037c06d00de055203bc0e3003d016e147828d007501160228b8d0876379a022c249008a34ec00d805a808b0114066405b80ee02ec69c404580ee34e402283971a5d011602d851701fa336c1138045037e0f3402d857317ea03cc03d83c31a61011607e8cdb044e011402d85730a2e2fd403b8d3908760e8c69580f3094617fc37c807b0862099c3748d311c72132c34383c30eaa029c0018d3709ce057c2bd40fd80b615cc5fa80791bea03ce5fa83b71a5501de03b8d3b01e60e3c0998d2a81e701dc69d8d2f043e2fd203bc05b079e34ac066821117ea15cc03b40cd80b609fa02acbe9099601540f282af1c9a36940ce818d01e603343158c530e6903ce25580e9066a0204113861d07560ea2066c4cb021a217a056c2271d09024e297815a811b03342bc408583ce00ca016c02d02ca069a00fc01f010a0f346264085803e02141e88c58810b2f140468c57003e09241e18c5109ee0212046c02f003e0ebc5a283ab04fe08446f286e90d0e02bc1e18f4918a1021601785411eb5007e5e2801f010a0e8c1e08c5118b2092462b83a509362d1401382d8810b0f3c00fc2cb189a316404284a3178a00bc6e986e31b8e02341d784ab003e38e4006c00d0e69023662a824918ae04cc2a08b450ca63ba401d4085989a31642518bc5005e374c37086e30dee371c0468c570a820214272408d875e0e5c5a281a1189d01de0fc834a80cb06e40be4017802e016612488c2804b092449e402381d2075a00fc08d168a07ac60f401784920c42006c2cb03ce00cc32e801f10020064011819708c6024c00b800d09b607a40fa8b66802f065c5f48df500ca005c286805916f62e142dd828b1759005e0cb8801004a005c5f480ad011a2d0c5968b3f00ee2d146f286df0e5a119c0458b4101fa00aa056c1971002009400b80e917d202b4079810116d216ec1418b58820307a403b8b95167a379436f872d08ce022c5ba8ba701fb0bec08e4077849203f42d685bb019220245b68101046601dc5c440f380022d5c2dd81e916ed02b66d9828b0dbe2cc45ab872d0526119c5bc822716d501960cb8801002e2fa427584ed03d607d40328cf303de02b404f8c1f19320a2c657406583ea07ac0cb8801004a03a45f48df504920194251818f0b7603cc5e0816b184d063e1248bd302d6329a079c4a303d609240798ccb17c605ae05785c481e709246d986df0dd21b8c39686871b8e063c19383f704d209442fa8f4902d62f541138bd080cb07d40f58ca500b2326c2dd828b198d008e00f8801004a1974074838317d213b46fa82cb03ce1654284802308c6076429b854701e616ec032800c831f32741458cca82d70f741e48bda80cb00cc28c803b00b201941b185810fd61ec43f985f30d19019628c803b006609a41b1896f0b0225ec454805f00ca1a32079cc5306ae063c0e54023803e03a42848801002a1c442ae87e10756084a00fc013004603cc32e801302d6070c1c18231003d03ce6fa81e7006612d474a81c90a1200543f0855d03ca39642de82f30545008e32e81e102d615743bb84b501e6008a02cc0591845076611e82270b25075e0e18012830b092435784ae829306ec07c8148811f023c15140e7806e1c240c980e682c309240b0413b827600cc0dd8c530c5206143948e62830b37340198edb0e860c8c0c2413b806606ec629862b1db6379c6e68227075a121c11e826f027506160dd8c530cb6079c0c281799bba379c0bc8012830b061408141cb844e08ea0dfc57317ea34ec69b83811a45069e1a0867d1df5019622080650be62cf40b2803a834302bc18e415d8ce605720ccc19910f60c2c47541998626097a079ce951bea12d42ac832b04fa0084307877904f218342b883d50c1203ca0c4c1890d2902a60c480a881e308dc07841939bd6043c12c4191849206820c5c1bb1db9062622d846082db05b4766417d82a20c940be4183802a00740c5401f8e6a007c3d8887d04d222a200fc1e701c600cc1b181730a12007c17981830aba1f840b5418381ae069c0c18189168a0b4c16088de8313017c0c2c8ed1222098448541838fe61fac409880d08920f8a00fc1e706c6035c07180330b2a0aec170801f03061f143f987eb03d60c2c139829509fa0a820c1c05f0306116c485401f8576035c4f6801f03061f1200fc01f0025060e06b88ed0bd2237a00fcb4f1bea2d240c18541003e2d420c1cd9508ca2d2a0b9c9590fbe09a4469416789d226fa0b0c0af0e9101965a880651675056e071802a829709b410a413784da04da03fc26d00fd029e13680a6810709b4041401184da0042091c26d0245047613682cc809709b4025411784da) (ReplayFast.packedGroup 6 0x17146a840439cba010c6b0402980a234946f3810909160e6401580291aa60a2c67e80cf01fe3862031c3c31aa1010e0218051852200aa021c28500da33f2014c0b500522e8c052822d1a8a2ffc04281091abe35541cc83751a961b7c37e811c805337d46a2802917fe02bc6d986e90d0e010c12480028087041c0af81f0805302d46a282911a4a36cc36f86e90cf61a2c01483650aca03640288015197206f4021865f00c602245ff40a585223492008ce970021027e15882b308ed026624884cb0efd024e1c58410810f13dc3c28f488103038406f827b084d01f612485410a3901be2a0890c80d71d0c76d80e280cb1df411e4055803616b428a8755045e03242ac813301aa01aa027c0e30129011e19780b6807337d45c2402d802e08441d18b85166600bc01683d107862e4c5c484a300f613dc1ba844f12e61b7c0af85e71b3e1cbc2148456805b005c016801b172500b61d1851707aa2ccc1e08b85094612a428b83c3005a0ffc36f86fd0072132c71785570ab22e2c5bb8f39008b10a4043403987822e142518b3307862e3c1ff86e50e261b7c375802d0492145c5ac8039089e003c1d58397010e01145c3842910ca19942258b8b0836039c363801e80732ccc0b48165170602b400f402d966600bc2518b6d005a02cc5ac402d8952132c02a8047092e156401c8555005900e62548637056a00e2023c50f0a1600b604f8154804702d4016400d808e079c1b18023004a0194037800d1146138c07686670e36133c43e805f087d00360f3802306c60294023806500de038c06b80250caa0d8c02782bb08be0034483404f803e013c00f83630cce1c6c2678269120e0b0407688df023602bc0b7801712220cc43bb406580ca01be006890a80cb008c0378047004a0194038c25702e50196032802303ce01c400680e311860174040407181c61424006805d016223b2032c047004a079c0118065064609a402c406580ca01be006887c80cb01941b1806f00e225f4198892f04b623b2038c07112e20cc4124892c80e30d8c06b8305058203ac054406f87c21c6c267806504c2259c06b82c101d60464476406585c210841c84047801a1f12011c4ff0372008c27f800d004a098c461402386ba008c3e24025819a011c39a890d00ca203c4df82d500de218c03882e7018e017c2ed8085004a19a422089b909f6047a037c0250e6a0194454806f138201f4284897b04c226e203ec90d101e093c0b9406f8d5e1cd2023c735008e061448680cd137e0b5439a80470cb6019445489b3028e203c0d4886305ce031c02f808505da00941988093061625ec2ee82fd0a12077c74b815d02e60d0c04c818901da26ac36a8ecd05ea01f2023c9b30e6a019445489c1063e26e432580c304920984023893d12f601bc17340c380ca22a44e081671d7901c603281670ade038c173803a80cb030c038886300ca264400e802480cb203c0388863137206cc03284410c960eec39186db000e06dc1a680cb137e109417182bd1dc1032e407807110c626e40d980650882192c16883ba80e326e4083873b01a201c43a1802480e3032c4df81931382243415d880f035a0d6c38d84cf03720b0c124893d01a60cbc0388e4b0882157c4bd40cb8372032a068c1b909f6032e27f835d00462432032c9b9019626440c989c10c96001c032897b0ba2007449e830f101e06cc0db857702f626cc0a18443080e0e7c28b83b505d5032e4dc8007036e064c06589c1069a203c0d98da908861c5c38c87230d921cfc36d8249127a3b242cf897b1dc23ae432640cd801a2432065c5771365031e07182e7003d030e0c989c08157083421b85b513a609a440e40a5835606c41f44085834604a2037c32306b101b601b8281000e1dc201ac035006604bc09a813a806b37340558033010a05e40368de7090e0794061833b09161abc1cc80351c8608bc31485fb018e01bc28480a50295031e13c80c701dd00d61cc8dcd015600cc042817900da379c24381e501860cec15d890f09161abc01a86b106460d4c36e827903b208c4068863707be17ec19e80c7085e0c82063c345121d030e35781bb1db6314c11383230c5608f436e40ab9b9a00cc6f381bb05be12340a4848b06aa030c6e540a18a82009204ac115056d02361be815b06cd020618d802a80eb0d44022401580ea00540ab406782d6020202ec54d06c501360038802809710643878e3b07e50076197801d1dd20334026401d8e8637d416f801d000e06dc1978e3109b208440af810703023b7c22983c31c960534025842302460eac1048067011a01741498bc3187a115461f405d80ce023402e8bea811b022c145802a80cf00040458c0300bb00ac1b483eb10aa113c03d8d4e80a7014401d802b05123112028c05119fa0a4c0004051850e0e4a026c007036e031c09c401d800e01c40ac8742800f001c1df80db01ba06dc5f481c91e4639742438489003a1d0c0268053024e03e429280fb0b92004c090896d008901361df80dd0392122c2448f231bea001c06d804d00a205c40a7808d045e083c3ed832d07a901460db817f01b6037400e83bf0e86013411386170cad01361df801d0e86064c06e81c90912121c7918be91bea001c06d81b70a4a0144033805d02e2053c026822f041e02ac15e859f1a4a2e0c5f983371a41007639a81b701ba))) (q (ReplayFast.packedGroup 6 0x11442b282a904ae010c33980930f8d0126198846e805709240158331118500ae0c980e300ba00ac185887c805b0c8c197885304c220b2011c4c702160262010c26b12190026004802d077e0084024802e8043002401683bf004201b404f82cb082e009c0be802f121a018c4b68055036a008a010c0070e862fa40098027004100b6004806d0262009c23b82ec80130b2c01b802d0262038c1df8f0f0fb2009c17782ed005e00240dc812b045d00b60198037072a0efc0e4848709161cd401b8743005a0c8c071876104560792034c4bb10210196255818680c700943fd826911f10156182804d033101461698332809f06e400e832f030200dc034404d840608ba002c0330009012e0138539005d00ce774803280930c0403240338066373201ac4df00a500ce39a82cb009e08bc0268035066200cc02481e70095013e02680490596089c39a803500661abc1ac804b8292012a026c033025a01b402482cb0a061cd4179848d006a012e0bc870680930424019812f02761cd2016ce0b005900f601e820503b5011638780b911c100e60e78012805b3b6c3aa83570c520202002c039000a0b2c5c94005809600145f4804e800b0dbc026802d000a089c00b402d805a007c5c284a316660dd40b182250dc6113c6e3807b00922e240d28044805b01445ca802d009d014600f8051000a0134113828b16ee07340e240518526007a027cb91002601ba026cb6d170a2ccc03c84f9043a0dd42b586a90dbe1cb412b83c880970094024c5411722009c0aa404587862e3a021c6510095008e27380228083009c055402d8a2a00b2018c0f103c500be0b9802f0dae2432014c1730052093c12b890c8053009c2588041006200a400b80430f861d0c76d875d0f4a158c2824043808205cc014801704a218ec3a18edb10361ed42b1879e808300c40148017008218ec39884d480831f3c17987c280630d3432b4029805200be0b98251004900a600b80290cae243419785268053005c32b8331064615fc1b582610eb9009e006873480471dcc3e4402188d6105c486890f05de0b6c327802304d600842d581930f4a035c2d18243003e03ac3e38f7708661efa011c2db05de00cc3e1802307562e440578bf680471f0c16d82ef0066243400b854100360c5a010c1af081e150418a4003800a07e4001400f912a22e404b88988017109c03a4005800a2e5c00583cf174900160028085174a002e00580030a820092002c0050016000c59a8b830492127c0118ba10042003c01480bd004e2e9a011c005173e002c0018b35005e3acc36f86fd170602ec5ad8023009a0d8c04a803700da05d452c807f16f22e741428a5d038e2e9c1fc8b99011e36f2011c00b0006092459a802f00463aca007c107009d00161248021000a2cd41e18b9b00f60f445d2803106e900165c1802100522e9c25a8137000a003c03680e31cd201ac212896c801f2cd40058003093e0ffc3718dc70dc21bdc37486870d162e0c0148ba7049200bc0158b370506113c77d8b79001e2e6c02080d9078a179c16982d700fa2e92014c28516f201b4028402380460f0c5cd4023966a01ec018802280430084015806d16f200dc002810f009a2e0c07280bf050a2e9c25a856f02020f94023825c8043057c124800b0006127c59a80d303020f0c22a8b9a800b2e0c010802b000a00a4010802b04922e0c00584b5050604dc5bc8559008215c40c980910a4500c627b86df0dc6367c6e383bd07ee10a420140298042092404a813d1089008e1e88ba480433d945d2800b0142000a005cbe90056002c01083d30b8200a45d3402180162cd45f4802b1bea2e5c400801901d20e5c00d8b99174a0dd436f86eb00422e9c1458b7901fe008c5ad801500530a445c14023973e21945ce85611c310086074851501fa01545c1400b966a37d45cb8801003203a425583971c7213bc01f83ab17322d6c00d84b9173e01245d283750dbe1bac43283870ab62e72002c291174d000e0188d2500063ba40024003974600c469280851abe2ffc0108d4506ea1ba4343819117fe000c6ad807b00c5001619d80291ac1000e0188d25010a357c5ff80211a8a128c22080230056010c6b087cb0dbe1ba437186fd0d0e371c1df833b04222e8c3a280af03220f540028003001601cc0af8753020e07446ff80c51aa5010e01180279cba00aa011c0231ac200c469280851abe2ffc0108d4506ea1ba43438ee902c22e8a011c0311a4a02146af8bff00423514220839d043233842f98045089900865ff80311a4a02146af822d17460f346ad8027030204140108d610c3617cc05787b8804300c4692808517fe0f346ad83c11aa2009c01580231aa612cc0828181045a2e8c07981f30b7a16dc0538d550c32123c08983f507de20a401080f50119008e04e8022804f0f046a883cd1ab62ffc1168ba3004e00c469280851abe0924057808680632ffc0528d45015202b428b803101120f52018c0a51a8a02a4021802b0062379437480ad17461a1c1e181611ab502b6021802b05223ba46b040a98086357c1e8802b073a2ffc1e280a51a8a02a4374845c8153010c01580a51a8a3544018868704923bea052c3a1045a2e8c02182bb027a00ac088802b079a0e740c08828810f2ffc27b8f49010e1a1c6a9873d01ce1d146b04089974602bc12484a30786) (q (ReplayFast.packedGroup 5 0x9c42f40038006001403380010006009c00d802b090200a40268022800b089c0008003004e00a402a40038066009c39a800117d212ac400869f02aa075401f802f00960064027805104fa0ae417683ab1cc9000639a80030e86000439a800303720cbc00d84ff006e08bc0048007001a0bb46fa814100260aac24385cd010600c2001c033004e000c00280210002002439a81bb085a1ab409f80f7006e10e4017803c800b00040048005001a37d46ff80390765001600080090e6a1ab402e40038002038c00082bb0012034c39a82df0d5e000c009890d005e1c1c48780510182070414d86bf0da237d41d9837f01362412001c00100120172000c73500021d0c01980010e6a000c01081bb033e00bc629862b008d000e00180010e6a0bcc013856e8007000439a800b1db600340fd8003000a007c0fc8060801700bc39a83230002003c006802700220054005841d0722102c0b640158e6a000417982d300590046006832305e6093402b800500be00b2007c1bb1c5a067c37a8c530092089c0ed400380b6074a000c02f0e6a000427f81930ade0e0c315832f003a00cc76f8047002a01940064001805e006c39a803b045e009c0198051001e0034176801300060a9c02180250cb600440458053000207e403140258ade065401a8024801f009c01982df0d5e0b940078041121e1c1c0e08ec501810106134838c801f2434007800306160c7c4c4403b8e6a01441988033004e37d42b78041001a009413481f100d200ea020c02705760b7c02c8417084601041c6806b121e1c1c19e83f107b638ec022406b84d20092032c053000607e4045800100c70a4c5a1402d8f2e09a4437802d10e1016616f81bb030639940c580588073031401c405d828237d4243882a80b3180472c802f008d0136026817280ab01940b9403d807a05ca017c231005d00a61188028809f0f2c0b94049814605ca023c24102e5010e11c81728057009c01f402180260036017804310720084024805912160034015890f008e1424027844105fe0c344764047809221f2015c2e1008e21f2006c02b001a0082015c05500b20124010802b05da1d0c081405580b20084284802e80a314240b940498056012402888f7061600ac024805111ee0514486891d0caa057c41c83f101ae146a028c02b00921f3c12488cb121a00842848070809320e4013890f0ac6242a010c7c50042018a021c911005700ac01382ef107200ac0318193121a010c06b826b0f49010e01581931072018c16780768057242c01588ed049200ac02482cb118620e4013890f1bd2063439882ed00a2111c486850903be0bf42ea81730882) (ReplayFast.packedGroup 0 0x2e00045f480010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22799 : (runProg 6 (evenMask 217) (s22799,get4 s22799 0) p22799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h70 h82 h84 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4856 u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1048,Z6000,Z1048,Z1048⟩,⟨Z2203,(R Z6990 u70 70),Z2203,Z2203⟩,Z3203⟩,⟨⟨(R u65 Z232 65),(R (R Z5070 u84 84) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1289 26),Z6310,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u49 Z2518 49),Z7167,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3375⟩,⟨⟨(R u79 Z555 79),(R Z5266 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,Z6600,Z1496,Z1496⟩,⟨Z2724,Z7587,Z2724,Z2724⟩,Z3703⟩,⟨⟨(R Z722 u70 70),(R Z5695 u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1782,Z6817,Z1782,Z1782⟩,⟨(R u63 Z3037 63),Z7849,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R Z4657 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4901 u72 72) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1091 24),(R Z6068 u70 70),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u100 Z2276 100),Z7057,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z340 79),(R Z5166 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1362,Z6428,Z1362,Z1362⟩,⟨(R u49 Z2546 49),Z7331,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3463⟩,⟨⟨Z590,(R (R Z5311 u84 84) u120 120),Z590,Z590⟩,⟨Z1520,Z6692,Z1520,Z1520⟩,⟨(R Z2777 u38 38),Z7633,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3763⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5821 u42 42) u103 103) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6835,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z3088,(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4935 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1180 u88 88),Z6130,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,Z7102,Z2348,Z2348⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z437 65),(R Z5197 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1397 26),Z6484,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2598 49),Z7357,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩,⟨⟨Z617,(R (R Z5402 u42 42) u106 106),Z617,Z617⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6733,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u24 Z2872 24),Z7686,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3828⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6885 u70 70),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3117,(R (R Z4772 u72 72) u84 84)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5038 u42 42) u106 106) u112 112),Z162,Z162⟩,⟨(R u24 Z1197 24),Z6249,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R Z507 u106 106),(R Z5241 u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1427,Z6546,Z1427,Z1427⟩,⟨(R Z2668 u36 36),Z7441,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3633⟩,⟨⟨Z686,(R (R Z5503 u112 112) u120 120),Z686,Z686⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6774,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2958 113),Z7731,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3875⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5922,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2095,(R Z6930 u70 70),Z2095,Z2095⟩,(R u127 Z3163 127),(R Z4807 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1071 u81 81),Z6020,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2214,(R Z7007 u70 70),Z2214,Z2214⟩,Z3216⟩,⟨⟨Z249,(R Z5085 u120 120),Z249,Z249⟩,⟨(R u26 Z1295 26),Z6328,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2526 113),Z7172,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩,⟨⟨Z567,(R (R (R Z5293 u42 42) u84 84) u106 106),Z567,Z567⟩,⟨Z1504,Z6620,Z1504,Z1504⟩,⟨(R u113 Z2733 113),Z7602,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3724⟩,⟨⟨(R u15 Z741 15),(R Z5706 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1799 100),Z6821,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z3051 127),(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4914 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1109 82),(R Z6088 u70 70),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2295,Z7063,Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨(R u24 Z356 24),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1371,Z6444,Z1371,Z1371⟩,⟨(R u113 Z2569 113),Z7338,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3500⟩,⟨⟨Z599,(R (R Z5320 u42 42) u106 106),Z599,Z599⟩,⟨Z1534,Z6708,Z1534,Z1534⟩,⟨(R u102 Z2789 102),Z7642,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3774⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5839 u42 42) u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1859 100),Z6845,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3096,(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4959 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1185 24),Z6148,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2364,Z7106,Z2364,Z2364⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z447 65),(R Z5206 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z6496,Z1402,Z1402⟩,⟨(R u113 Z2623 113),Z7374,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3589⟩,⟨⟨(R u15 Z633 15),Z5431,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6738,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2920 49),Z7696,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R Z5857 u112 112) u120 120),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨(R u102 Z1956 102),(R Z6897 u70 70),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3121,(R (R (R Z4780 u72 72) u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5044 u120 120),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1201 24),Z6260,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2470,Z7126,Z2470,Z2470⟩,Z3324⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5246 u84 84),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6558,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2673 u36 36),Z7465,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3641⟩,⟨⟨Z691,(R (R Z5601 u42 42) u106 106),Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6778,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u26 Z2978 26),Z7762,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3882⟩,⟨⟨(R u24 Z975 24),(R Z5954 u70 70),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2108 u42 42),(R Z6944 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3185,(R Z4812 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z6032 u70 70),Z1076,Z1076⟩,⟨Z2238,(R Z7030 u70 70),Z2238,Z2238⟩,Z3223⟩,⟨⟨(R Z270 u38 38),(R Z5099 u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1304 26),Z6344,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2531 113),Z7302,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3437⟩,⟨⟨Z579,(R (R (R Z5297 u42 42) u84 84) u106 106),Z579,Z579⟩,⟨Z1510,Z6660,Z1510,Z1510⟩,⟨(R u113 Z2744 113),Z7622,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5735 u42 42) u106 106) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1846 100),Z6826,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u127 Z3062 127),(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4922 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z6106,Z1129,Z1129⟩,⟨Z2304,Z7071,Z2304,Z2304⟩,(R u127 Z3253 127)⟩,⟨⟨Z406,Z5186,Z406,Z406⟩,⟨Z1388,Z6454,Z1388,Z1388⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7343,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3524⟩,⟨⟨Z607,(R Z5360 u120 120),Z607,Z607⟩,⟨Z1541,(R Z6718 u70 70),Z1541,Z1541⟩,⟨(R u63 Z2815 63),Z7662,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3799⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5843 u42 42) u106 106) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1864 100),Z6876,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z3106,(R (R (R Z4761 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4995 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1189 24),Z6164,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u102 Z2382 102),Z7110,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3270 63)⟩,⟨⟨Z455,(R Z5211 u84 84),Z455,Z455⟩,⟨(R u26 Z1407 26),Z6516,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2635 113),Z7392,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨(R u79 Z647 79),Z5458,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,Z6746,Z1629,Z1629⟩,⟨(R u49 Z2932 49),Z7709,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩,⟨⟨Z934,(R Z5864 u112 112),Z934,Z934⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6917 u70 70),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u63 Z3128 63),(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z5055 u120 120),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1235,Z6280,Z1235,Z1235⟩,⟨(R Z2479 u40 40),Z7136,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3351⟩,⟨⟨(R u15 Z525 15),(R (R Z5254 u84 84) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1447,Z6566,Z1447,Z1447⟩,⟨Z2700,Z7567,Z2700,Z2700⟩,Z3661⟩,⟨⟨Z703,(R (R Z5637 u42 42) u106 106),Z703,Z703⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6790,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7773,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4052⟩,⟨⟨Z979,Z5968,Z979,Z979⟩,⟨(R Z2131 u106 106),(R Z6970 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3193,(R Z4837 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4892 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1084,(R Z6056 u70 70),Z1084,Z1084⟩,⟨Z2248,(R Z7034 u70 70),Z2248,Z2248⟩,Z3227⟩,⟨⟨(R u15 Z308 15),(R Z5135 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 (R Z1313 u18 18) 26),Z6410,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨Z2541,Z7320,Z2541,Z2541⟩,Z3454⟩,⟨⟨Z586,(R (R (R Z5307 u84 84) u112 112) u120 120),Z586,Z586⟩,⟨Z1516,Z6676,Z1516,Z1516⟩,⟨Z2762,Z7628,Z2762,Z2762⟩,Z3759⟩,⟨⟨(R u79 Z749 79),(R Z5750 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6830,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3079,(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4930 u42 42) u84 84) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1168,Z6124,Z1168,Z1168⟩,⟨Z2319,Z7095,Z2319,Z2319⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z423 1),(R Z5191 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1393,Z6472,Z1393,Z1393⟩,⟨Z2594,Z7350,Z2594,Z2594⟩,Z3563⟩,⟨⟨Z613,(R (R Z5398 u42 42) u106 106),Z613,Z613⟩,⟨(R Z1548 u90 90),(R Z6728 u70 70),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u127 Z2850 127),Z7679,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3813⟩,⟨⟨(R u79 Z787 79),(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),Z6880,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3111,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5010,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1193 24),Z6242,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2401,Z7116,Z2401,Z2401⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z481 u42 42),(R (R Z5219 u84 84) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1411,Z6534,Z1411,Z1411⟩,⟨Z2652,Z7422,Z2652,Z2652⟩,Z3618⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5491 u42 42) u106 106) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1655,Z6767,Z1655,Z1655⟩,⟨(R u113 Z2947 113),Z7726,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩,⟨⟨Z943,Z5874,Z943,Z943⟩,⟨Z1990,(R Z6923 u70 70),Z1990,Z1990⟩,(R u127 Z3152 127),(R (R Z4796 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5061 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6292,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2514 49),Z7161,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3357⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,Z6584,Z1478,Z1478⟩,⟨(R u49 Z2707 49),Z7583,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩,⟨⟨(R Z718 u70 70),(R (R Z5656 u42 42) u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6807,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z3023 63),Z7844,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4241 u84 84) u120 120)⟩,⟨⟨(R u24 Z989 24),Z5988,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2189,(R Z6980 u70 70),Z2189,Z2189⟩,Z3197,(R Z4847 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4857 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1051,Z6008,Z1051,Z1051⟩,⟨Z2204,(R Z6991 u70 70),Z2204,Z2204⟩,Z3209⟩,⟨⟨(R u65 Z237 65),(R Z5071 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1291 26),Z6312,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u49 Z2520 49),Z7169,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3376⟩,⟨⟨(R u79 Z556 79),(R Z5267 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,Z6608,Z1497,Z1497⟩,⟨(R u113 Z2727 113),Z7594,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3716⟩,⟨⟨(R Z723 u70 70),Z5701,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1783,Z6818,Z1783,Z1783⟩,⟨(R u127 Z3045 127),Z7850,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R (R Z4661 u42 42) u106 106) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4902 u72 72) u120 120),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z1092 24),(R Z6072 u70 70),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u100 Z2277 100),Z7058,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5172 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,Z6432,Z1363,Z1363⟩,⟨(R u49 Z2547 49),Z7332,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨Z591,(R Z5312 u84 84),Z591,Z591⟩,⟨Z1528,Z6696,Z1528,Z1528⟩,⟨(R Z2778 u38 38),Z7638,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3764⟩,⟨⟨(R u79 Z755 79),(R (R Z5824 u103 103) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6836,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z3091,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4936 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z6132,Z1181,Z1181⟩,⟨Z2351,Z7103,Z2351,Z2351⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5201 u42 42) u84 84) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1398 26),Z6488,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2610 49),Z7359,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3574⟩,⟨⟨Z618,(R Z5415 u120 120),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6735,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u24 Z2877 24),Z7693,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3829⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R Z5852 u42 42) u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6888 u70 70),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3118,(R (R Z4773 u72 72) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5039 u42 42) u106 106) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1198 24),Z6251,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7123,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3319⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5243 u84 84) u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1430,Z6548,Z1430,Z1430⟩,⟨Z2669,Z7442,Z2669,Z2669⟩,Z3635⟩,⟨⟨Z688,(R Z5506 u120 120),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6775,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2961,Z7732,Z2961,Z2961⟩,Z3876⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5930,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2096,(R Z6931 u70 70),Z2096,Z2096⟩,(R u127 Z3164 127),(R (R Z4809 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1072 u81 81),Z6022,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2217,(R Z7024 u70 70),Z2217,Z2217⟩,Z3220⟩,⟨⟨Z261,Z5090,Z261,Z261⟩,⟨(R u26 Z1298 26),Z6332,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2527 113),Z7295,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨Z569,(R (R (R (R Z5294 u42 42) u84 84) u106 106) u112 112),Z569,Z569⟩,⟨(R u26 Z1506 26),Z6624,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2738 113),Z7603,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩,⟨⟨(R u79 Z742 79),Z5707,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),Z6823,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3056 127),(R (R Z4734 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4916,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R Z6092 u70 70),Z1111,Z1111⟩,⟨Z2300,Z7065,Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨(R u24 Z359 24),(R (R Z5176 u42 42) u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1375,Z6446,Z1375,Z1375⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7340,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3505⟩,⟨⟨Z603,(R Z5324 u120 120),Z603,Z603⟩,⟨Z1535,Z6712,Z1535,Z1535⟩,⟨(R u102 Z2798 102),Z7647,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3793⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6846,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z3097,(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4980,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1186 24),Z6152,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2370 u38 38) u42 42),Z7107,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z449 65),(R Z5207 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z6500,Z1404,Z1404⟩,⟨(R u113 Z2624 113),Z7376,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3591⟩,⟨⟨(R u15 Z634 15),(R (R Z5436 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6739,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2921 49),Z7702,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3848⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5858 u112 112),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u102 Z1958 102),(R Z6898 u70 70),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3122,(R (R (R Z4781 u72 72) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5047 u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1202 24),Z6264,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2475 u40 40),Z7127,(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3325⟩,⟨⟨(R u15 Z518 15),(R Z5247 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1443 u90 90),Z6560,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u100 Z2681 100),Z7482,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3642⟩,⟨⟨Z692,(R Z5605 u120 120),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6780,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2986 u42 42),Z7766,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3883⟩,⟨⟨(R u24 Z976 24),(R Z5956 u70 70),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2121,(R Z6960 u70 70),Z2121,Z2121⟩,Z3188,(R (R (R Z4831 u42 42) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1078 24),(R Z6040 u70 70),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2240,(R Z7031 u70 70),Z2240,Z2240⟩,Z3224⟩,⟨⟨(R Z271 u38 38),Z5116,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1307 26),Z6348,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2534 113),Z7304,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3439⟩,⟨⟨Z580,(R (R Z5299 u84 84) u112 112),Z580,Z580⟩,⟨(R u26 Z1512 26),Z6664,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2745 113),Z7624,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩,⟨⟨(R u79 Z746 79),(R (R Z5737 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1848 100),Z6827,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z3063 127),(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4924 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1130 24),Z6108,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2312,Z7079,Z2312,Z2312⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5187 u112 112) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z6456,Z1389,Z1389⟩,⟨(R u113 Z2575 113),Z7344,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3525⟩,⟨⟨Z608,(R Z5370 u120 120),Z608,Z608⟩,⟨Z1542,(R Z6719 u70 70),Z1542,Z1542⟩,⟨(R u63 Z2820 63),Z7664,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3800⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1868 100),Z6877,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z3108,(R (R Z4764 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4999 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1190 24),Z6166,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u102 Z2383 102),Z7113,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z459,(R (R (R Z5215 u42 42) u84 84) u106 106),Z459,Z459⟩,⟨(R u26 Z1408 26),Z6524,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2636 113),Z7395,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩,⟨⟨(R u79 Z648 79),(R Z5461 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1645,Z6747,Z1645,Z1645⟩,⟨(R u113 Z2940 113),Z7720,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩,⟨⟨Z939,(R (R Z5869 u112 112) u120 120),Z939,Z939⟩,⟨(R u102 Z1967 102),(R Z6920 u70 70),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u63 Z3138 63),(R Z4788 u72 72)⟩⟩,⟨⟨⟨Z194,(R Z5057 u84 84),Z194,Z194⟩,⟨(R u26 Z1236 26),Z6284,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2509 49),Z7142,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R u15 Z531 15),(R (R Z5255 u84 84) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z6568,Z1452,Z1452⟩,⟨(R u49 Z2701 49),Z7573,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3665⟩,⟨⟨Z704,(R Z5639 u112 112),Z704,Z704⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6791,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7790,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R Z4093 u42 42) u106 106)⟩,⟨⟨Z980,Z5972,Z980,Z980⟩,⟨(R Z2133 u106 106),(R Z6971 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3194,(R (R (R Z4842 u42 42) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1085,(R Z6060 u70 70),Z1085,Z1085⟩,⟨Z2249,(R Z7035 u70 70),Z2249,Z2249⟩,Z3228⟩,⟨⟨(R u15 Z309 15),Z5136,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z6412,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u49 Z2542 49),Z7322,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3456⟩,⟨⟨Z587,(R (R Z5308 u84 84) u112 112),Z587,Z587⟩,⟨(R u26 Z1517 26),Z6680,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2774 u38 38),Z7630,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3760⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5817 u42 42) u103 103) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1852 100),Z6831,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z3082,(R Z4746 u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4931 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1176 u88 88),Z6125,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,Z7096,Z2326,Z2326⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z424 1),Z5192,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1394,Z6474,Z1394,Z1394⟩,⟨(R u49 Z2595 49),Z7351,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3564⟩,⟨⟨Z614,(R (R (R Z5399 u42 42) u106 106) u112 112),Z614,Z614⟩,⟨(R Z1551 u90 90),(R Z6729 u70 70),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7680,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3816⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5848 u42 42) u106 106) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1894 u38 38),Z6881,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3112,(R (R Z4768 u72 72) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5029 u42 42) u103 103) u106 106),Z141,Z141⟩,⟨(R u24 Z1194 24),Z6244,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7117,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨Z486,(R Z5220 u84 84),Z486,Z486⟩,⟨Z1413,Z6536,Z1413,Z1413⟩,⟨Z2654,Z7429,Z2654,Z2654⟩,Z3619⟩,⟨⟨(R u79 Z659 79),(R (R Z5492 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1656 u88 88),Z6768,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2953 113),Z7727,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3868⟩,⟨⟨Z960,Z5882,Z960,Z960⟩,⟨(R Z2001 u40 40),(R Z6924 u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3153 127),(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5062 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6300,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2515 49),Z7164,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨(R u79 Z545 79),(R Z5262 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1482,Z6588,Z1482,Z1482⟩,⟨(R u49 Z2712 49),Z7584,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3688⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5690 u42 42) u106 106) u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6808,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u63 Z3024 63),Z7845,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4243 u84 84) u120 120)⟩,⟨⟨Z990,Z5990,Z990,Z990⟩,⟨Z2191,(R Z6981 u70 70),Z2191,Z2191⟩,Z3199,(R (R (R Z4852 u42 42) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4858 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1052,Z6012,Z1052,Z1052⟩,⟨Z2210,(R Z6999 u70 70),Z2210,Z2210⟩,Z3210⟩,⟨⟨(R u65 Z238 65),(R Z5072 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1292 26),Z6316,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2524 49),Z7170,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3378⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5285 u42 42) u84 84) u103 103) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z6612,Z1500,Z1500⟩,⟨(R u113 Z2731 113),Z7595,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3719⟩,⟨⟨(R u15 Z727 15),(R (R Z5702 u112 112) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),Z6819,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3049 127),Z7852,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4665 u42 42) u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4903 u72 72),Z35,Z35⟩,⟨Z1096,(R Z6080 u70 70),Z1096,Z1096⟩,⟨(R u100 Z2288 100),Z7059,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5173 u42 42) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1364,Z6436,Z1364,Z1364⟩,⟨(R u49 Z2549 49),Z7333,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3467⟩,⟨⟨Z594,Z5315,Z594,Z594⟩,⟨Z1529,Z6700,Z1529,Z1529⟩,⟨(R Z2779 u38 38),Z7640,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3765⟩,⟨⟨(R u79 Z757 79),(R (R Z5828 u103 103) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6837,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z3094,(R (R Z4751 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4945 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1183 24),Z6136,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2352,Z7104,Z2352,Z2352⟩,Z3264⟩,⟨⟨(R u65 Z441 65),(R Z5202 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1399,Z6492,Z1399,Z1399⟩,⟨(R u113 Z2621 113),Z7360,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575⟩,⟨⟨(R u15 Z621 15),(R Z5416 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6736,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2880 u40 40),Z7694,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3830⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R Z5853 u112 112),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6889 u70 70),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3119,(R (R (R (R Z4777 u42 42) u72 72) u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5040 u42 42) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1199 24),Z6252,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7124,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5244 u84 84) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1439,Z6552,Z1439,Z1439⟩,⟨(R Z2670 u36 36),Z7443,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3637⟩,⟨⟨Z689,(R Z5507 u120 120),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6776,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2965,Z7739,Z2965,Z2965⟩,Z3880⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5938,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2104 u42 42),(R Z6935 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3166 127),(R (R Z4810 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1074 u81 81),Z6024,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2236,(R Z7028 u70 70),Z2236,Z2236⟩,Z3221⟩,⟨⟨Z268,Z5091,Z268,Z268⟩,⟨(R u26 Z1300 26),Z6336,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2528 113),Z7297,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3432⟩,⟨⟨Z574,(R (R (R (R Z5295 u42 42) u84 84) u106 106) u120 120),Z574,Z574⟩,⟨(R u26 Z1507 26),Z6628,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2739 113),Z7604,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩,⟨⟨(R u79 Z743 79),(R (R Z5732 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1817 u103 103),Z6824,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u127 Z3057 127),(R Z4735 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4918 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1120 82),(R Z6096 u70 70),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2302,Z7066,Z2302,Z2302⟩,(R u127 Z3251 127)⟩,⟨⟨Z364,(R (R Z5177 u42 42) u106 106),Z364,Z364⟩,⟨Z1376,Z6448,Z1376,Z1376⟩,⟨(R u113 Z2572 113),Z7341,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3517⟩,⟨⟨Z605,(R (R Z5345 u42 42) u106 106),Z605,Z605⟩,⟨Z1536,(R Z6713 u70 70),Z1536,Z1536⟩,⟨(R u102 Z2799 102),Z7649,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3794⟩,⟨⟨(R u15 Z763 15),(R (R Z5841 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6847,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3099,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4984 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1187 24),Z6156,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2373 u38 38) u42 42),Z7108,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z450 65),(R Z5209 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1405 26),Z6504,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2632 113),Z7390,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3595⟩,⟨⟨(R u79 Z645 79),(R (R Z5447 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,Z6744,Z1606,Z1606⟩,⟨(R u49 Z2926 49),Z7703,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3854⟩,⟨⟨Z917,(R Z5860 u120 120),Z917,Z917⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6899 u70 70),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3123,(R (R Z4782 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5049,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1203 24),Z6272,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2477,Z7134,Z2477,Z2477⟩,Z3326⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6562,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u100 Z2687 100),Z7483,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3647⟩,⟨⟨Z694,Z5606,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6781,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z3013 u90 90),Z7767,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3885⟩,⟨⟨(R u24 Z977 24),Z5959,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2125,(R Z6968 u70 70),Z2125,Z2125⟩,Z3189,(R Z4832 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4889 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1079 24),(R Z6044 u70 70),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2241,(R Z7032 u70 70),Z2241,Z2241⟩,Z3225⟩,⟨⟨(R Z272 u38 38),(R Z5124 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z6404,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u113 Z2537 113),Z7305,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3451⟩,⟨⟨Z581,(R (R Z5300 u84 84) u120 120),Z581,Z581⟩,⟨(R u26 Z1513 26),Z6668,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2750,Z7625,Z2750,Z2750⟩,Z3756⟩,⟨⟨(R u79 Z747 79),(R Z5739 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6828,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3071,(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4925 u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1141,Z6112,Z1141,Z1141⟩,⟨Z2313,Z7080,Z2313,Z2313⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z415 1),(R Z5189 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z6460,Z1390,Z1390⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7348,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3546⟩,⟨⟨Z611,Z5371,Z611,Z611⟩,⟨Z1546,(R Z6720 u70 70),Z1546,Z1546⟩,⟨(R u63 Z2826 63),Z7673,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3808⟩,⟨⟨(R u15 Z768 15),(R (R Z5845 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z6878,Z1871,Z1871⟩,Z3109,(R (R Z4765 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5005 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1191 24),Z6168,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u102 Z2394 102),Z7114,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u26 Z462 26),(R Z5216 u84 84),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1409 26),Z6528,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2645,Z7396,Z2645,Z2645⟩,Z3615⟩,⟨⟨(R u79 Z656 79),(R (R Z5489 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1653 u88 88),Z6764,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2943 113),Z7724,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩,⟨⟨Z940,(R (R Z5870 u112 112) u120 120),Z940,Z940⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z6921 u70 70),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,(R u63 Z3140 63),(R (R (R Z4792 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5058 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1261,Z6288,Z1261,Z1261⟩,⟨(R u49 Z2510 49),Z7151,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3353⟩,⟨⟨(R u79 Z539 79),(R Z5256 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,Z6572,Z1470,Z1470⟩,⟨(R u49 Z2705 49),Z7577,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3666⟩,⟨⟨Z710,(R (R Z5647 u112 112) u120 120),Z710,Z710⟩,⟨(R (R Z1735 u36 36) u38 38),Z6792,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7795,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u24 Z987 24),Z5980,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2134 u106 106),(R Z6977 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3195,(R Z4843 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4899 u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1086,(R Z6062 u70 70),Z1086,Z1086⟩,⟨Z2252,(R Z7036 u70 70),Z2252,Z2252⟩,Z3229⟩,⟨⟨(R u15 Z315 15),Z5137,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,Z6416,Z1341,Z1341⟩,⟨(R u49 Z2543 49),Z7324,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3458⟩,⟨⟨Z588,(R (R Z5309 u84 84) u112 112),Z588,Z588⟩,⟨(R u26 Z1518 26),Z6684,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2775,Z7631,Z2775,Z2775⟩,Z3761⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1853 100),Z6833,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3085,(R (R Z4747 u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z4933 u84 84) u112 112),Z88,Z88⟩,⟨(R Z1177 u88 88),Z6127,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,Z7097,Z2344,Z2344⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z426 1),(R Z5193 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1395 26),Z6476,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2596 49),Z7353,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3566⟩,⟨⟨Z615,(R (R (R Z5400 u42 42) u106 106) u120 120),Z615,Z615⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6730 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2860,Z7681,Z2860,Z2860⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5849 u42 42) u106 106) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),Z6882,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3113,(R (R Z4769 u72 72) u84 84)⟩⟩,⟨⟨⟨Z149,(R (R Z5036 u42 42) u106 106),Z149,Z149⟩,⟨(R u24 Z1195 24),Z6246,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7118,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨Z496,(R Z5236 u84 84),Z496,Z496⟩,⟨Z1414,Z6538,Z1414,Z1414⟩,⟨Z2656,Z7431,Z2656,Z2656⟩,Z3620⟩,⟨⟨(R u79 Z660 79),(R (R Z5493 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1657 u88 88),Z6769,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2955 113),Z7728,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3873⟩,⟨⟨Z961,Z5890,Z961,Z961⟩,⟨(R Z2002 u40 40),(R Z6927 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3154 127),(R Z4798 u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6304,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2516 49),Z7165,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3372⟩,⟨⟨(R u79 Z550 79),(R (R Z5264 u84 84) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,Z6592,Z1494,Z1494⟩,⟨(R u49 Z2717 49),Z7585,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3697⟩,⟨⟨Z720,(R (R Z5692 u42 42) u106 106),Z720,Z720⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6815,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z3025 63),Z7847,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4649 u42 42) u106 106)⟩,⟨⟨Z1023,Z5992,Z1023,Z1023⟩,⟨Z2192,(R Z6982 u70 70),Z2192,Z2192⟩,Z3200,(R Z4853 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4877 u72 72) u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1053,Z6016,Z1053,Z1053⟩,⟨Z2212,(R Z7006 u70 70),Z2212,Z2212⟩,Z3215⟩,⟨⟨(R u65 Z239 65),(R (R Z5081 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1294 26),Z6320,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2525 113),Z7171,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3380⟩,⟨⟨Z565,(R (R (R Z5292 u42 42) u84 84) u106 106),Z565,Z565⟩,⟨(R u26 Z1501 26),Z6616,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2732 113),Z7596,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3722⟩,⟨⟨(R u15 Z731 15),(R Z5704 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),Z6820,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3050 127),(R (R Z4669 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4904 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1107 82),(R Z6084 u70 70),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z2291 u106 106) u112 112),Z7060,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u127 Z3248 127)⟩,⟨⟨Z354,(R (R (R Z5174 u42 42) u106 106) u112 112),Z354,Z354⟩,⟨Z1369,Z6440,Z1369,Z1369⟩,⟨(R u113 Z2568 113),Z7335,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3498⟩,⟨⟨Z595,Z5316,Z595,Z595⟩,⟨Z1530,Z6704,Z1530,Z1530⟩,⟨(R u102 Z2787 102),Z7641,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3773⟩,⟨⟨(R u15 Z759 15),(R (R Z5838 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1858 100),Z6838,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z3095,(R Z4752 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4950,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1184 24),Z6140,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2358,Z7105,Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5205 u84 84) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z6494,Z1401,Z1401⟩,⟨(R u113 Z2622 113),Z7361,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3579⟩,⟨⟨(R u15 Z622 15),Z5417,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6737,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2912,Z7695,Z2912,Z2912⟩,Z3842⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z5855,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u102 Z1955 102),(R Z6890 u70 70),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3120,(R (R Z4778 u72 72) u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5041 u42 42) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1200 24),Z6256,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2466,Z7125,Z2466,Z2466⟩,Z3322⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5245 u84 84),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6556,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2671 u36 36),Z7451,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3639⟩,⟨⟨Z690,(R (R Z5591 u42 42) u106 106),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6777,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2966,Z7761,Z2966,Z2966⟩,Z3881⟩,⟨⟨(R Z969 u81 81),Z5942,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2107 u42 42),(R Z6941 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3177,(R Z4811 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1075 u81 81),Z6028,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2237,(R Z7029 u70 70),Z2237,Z2237⟩,Z3222⟩,⟨⟨(R Z269 u38 38),(R (R Z5095 u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1301 26),Z6340,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2530 113),Z7298,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3434⟩,⟨⟨Z576,(R (R (R Z5296 u42 42) u84 84) u106 106),Z576,Z576⟩,⟨Z1509,Z6656,Z1509,Z1509⟩,⟨(R u113 Z2743 113),Z7611,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3741⟩,⟨⟨(R u79 Z744 79),(R (R Z5733 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6825,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u127 Z3061 127),(R Z4736 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4921 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z6100 u70 70),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2303,Z7067,Z2303,Z2303⟩,(R u127 Z3252 127)⟩,⟨⟨(R u24 Z365 24),(R Z5180 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1381,Z6452,Z1381,Z1381⟩,⟨(R u113 Z2573 113),Z7342,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3519⟩,⟨⟨Z606,(R (R Z5356 u42 42) u106 106),Z606,Z606⟩,⟨Z1540,(R Z6715 u70 70),Z1540,Z1540⟩,⟨(R u63 Z2814 63),Z7655,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3797⟩,⟨⟨(R u15 Z764 15),(R (R Z5842 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6861,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3100,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4989,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1188 24),Z6160,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2374 u38 38) u42 42),Z7109,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),(R Z5210 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1406 26),Z6512,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2633 113),Z7391,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3596⟩,⟨⟨(R u79 Z646 79),(R (R Z5457 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u24 Z1617 24),Z6745,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2929 49),Z7706,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3858⟩,⟨⟨Z922,(R Z5861 u120 120),Z922,Z922⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6900 u70 70),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u63 Z3127 63),(R (R Z4783 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5051 u112 112) u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z1204 24),Z6276,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2478 u40 40),Z7135,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3327⟩,⟨⟨(R u15 Z524 15),(R Z5252 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6564,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2695 u84 84) u120 120),Z7488,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3649⟩,⟨⟨Z697,(R (R (R Z5635 u42 42) u106 106) u120 120),Z697,Z697⟩,⟨Z1712,Z6788,Z1712,Z1712⟩,⟨(R (R Z3014 u90 90) u106 106),Z7768,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3886⟩,⟨⟨Z978,Z5960,Z978,Z978⟩,⟨(R Z2130 u106 106),(R Z6969 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3191,(R (R Z4834 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4891 u72 72) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1080 24),(R Z6052 u70 70),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2242,(R Z7033 u70 70),Z2242,Z2242⟩,Z3226⟩,⟨⟨(R Z273 u38 38),(R Z5134 u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z6408,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7306,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3452⟩,⟨⟨Z585,(R Z5302 u84 84),Z585,Z585⟩,⟨Z1515,Z6672,Z1515,Z1515⟩,⟨Z2753,Z7626,Z2753,Z2753⟩,Z3758⟩,⟨⟨(R u79 Z748 79),(R Z5740 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6829,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z3073,(R (R (R Z4744 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4926 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1167,Z6120,Z1167,Z1167⟩,⟨Z2314,Z7081,Z2314,Z2314⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z421 1),(R Z5190 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1392,Z6464,Z1392,Z1392⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7349,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3553⟩,⟨⟨Z612,Z5372,Z612,Z612⟩,⟨(R Z1547 u90 90),(R Z6727 u70 70),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 Z2847 127),Z7678,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3810⟩,⟨⟨(R u79 Z785 79),(R (R Z5846 u42 42) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,Z6879,Z1885,Z1885⟩,Z3110,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5009 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1192 24),Z6236,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7115,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u26 Z471 26),(R (R Z5218 u84 84) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1410 26),Z6532,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2647,Z7397,Z2647,Z2647⟩,Z3616⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5490 u42 42) u106 106) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1654 u88 88),Z6766,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2946 113),Z7725,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3864⟩,⟨⟨Z941,(R Z5872 u120 120),Z941,Z941⟩,⟨Z1989,(R Z6922 u70 70),Z1989,Z1989⟩,(R u127 Z3151 127),(R Z4793 u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5060 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6290,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2512 49),Z7160,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3355⟩,⟨⟨(R u79 Z543 79),(R Z5257 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,Z6580,Z1471,Z1471⟩,⟨(R u49 Z2706 49),Z7578,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩,⟨⟨Z716,(R Z5651 u120 120),Z716,Z716⟩,⟨(R (R Z1736 u36 36) u42 42),Z6806,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z3019 63),Z7816,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R (R Z4225 u42 42) u84 84) u106 106)⟩,⟨⟨(R u24 Z988 24),Z5984,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2135,(R Z6979 u70 70),Z2135,Z2135⟩,Z3196,(R (R Z4845 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4900 u72 72) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1090 24),(R Z6064 u70 70),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2261,Z7056,Z2261,Z2261⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z318 15),(R Z5145 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1343,Z6420,Z1343,Z1343⟩,⟨(R u49 Z2544 49),Z7329,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3460⟩,⟨⟨Z589,(R (R Z5310 u84 84) u120 120),Z589,Z589⟩,⟨(R u26 Z1519 26),Z6688,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2776 u38 38),Z7632,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3762⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1854 100),Z6834,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z3086,(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4934 u84 84) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1179 u88 88),Z6128,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z7099,Z2345,Z2345⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z434 65),(R Z5196 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1396 26),Z6480,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2597 49),Z7356,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3569⟩,⟨⟨Z616,(R (R Z5401 u42 42) u106 106),Z616,Z616⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6732,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2870,Z7685,Z2870,Z2870⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1923 u103 103),Z6883,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3115,(R (R Z4771 u72 72) u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5037 u42 42) u106 106),Z158,Z158⟩,⟨(R u24 Z1196 24),Z6248,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7119,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨(R Z506 u90 90),(R (R (R Z5240 u42 42) u84 84) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1426,Z6540,Z1426,Z1426⟩,⟨Z2665,Z7432,Z2665,Z2665⟩,Z3632⟩,⟨⟨Z671,(R Z5496 u120 120),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6771,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2956 113),Z7730,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3874⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5918,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2083,(R Z6929 u70 70),Z2083,Z2083⟩,(R u127 Z3162 127),(R (R (R Z4806 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5067 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1287 u81 81),Z6308,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2517 49),Z7166,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3373⟩,⟨⟨(R u79 Z551 79),(R (R Z5265 u84 84) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,Z6596,Z1495,Z1495⟩,⟨(R u49 Z2719 49),Z7586,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3701⟩,⟨⟨(R Z721 u70 70),(R Z5694 u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1765,Z6816,Z1765,Z1765⟩,⟨(R u63 Z3035 63),Z7848,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4651 u42 42) u106 106)⟩,⟨⟨Z1046,Z5996,Z1046,Z1046⟩,⟨Z2193,(R Z6989 u70 70),Z2193,Z2193⟩,Z3201,(R (R Z4855 u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22799 ok22799)
