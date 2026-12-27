import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s31518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 882808885621522480) (lf 57349)) (node (lf 1269911) (lf 9297996768450533867548) (lf 1269911) (lf 1269911)) (node (lf 15637995657) (lf 122605479329812) (lf 15637995657) (lf 15637995657)) (node (lf 13282196222757368004648) (lf 7453331357280361742344) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1006739467) (lf 3490139) (lf 9002947957855609290808) (lf 1006739467)) (node (lf 11745452171) (lf 1117015860944044072) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 129755190755376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731837160) (lf 8560136003903971360780) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114909770817677) (lf 1080947483116503056) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407855654) (lf 8265123235300205346880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1062957277017636932) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 7305757411287486660628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462601) (lf 783709901133512728) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570860061) (lf 1044909887320743944) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 1062977068226936936) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 7674728331454972461094) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3359035) (lf 108857557303344) (lf 1089541)) (node (lf 4362346521) (lf 1080983767806066716) (lf 4362346521) (lf 4362346521)) (node (lf 14698537163) (lf 1004418176765280294) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 8117504215927661133832) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559947) (lf 3211625) (lf 9002920938456868274236) (lf 15944059559947)) (node (lf 26941189349415) (lf 1080969475362652206) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948559) (lf 122607492595762) (lf 16174948559) (lf 16174948559)) (node (lf 16846315699) (lf 6272640663966070390804) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 963849490866176016) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 1080987069696442446) (lf 3825655833) (lf 3825655833)) (node (lf 66526963769431) (lf 1099000917913403462) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 9002902902068126203924) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 7084369463003828371480) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 882810539720867852) (lf 532543) (lf 532543)) (node (lf 9445746397716005126304) (lf 6567707497755597504520) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249018081) (lf 1044926379995103270) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1099005860212703280) (lf 1613957)) (node (lf 319523) (lf 1135002771930857512) (lf 319523) (lf 319523)) (node (lf 14832722061) (lf 882798991828877354) (lf 14832722061) (lf 14832722061)) (node (lf 200119438647396) (lf 7748299120674179547148) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 10537246853) (lf 3506553) (lf 8707773037675025088580) (lf 10537246853)) (node (lf 1369121227842846736) (lf 8265006136212335362102) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102158438020456222074355730) (lf 1099000916973879352) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754148) (lf 9002776801278559600660) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85772108734610) (lf 8264979093723850162192) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524279021593) (lf 1117024664016584800) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733373595) (lf 114355585351760) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719085) (lf 8707908119275567382548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127537679366701088780) (lf 8043744270026546003992) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151800) (lf 1062926485121916940) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 9002758780282980319240) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8560118005998136262698) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541129293831) (lf 3293521) (lf 9003056040948131495986) (lf 22541129293831)) (node (lf 31339370061863) (lf 131954280759336) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970471896088716) (lf 105015977410608) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 882782497342357516) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 136347495456808) (lf 9003056050843736145988) (lf 13892968591)) (node (lf 7852204083) (lf 8265069188806141919290) (lf 7852204083) (lf 7852204083)) (node (lf 6241804309) (lf 891820491177246788) (lf 6241804309) (lf 6241804309)) (node (lf 2039929) (lf 801722103438393364) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 9298122862643030704144) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 1004406080123928584) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369885) (lf 1098993765584724050) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 9002812839971183280166) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939724) (lf 1116978477548240924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 846758098034458644) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 6936777487219280986120) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 828760191729549360) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548869) (lf 3506479) (lf 945859281344233520) (lf 548869)) (node (lf 1237135) (lf 8265006121918684200988) (lf 1237135) (lf 1237135)) (node (lf 15638077577) (lf 1044916484390510612) (lf 15638077577) (lf 15638077577)) (node (lf 16175145191) (lf 8117414143935113560072) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033517067) (lf 3375457) (lf 1044936275599753272) (lf 5033517067)) (node (lf 15771984011) (lf 1135043453861691432) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 860288695843356722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011597586640) (lf 7748515293456293724172) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936836693155233932) (lf 6420169578360718196752) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802102669491) (lf 9298167925027583557696) (lf 135802102669491) (lf 135802102669491)) (node (lf 103366625961301253300994070) (lf 1098986069003329604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1121531563521933496) (lf 8117414150532183326740) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715631349897) (lf 963853888912687128) (lf 101715631349897) (lf 101715631349897)) (node (lf 8389107741) (lf 1099000913752653832) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 1099008059235991647) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8707745999584586399782) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 114355115524144) (lf 1409392645)) (node (lf 6510092321) (lf 9298167905236374257692) (lf 6510092321) (lf 6510092321)) (node (lf 14698504331) (lf 1098983323579875366) (lf 14698504331) (lf 14698504331)) (node (lf 16040943819) (lf 990866690986934280) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206980094371930122) (lf 3178861) (lf 990895278289256508) (lf 1206980094371930122)) (node (lf 131403384971431) (lf 1080977171944161326) (lf 131403384971431) (lf 131403384971431)) (node (lf 1974481) (lf 1062972119552196658) (lf 1974481) (lf 1974481)) (node (lf 8121131123) (lf 7231871355800711905300) (lf 8121131123) (lf 8121131123))) (node (node (lf 14161436819) (lf 1134986279256391696) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 1135039061318139982) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 111057050468426) (lf 6510288921) (lf 6510288921)) (node (lf 9298289549712696230074) (lf 9002947938064399990804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 7084387477402337886232) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 1004411577950584844) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 7748299118475156291592) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 8707908129171172032550) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 9002839868166017318962) (lf 4765048839)) (node (lf 1368103) (lf 131953609588776) (lf 1368103) (lf 1368103)) (node (lf 14027366541) (lf 1004418177033715754) (lf 14027366541) (lf 14027366541)) (node (lf 16980484331) (lf 7674593209172499939340) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3391869) (lf 9002947964452679057476) (lf 1171471)) (node (lf 92487031319406406267060242) (lf 8265105215404137693238) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361344659) (lf 1004413780195098684) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 882786895388868628) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 7896071233846752313360) (lf 1677910035) (lf 1677910035)) (node (lf 136902151184537) (lf 105013293342740) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029609626) (lf 1044949469739343952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 7231889380094826070054) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736230924) (lf 8265123213309972791320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 860278798225293332) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 9002776794681489833992) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 7453367404769078444074) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 8560136028093227171896) (lf 9739988966106397196292)) (node (lf 57728185999399) (lf 131955220398120) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 122608700391472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 990868890009862156) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854089) (lf 131955220398115) (lf 1098992666073038928) (lf 26939175854089)) (node (lf 4094107669) (lf 1080987068354265146) (lf 4094107669) (lf 4094107669)) (node (lf 6241853509) (lf 909834883244310596) (lf 6241853509) (lf 6241853509)) (node (lf 66527500640313) (lf 6936804515414115024916) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 31337759285257) (lf 9298167898639304491024) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 891787499385962504) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 127550328922200) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 7453313359374526644262) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 8264925057125391384604) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 882810540257738772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 7231952413996934955016) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 1098976173398310960) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 1098981670956531760) (lf 1106053)) (node (lf 1826959) (lf 8043708243428550230044) (lf 1826959) (lf 1826959)) (node (lf 127556637982856) (lf 1098959680724262932) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016101) (lf 7674728314962298044424) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624254603) (lf 3490145) (lf 9003056044246666379320) (lf 13624254603)) (node (lf 1400973) (lf 9150404811357684154414) (lf 1400973) (lf 1400973)) (node (lf 1513262256791076880) (lf 1004406082942500914) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7718199347) (lf 936825694213242892) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 8264843985735028801552) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8265105228598277226574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1004418178912763974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 7674728321559367811092) (lf 8389615707) (lf 8389615707))) (node (node (lf 828746454143238280) (lf 1134990677302902808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685107357) (lf 1004396184787566604) (lf 12685107357) (lf 12685107357)) (node (lf 70925010280529) (lf 6789032397843495747592) (lf 70925010280529) (lf 70925010280529)) (node (lf 8658034785) (lf 936839987864404006) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 115454627168304) (lf 10000343173)) (node (lf 15100813469) (lf 819750793317302312) (lf 15100813469) (lf 15100813469)) (node (lf 14027415749) (lf 860285396771553322) (lf 14027415749) (lf 14027415749)) (node (lf 15772246187) (lf 9003056017858387312648) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940491) (lf 3342701) (lf 9003002003250161090620) (lf 9731940491)) (node (lf 1071961176664260750) (lf 9298122879135705120814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948497) (lf 882810542673657912) (lf 16174948497) (lf 16174948497)) (node (lf 8389566565) (lf 747678907909849108) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946361877) (lf 7895990169053459496976) (lf 1946361877) (lf 1946361877)) (node (lf 4362543129) (lf 9298140915524447191126) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 1044946177043005514) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 8707809040083765051412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 1080969473886257176) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 945832893937762316) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 828755793683021866) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 7674728338052042227762) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 963872580610506792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611397) (lf 1062972119015325738) (lf 15906611397) (lf 15906611397)) (node (lf 16175177957) (lf 9002758782482003574796) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 3539325) (lf 8707809066472044118084) (lf 9731956875)) (node (lf 133603213598867) (lf 1135039059707527222) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089990970752647314) (lf 122608163684412) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 81369766428692) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 9150449830861283524624) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475160) (lf 1004384089891045384) (lf 136351858475160) (lf 136351858475160)) (node (lf 68725987057755) (lf 1099000918584492112) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 828753594659766310) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223348365) (lf 1135039057694261272) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 105013292957716) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 909801896485978120) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 936842186887659562) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098951421956) (lf 3359063) (lf 7748515317645549535288) (lf 9740061028098951421956)) (node (lf 57727649128457) (lf 131955757334568) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967755) (lf 114362027737136) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911055) (lf 8707664920497642422284) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398537) (lf 5756068777307456864272) (lf 1098993765584666706) (lf 44533509398537)) (node (lf 1387141674337452052) (lf 7896134310629814681664) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 5973254165) (lf 945863680263340100) (lf 5973254165) (lf 5973254165)) (node (lf 113643749955258445145505848) (lf 7674674278363839266836) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84626873552489231146975240) (lf 702645107438092312) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150619963546) (lf 936823495659749384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 134148203995224) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 8707691956389057855526) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 7084369465202851627036) (lf 778267) (lf 778267)) (node (lf 15503909063) (lf 1004411578487455764) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 7748461248061741924360) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 909828284765110320) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 990899676335603760) (lf 1138823)) (node (lf 2214830097) (lf 8043744272225569259548) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 860288695038050342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624369291) (lf 3195235) (lf 8560172059089269456956) (lf 13624369291)) (node (lf 1941645) (lf 9150422825756193669166) (lf 1941645) (lf 1941645)) (node (lf 15101206735) (lf 1004411580500721714) (lf 15101206735) (lf 15101206735)) (node (lf 16443662515) (lf 1062926485121859596) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 783705503087001616) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8265123242996786741326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1004423676470984774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 8560172037099036901396) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378259) (lf 8264925054926368129048) (lf 1946378259) (lf 1946378259)) (node (lf 16980123837) (lf 1004403881369075724) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471083827036192) (lf 9002641686692668473352) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050865) (lf 945847187119161382) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1155205) (lf 3227973) (lf 129749620555824) (lf 1155205)) (node (lf 12953329809) (lf 963865983540641832) (lf 12953329809) (lf 12953329809)) (node (lf 14832722117) (lf 860290894329774122) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 6789068428839538032652) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731940485) (lf 3375481) (lf 891820484265033796) (lf 9731940485)) (node (lf 35737416622097) (lf 9150593962542034059310) (lf 35737416622097) (lf 35737416622097)) (node (lf 6107619411) (lf 101160975851576) (lf 6107619411) (lf 6107619411)) (node (lf 1135043461982863588) (lf 6789167512429386874900) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657363) (lf 9297942718657935556624) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639513) (lf 1135039061855010902) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357895706) (lf 1098989367538212938) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 1062930883168370708) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 8043708241229526974488) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 990868890211549196) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990887) (lf 6936723444023752441864) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1098971775351783466) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 9002920932959310135346) (lf 13355901063)) (node (lf 126456052433063) (lf 1135009369000722472) (lf 126456052433063) (lf 126456052433063)) (node (lf 1062970472298791108) (lf 105015306240048) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1974509) (lf 765688908372852748) (lf 1974509) (lf 1974509))) (node (node (lf 11745222795) (lf 3506559) (lf 1062957271447437380) (lf 11745222795)) (node (lf 133053390676114) (lf 8043645209526441345082) (lf 133053390676114) (lf 133053390676114)) (node (lf 7852466259) (lf 1062954528037240892) (lf 7852466259) (lf 7852466259)) (node (lf 16577880247) (lf 1098959680723877908) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 1080977169930895376) (lf 14429659287) (lf 14429659287)) (node (lf 33539064487979) (lf 1004400582565707784) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1004423677276291154) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872510601273245884) (lf 91265371078694) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730837) (lf 837755296490520604) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 828743699524943892) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1044909887320358920) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 990885382684606506) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10268778629) (lf 3227993) (lf 891813887195267128) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 131956025802792) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 14965997616) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 828739303156154380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 7084234350616960499728) (lf 1098999263142838360) (lf 79724190736521)) (node (lf 1387172460931514388) (lf 9298086860234290741312) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 7852498965) (lf 990899676537126980) (lf 7852498965) (lf 7852498965)) (node (lf 136905775456441) (lf 8560117993903508357140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252200188107210760) (lf 7600761203478323494936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 74773166751752) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 1062972122370768988) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 8560136018197622521894) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 7896044218846057807900) (lf 1319063) (lf 1319063)) (node (lf 15637995717) (lf 1004417076045676564) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 8707691939896383438856) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 990893079265738800) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 891816085010481200) (lf 90117)) (node (lf 1269903) (lf 7600923335263932383260) (lf 1269903) (lf 1269903)) (node (lf 15638077637) (lf 990873288258060308) (lf 15638077637) (lf 15638077637)) (node (lf 1621361843598311464) (lf 7674692286165279014920) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1812045835) (lf 3539291) (lf 945857082723811384) (lf 1812045835)) (node (lf 15772016811) (lf 1135030259721961512) (lf 15772016811) (lf 15772016811)) (node (lf 8191291231262545068174) (lf 134153237332016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1085498367919587536) (lf 8707709956493916209164) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 720655664502898824) (lf 9150269686876188377104) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 1080983770221985856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 1062957271447494724) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284712) (lf 7453331363877431509012) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520954912905) (lf 819738698689347608) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362575901) (lf 1062924286098661384) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 1062977062656868447) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 7748515307749944885286) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3391803) (lf 990900775847247920) (lf 872488965)) (node (lf 6509830169) (lf 9298140883638609985564) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 122606687289382) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 9002947931467330224136) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 3228009) (lf 8560226102284798001212) (lf 15944059559941)) (node (lf 91277957943850287122169870) (lf 9150449847353957941294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 990896933328093234) (lf 132506252353743) (lf 132506252353743)) (node (lf 16309182643) (lf 747678905225494548) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 1008885487810969616) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 9150593980134220103758) (lf 8120639543) (lf 8120639543)) (node (lf 53332287348761) (lf 936859779543466058) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 909808494495481876) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 8264961083723387158552) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 882782499154460684) (lf 516155) (lf 516155)) (node (lf 1153045214564843680) (lf 6789068426640514777096) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249018049) (lf 1062940778773020710) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1099008059235991600) (lf 1105927)) (node (lf 352291) (lf 864791188308672552) (lf 352291) (lf 352291)) (node (lf 15906463885) (lf 1004410480452206634) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091627) (lf 8707529812508821061644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246853) (lf 3539321) (lf 936856480538820676) (lf 10537246853)) (node (lf 1369129474381381648) (lf 1080969475899523126) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 133605361377491) (lf 882810542942093372) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105316) (lf 801722100888240148) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 83572884127876) (lf 1080966174814453776) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115288719513) (lf 1135039062526099552) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675210) (lf 122609505861712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 9003056024455457079316) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280084) (lf 8265105198911463276568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445602264933595545760) (lf 1062972117002059788) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315726437) (lf 6789167505832317108232) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 9002839863767970807850) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3342673) (lf 9003074055346641010738) (lf 13745036271621)) (node (lf 26940786663433) (lf 1116998268757737512) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472298741900) (lf 122608163455024) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7449731119) (lf 909804095509233676) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 131954280759331) (lf 9003074065242245660740) (lf 7600842263877932630150)) (node (lf 4094058517) (lf 8265105217603160948794) (lf 4094058517) (lf 4094058517)) (node (lf 7852417093) (lf 891820484734795844) (lf 7852417093) (lf 7852417093)) (node (lf 66528306077785) (lf 8560090972305744085012) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 1080983767000760336) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 882810539452432392) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441861148) (lf 1099000918718709842) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007711) (lf 6936804525309719674918) (lf 1007711) (lf 1007711))) (node (node (lf 8117414155484147122316) (lf 1134992876326158364) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504854511682) (lf 860290892853379092) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 7231925392399170682888) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 846774590507466800) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 103359999082544) (lf 90119)) (node (lf 1564823) (lf 1080969474154692636) (lf 1564823) (lf 1564823)) (node (lf 127557309087940) (lf 1044957719029415956) (lf 127557309087940) (lf 127557309087940)) (node (lf 16712016103) (lf 8560136001704948105224) (lf 16712016103) (lf 16712016103))) (node (node (lf 9597722763) (lf 3408225) (lf 1062950674377670712) (lf 9597722763)) (node (lf 102816082649227) (lf 6863008546213539004462) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 1004403883919212594) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 8707745985290935238668) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233928) (lf 6715317483540607893520) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107859607) (lf 1117024661869101120) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1099000917779185732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315186360) (lf 8560136008302017871892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6789122479188201341064) (lf 1008889885857480728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559227) (lf 666609717040283660) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 1099008066416705644) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 9002893904764476096550) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 990906273405468720) (lf 4630618117)) (node (lf 10805813401) (lf 1117024659453181980) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 1099000915765919782) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1044909887320686600) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206980094170578948) (lf 3195245) (lf 1044938474623008828) (lf 1206980094170578948)) (node (lf 131403384971407) (lf 8265105211006091182126) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712273) (lf 1099000916571226162) (lf 1712273) (lf 1712273)) (node (lf 8389599349) (lf 7305658332095684329492) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 6715398548333900709904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 8265123247394833252438) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 122609103208522) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 945837291514511380) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 1080966175351324696) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 909804096918732812) (lf 1564859) (lf 1564859)) (node (lf 876579) (lf 666607517547266056) (lf 876579) (lf 876579)) (node (lf 9482761497348356702400) (lf 9003056034351061729318) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 846774592386596914) (lf 9597689991)) (node (lf 30239724216359) (lf 1116992771199516712) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611409) (lf 1004423674591936554) (lf 15906611409) (lf 15906611409)) (node (lf 16980484331) (lf 747674509863337996) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 3416479) (lf 945863679793578052) (lf 3154255887)) (node (lf 102816619585683) (lf 8265123229802647207990) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 936852082962071612) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 909808493555744788) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 8043645186436697161744) (lf 1677910023) (lf 1677910023)) (node (lf 105565532897432) (lf 105015977697340) (lf 105565532897432) (lf 105565532897432)) (node (lf 9224371956382669815962) (lf 1062963868517261392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 7674611237864660615206) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86322065875085) (lf 1080987066072563736) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 1004393986301149204) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 828737101985349640) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 7674728333653995716650) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061023700435124228) (lf 3391829) (lf 8707709980683172020280) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 1117005965339246632) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 122608834625584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 1044912086343614476) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175837705) (lf 1008923977362178134) (lf 990907372917162066) (lf 26939175837705)) (node (lf 7852236857) (lf 9298167921729048674362) (lf 7852236857) (lf 7852236857)) (node (lf 7852499033) (lf 1004413780731969604) (lf 7852499033) (lf 7852499033)) (node (lf 113643749955258445950943288) (lf 7231952420594004721684) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48929945329673) (lf 1117024658647875600) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010609527555859234970) (lf 1004411577682149384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 127558314950744) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 7674674288259443916838) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1080959578549895196) (lf 778273) (lf 778273)) (node (lf 14430101703) (lf 882786897200971796) (lf 14430101703) (lf 14430101703)) (node (lf 15638257863) (lf 7305739390291907379208) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 846777889042399280) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 936856480001851440) (lf 1138821)) (node (lf 8191210140627507527822) (lf 8265069172313467502620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127557309087880) (lf 1099000914557960212) (lf 127557309087880) (lf 127557309087880)) (node (lf 16712081641) (lf 7748515291257270468616) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476787339) (lf 3514795) (lf 7674728343549600366652) (lf 11476787339)) (node (lf 1941675) (lf 9297978763947629002798) (lf 1941675) (lf 1941675)) (node (lf 184723389923344) (lf 882810542271004722) (lf 184723389923344) (lf 184723389923344)) (node (lf 16577896691) (lf 8117504218126684389388) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 1080949682139791376) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1080981572138221646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 108858027212870) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 7748515297854340235284) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302635278472) (lf 6862972505321892069400) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091067) (lf 122604942131212) (lf 16980091067) (lf 16980091067)) (node (lf 106389051217826615441096736) (lf 6936606350433440595976) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034753) (lf 8117504232420335550502) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122437) (lf 3547567) (lf 990907372917112880) (lf 1122437)) (node (lf 10805780625) (lf 837765192095219752) (lf 10805780625) (lf 10805780625)) (node (lf 14832771275) (lf 1004400584847409194) (lf 14832771275) (lf 14832771275)) (node (lf 9224444023324234301610) (lf 9003074032256896827400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 3285391) (lf 8707908141265799938108) (lf 10537246859)) (node (lf 1071961176664227982) (lf 8265123225404600696878) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16175079633) (lf 882806688410271800) (lf 16175079633) (lf 16175079633)) (node (lf 1024117) (lf 8560036929110215540756) (lf 1024117) (lf 1024117))) (node (node (lf 1946361877) (lf 8264925050528321617936) (lf 1946361877) (lf 1946361877)) (node (lf 8120705081) (lf 1080987070233313366) (lf 8120705081) (lf 8120705081)) (node (lf 51133398278219) (lf 1044946171204460618) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 9002956945263654748180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 9150449835259330035736) (lf 1286173) (lf 1286173)) (node (lf 35738222010417) (lf 1004418175020449804) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 9002677715489687502856) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 846770192460939306) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 8707746006181656166450) (lf 11208351879)) (node (lf 100617059360903) (lf 1008908577555300392) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832672909) (lf 1098983323848310826) (lf 14832672909) (lf 14832672909)) (node (lf 16175177957) (lf 765688905688498188) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 3383707) (lf 9002956971651933814852) (lf 9731956871)) (node (lf 102266796662930) (lf 9298276005921082507318) (lf 102266796662930) (lf 102266796662930)) (node (lf 8929206034056095482002) (lf 990896933999181884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 990873288056373268) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893331) (lf 9298023783451228373008) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 105012487651336) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332555816989) (lf 115455096979538) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 846767993437683750) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 9298275989428408090648) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 122605479002132) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 945830694041813000) (lf 1908965) (lf 1908965)) (node (lf 3293453) (lf 8117504234619358806058) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9731907719) (lf 3424599) (lf 882806687940509752) (lf 9731907719)) (node (lf 57728185999369) (lf 1117010363385823272) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300559) (lf 115461539381296) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 9002812825677532119052) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907356971112272592904) (lf 684626310882066448) (lf 9003002015344788996178) (lf 82209907356971112272592904)) (node (lf 1387172460931514418) (lf 8043708263219759530048) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 7852466197) (lf 1004418178778546244) (lf 7852466197) (lf 7852466197)) (node (lf 113643749955257345633878072) (lf 7748461254658811691028) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054144109948558278664) (lf 6420169582758764707864) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 1004417075240370184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 134155384815704) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 9002839861568947552294) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 1080963976596471836) (lf 778263) (lf 778263)) (node (lf 14430036103) (lf 909808494965243924) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 828737104132898824) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 936849882931986480) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1044942872669356080) (lf 1204359)) (node (lf 4362346525) (lf 8265105201110486532124) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 1004403883113906214) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255283307) (lf 9002893888271801679880) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624500363) (lf 3228003) (lf 8707746011679214305340) (lf 13624500363)) (node (lf 15906349197) (lf 9297996778346138517550) (lf 15906349197) (lf 15906349197)) (node (lf 16174948559) (lf 1004413779524010034) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 1098955282677694476) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 819734300642836496) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1080983771161509966) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 1062958370959122502) (lf 6510288983) (lf 6510288983)) (node (lf 16980599003) (lf 8707745989688981749780) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 1080959578281459736) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 860290892316508172) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942032) (lf 6124985639985762959368) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050849) (lf 8707809049979369701414) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 134148203937840) (lf 13221601413)) (node (lf 15100813457) (lf 1008901980485435432) (lf 15100813457) (lf 15100813457)) (node (lf 15906463941) (lf 1004406082405629994) (lf 15906463941) (lf 15906463941)) (node (lf 200118431989860) (lf 6936642381429482881036) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 10537279629) (lf 3408249) (lf 8707755023276515573828) (lf 10537279629)) (node (lf 35737416572945) (lf 1117024660661141550) (lf 35737416572945) (lf 35737416572945)) (node (lf 7718264915) (lf 105015709204536) (lf 7718264915) (lf 7718264915)) (node (lf 1135043461982863588) (lf 6936741465019331723284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657349) (lf 7084369458605781860368) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 9150593986731289870426) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439179) (lf 1099000918181838922) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 1098959680724205588) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 8265069170114444247064) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268019740704) (lf 1004423672578670604) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990891) (lf 7231871349203642138632) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 7674647268860702900266) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 1062947375842787378) (lf 13356032135)) (node (lf 126455515504774) (lf 963875879145439272) (lf 126455515504774) (lf 126455515504774)) (node (lf 990906280788394124) (lf 122607492284464) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16980484325) (lf 8560054939110678544396) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 16106455075) (lf 1098986069003272260) (lf 13892706443)) (node (lf 1089973376620322962) (lf 8265006138411358617658) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5973368853) (lf 1062972120223285308) (lf 5973368853) (lf 5973368853)) (node (lf 16577781975) (lf 6789203541226405904404) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 8043744265628499492880) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1004403881100640264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 1044950569250971730) (lf 8389402717) (lf 8389402717)) (node (lf 1056887) (lf 1098969576328527910) (lf 1056887) (lf 1056887))) (node (node (lf 6936696433977169445004) (lf 864776894657396764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 860288693830090772) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007269) (lf 1062924286098276360) (lf 2007269) (lf 2007269)) (node (lf 3457297) (lf 1044928579018358826) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10268844169) (lf 3277145) (lf 909828285704781880) (lf 10268844169)) (node (lf 10994736874783047434250) (lf 1117012562409111592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 120959097602096) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 8560117989505461846028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059469) (lf 7895891089861657165840) (lf 1099005860212703320) (lf 114908697059469)) (node (lf 1499191) (lf 8043744292016778559552) (lf 1499191) (lf 1499191)) (node (lf 7852302357) (lf 1004423676336767044) (lf 7852302357) (lf 7852302357)) (node (lf 141303956283625) (lf 8707691946493453205524) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84628054252200188107194376) (lf 8264843990133075312664) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311931) (lf 122604674023432) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 1098999268176199772) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 8707709970787567370278) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 8264979100320919928860) (lf 1319055) (lf 1319055)) (node (lf 13356277897) (lf 945837291984273428) (lf 13356277897) (lf 13356277897)) (node (lf 1621361843598311524) (lf 9002839845076273135624) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309863) (lf 1044936275599491120) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 909830483788398640) (lf 155653)) (node (lf 1564827) (lf 7896071240443822080028) (lf 1564827) (lf 1564827)) (node (lf 14027366537) (lf 1004423673115541524) (lf 14027366537) (lf 14027366537)) (node (lf 1621361843598295080) (lf 7748479262460251439112) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 2885787659) (lf 3277149) (lf 9002956965054864048184) (lf 2885787659)) (node (lf 12550758539) (lf 136355548954664) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 134148203995184) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837136) (lf 9002857861673805905932) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7674566190327676371080) (lf 9297843639466133225488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 9298140903429819285568) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 1062972120760156228) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 7748479269057321205780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349909) (lf 837753097467265048) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389140541) (lf 1062972116733624328) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1099005860212703327) (lf 1843423) (lf 1843423)) (node (lf 1827007) (lf 882796792335859750) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1098987168514752560) (lf 1409359877)) (node (lf 4362346513) (lf 1080987066340999196) (lf 4362346513) (lf 4362346513)) (node (lf 13893197963) (lf 1004423674323501094) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 8707809033486695284744) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 8560235109484052758588) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 9298023799943902789678) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085573265) (lf 1044940128856637490) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 6789149498030877360148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 131951059337232) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 9298167932724164952142) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882073) (lf 1004417079669555274) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250171) (lf 9002920916466635718676) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 1080963976328036376) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 1004410478438940684) (lf 516151) (lf 516151)) (node (lf 843877) (lf 6936642379230459625480) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 1098969576328855590) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 6936804531906789441586) (lf 2617319431)) (node (lf 417827) (lf 963870381587218472) (lf 417827) (lf 417827)) (node (lf 14832771269) (lf 1004413778987139114) (lf 14832771269) (lf 14832771269)) (node (lf 16175177963) (lf 9002677717688710758412) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155205) (lf 3187075) (lf 8560226106682844512324) (lf 1155205)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 882808887433527356) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 828743699055116308) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 9297996761853464100880) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 9298276029010826690656) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191345281055680184474) (lf 990906273606893648) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719037) (lf 9003074038853966594068) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736280076) (lf 1080981568514342936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 1098955282677751820) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 6936741458422261956616) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 8560136020396645777450) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 7231970454783723536440) (lf 22541666230281)) (node (lf 57727649128487) (lf 1135012667535654952) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 107764957872176) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 945832893065068556) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 131954280783936) (lf 1062958370959065158) (lf 1187857)) (node (lf 7852236851) (lf 1080981570796044346) (lf 7852236851) (lf 7852236851)) (node (lf 5570600981) (lf 1004411581708681284) (lf 5570600981) (lf 5570600981)) (node (lf 66528306077753) (lf 8707664924895688933396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 9298140877041540218896) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 882780300131205128) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305051) (lf 120952655151192) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 7231952430489609371686) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615890572) (lf 6862972507520915324956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027664488512300269574) (lf 846758100181942292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 9002812823478508863496) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 97862440861744) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 990895278289027120) (lf 155659)) (node (lf 1826967) (lf 9298023790048298139676) (lf 1826967) (lf 1826967)) (node (lf 114362498449544) (lf 1062972117538930708) (lf 114362498449544) (lf 114362498449544)) (node (lf 136905372803301) (lf 8707709954294892953608) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403029131) (lf 3440993) (lf 1098979471933505592) (lf 10403029131)) (node (lf 1053944579064422538) (lf 7084369475098456277038) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 53331750412305) (lf 860290894866645042) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 9002893890470824935436) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155217544) (lf 6862891436130552741904) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669479) (lf 1135039060378615872) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 936857580520210502) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410180968632) (lf 8707709960891962720276) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 720660063086346376) (lf 131951596208152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115557187741) (lf 1004384090159480844) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 891803991590617126) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 1044949469739221040) (lf 4630683653)) (node (lf 10805813393) (lf 1135039057962696732) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768011) (lf 105014769352746) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 1062924286098604040) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206980094371930116) (lf 3244397) (lf 1098981670956761148) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 1080981569990737966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16175079633) (lf 860290895269298232) (lf 16175079633) (lf 16175079633)) (node (lf 8389599349) (lf 7453232284685629177876) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 6862972500923845558288) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 1080983771698380886) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769369) (lf 990902975072010314) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 8117513229723985657876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 9150422813661565763608) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 936825694683004940) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 8117233999950018412552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 9003074048749571244070) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 8560136024794692288562) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 1135007169977434152) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832771213) (lf 1044940128319766570) (lf 14832771213) (lf 14832771213)) (node (lf 1941739) (lf 8560036924712169029644) (lf 1941739) (lf 1941739))) (node (node (lf 5301739535) (lf 3441021) (lf 8117513256112264724548) (lf 5301739535)) (node (lf 133603213631667) (lf 9150593966940080570422) (lf 133603213631667) (lf 133603213631667)) (node (lf 981902380672499858) (lf 1004417078730031164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 936830091722620948) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 8265006115321614434320) (lf 3691192343) (lf 3691192343)) (node (lf 136352328261814) (lf 860264503768612872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 1062972121565462608) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 8560054953404329705510) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186389) (lf 9150593950447406153752) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 860280997248581652) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 846751500763267080) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 882798991359115306) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061028098481635332) (lf 3424597) (lf 9002857885863061717048) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 981902372551442472) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644899552838074382) (lf 111063492804656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 1062926485121531916) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 131955757334563) (lf 1044950569250914386) (lf 44531361882121)) (node (lf 7852204053) (lf 1135039059975962682) (lf 7852204053) (lf 7852204053)) (node (lf 6241853461) (lf 936856481008582724) (lf 6241853461) (lf 6241853461)) (node (lf 113643749955258445950812216) (lf 7305739396888977145876) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48932092846101) (lf 1135039057157390352) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150620029098) (lf 909801897895477256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 129749620613208) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 828753596807315494) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 9297942725255005323292) (lf 221207) (lf 221207)) (node (lf 15503843527) (lf 1004410478975811604) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 7453313342881852227592) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 882806686598234160) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 945863679390810160) (lf 1204357)) (node (lf 1318945) (lf 1080977170736201756) (lf 1318945) (lf 1318945)) (node (lf 127557309071496) (lf 122606686961702) (lf 127557309071496) (lf 127557309071496)) (node (lf 1117024664621465828) (lf 882780299661443080) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3539297) (lf 882808886963765308) (lf 13624270987)) (node (lf 1548429) (lf 7084387489496965791790) (lf 1548429) (lf 1548429)) (node (lf 184724396580880) (lf 1004410480989077554) (lf 184724396580880) (lf 184724396580880)) (node (lf 16846332147) (lf 9002947933666353479692) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 9150287701274697891856) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 9150548944137946316878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 122608834773062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 882786896731209748) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302635262088) (lf 7084333434206809341976) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 139100906021021) (lf 1004400582834143244) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095537184) (lf 630578720528236552) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 8560226090190170095654) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 120952453791792) (lf 13221568645)) (node (lf 12953329817) (lf 864786790262095912) (lf 12953329817) (lf 12953329817)) (node (lf 15906513099) (lf 860288695306485802) (lf 15906513099) (lf 15906513099)) (node (lf 1941613) (lf 6124985642184786214924) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 3482023) (lf 9003056046445689634876) (lf 10537246859)) (node (lf 35737416622121) (lf 1080983769014026286) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206673) (lf 909828286174543928) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028083) (lf 8707610881700160389140) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 204821) (lf 1080959577744588816) (lf 204821) (lf 204821)) (node (lf 3825541145) (lf 9150593984532266614870) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961290) (lf 1062960569982378058) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658288700) (lf 990873288056700948) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 9298023787849274884120) (lf 33537051025421) (lf 33537051025421)) (node (lf 96716463925156082222497824) (lf 76972190007308) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 6567788562548890320904) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 882798990016774186) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 9002893911361545863218) (lf 13355835527)) (node (lf 127005875364007) (lf 131953878057000) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906414733) (lf 1098971775352168490) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 7231889365801174908940) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3441023) (lf 990899676335767620) (lf 11745239183)) (node (lf 133053390700723) (lf 7600923351756606799930) (lf 133053390700723) (lf 133053390700723)) (node (lf 6241853523) (lf 1004423675799896124) (lf 6241853523) (lf 6241853523)) (node (lf 16712130743) (lf 1044916484390125588) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 7896134284241535614992) (lf 10268893319) (lf 10268893319)) (node (lf 136352328261784) (lf 122604673695752) (lf 136352328261784) (lf 136352328261784)) (node (lf 8389369947) (lf 122609640079442) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 882796790993518630) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386137229) (lf 783712100156768284) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 860285395295158292) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 74772696662024) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 8560226092389193351210) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10268778631) (lf 3490135) (lf 8560172056890246201400) (lf 10268778631)) (node (lf 10920940896786378440712) (lf 1135024762163740712) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405666967751) (lf 122609640030256) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 6936804511016068513804) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 6420151563962208682000) (lf 9003056058540317540434) (lf 82209907429036952849072140)) (node (lf 11363716799950966112276) (lf 8265069192104676802624) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7852499013) (lf 107758515585092) (lf 7852499013) (lf 7852499013)) (node (lf 136905775554793) (lf 828743701202665492) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210772) (lf 6715317487938654404632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 945830694914506760) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 1044956066809110620) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 7231970444888118886438) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 9150404801462079504412) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1004413777510744084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 8117396129536604045320) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 945857082320945200) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1062957271447273520) (lf 1204363)) (node (lf 6509830173) (lf 1080981568782778396) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 882796792805621798) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 891787498916200456) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 9002893916859104002108) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 7896071250339426730030) (lf 129754989936780) (lf 129754989936780)) (node (lf 14027448465) (lf 936846585403932722) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 8560280119092047478796) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 837748699420753936) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 9150566958536455831630) (lf 4362543159) (lf 4362543159)) (node (lf 8120901719) (lf 1062972120894373958) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 9002893894868871446548) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 9150368770466037219352) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 846753702135431180) (lf 16980091037) (lf 16980091037)) (node (lf 1013431976714698912) (lf 6272559592575707807752) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249050817) (lf 9002956955159259398182) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1220741) (lf 3342661) (lf 1044956066809086000) (lf 1220741)) (node (lf 15101075617) (lf 131953072652328) (lf 15101075617) (lf 15101075617)) (node (lf 13624713357) (lf 882798990016897066) (lf 13624713357) (lf 13624713357)) (node (lf 200119438647402) (lf 7231790286609372577804) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 10537279629) (lf 3424633) (lf 7674755369545411149892) (lf 10537279629)) (node (lf 11215908654132681310224) (lf 1135039059170656302) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 63228026216531) (lf 122607895248952) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105330) (lf 7674611227969055965204) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 702645114753925252) (lf 1080963975791165456) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023593) (lf 9298167939321234718810) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139091) (lf 945870277333106768) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 8560280123490093989908) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 1080977170467766296) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197728441) (lf 1044940126306500620) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 747672310840082440) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 9002812842170206535722) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3211601) (lf 1098976173398622258) (lf 1122313)) (node (lf 126456052375686) (lf 981890277923356712) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062963874826322060) (lf 105015708942384) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941733) (lf 828739301008605196) (lf 1941733) (lf 1941733))) (node (node (lf 11745222791) (lf 16106676264) (lf 9003002007648207601732) (lf 11745222791)) (node (lf 4094107699) (lf 1080969476167958586) (lf 4094107699) (lf 4094107699)) (node (lf 6241804357) (lf 1098983325056270396) (lf 6241804357) (lf 6241804357)) (node (lf 16577781943) (lf 6936777493816350752788) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 8265105194513416765456) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 860290892048072712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 1044957723190165586) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 6789203551122010554406) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 1008892084880736284) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1876165) (lf 828743701672427540) (lf 1876165) (lf 1876165)) (node (lf 1876165) (lf 1098953083654111240) (lf 1876165) (lf 1876165)) (node (lf 3490065) (lf 1062942977796276266) (lf 3490065) (lf 3490065)))) (node (node (node (lf 684626317392527492) (lf 3359067) (lf 936849883469054008) (lf 684626317392527492)) (node (lf 10994736881380117200906) (lf 1135026961187029032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 122610311200816) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419314385) (lf 9002839847275296391180) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417976457) (lf 8043465042451602014224) (lf 1099008059235991640) (lf 88520417976457)) (node (lf 31339772796967) (lf 8265105220901695832128) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711205908) (lf 1044942878508122180) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 141303956283577) (lf 9002839851673342902292) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84122774184073) (lf 1080949682676662296) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124061) (lf 990866691188293640) (lf 4094124061) (lf 4094124061)) (node (lf 794719) (lf 1098999263142862940) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 7305793449980110340134) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 1080966175619760156) (lf 1564833) (lf 1564833)) (node (lf 15638077639) (lf 1004418175557320724) (lf 15638077639) (lf 15638077639)) (node (lf 13282196222757368004648) (lf 7231970428395444469768) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326247) (lf 1062950674377408560) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 936852081955274800) (lf 286725)) (node (lf 1826971) (lf 8043645193033766928412) (lf 1826971) (lf 1826971)) (node (lf 15637979273) (lf 1044940126843371540) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803303) (lf 846751502642413576) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033271307) (lf 3318163) (lf 990893079266000952) (lf 5033271307)) (node (lf 15772115115) (lf 138554572242984) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 134155384815664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 7674728317161321299980) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936828446616682632) (lf 702640709391581200) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 1080987068756918336) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 1098986074036666436) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 846758099712180244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 864774695634141208) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311901) (lf 1098953083654496264) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 1099005867393450088) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 8560172046994641551398) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 111056580591664) (lf 4630585349)) (node (lf 6509830161) (lf 9150593952646429409308) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 1044957720237375526) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 9002956938666584981512) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206973497100812292) (lf 3342697) (lf 9002956967253887303740) (lf 1206973497100812292)) (node (lf 96218744414351) (lf 8265069182209072152622) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843409) (lf 1062954527366152242) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 6936723450620822208532) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 1116971880478474256) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 1117024662808625230) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 1004418179181199434) (lf 8120967257) (lf 8120967257)) (node (lf 16846119099) (lf 936830092259754004) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 9150404799263056248856) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 891789698409218060) (lf 516143) (lf 516143)) (node (lf 876645) (lf 7231790284410349322248) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 8707854085975643488294) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 828760193877082162) (lf 4764803079)) (node (lf 1867908) (lf 1008906378532012072) (lf 1867908) (lf 1867908)) (node (lf 15906513093) (lf 936842187357421610) (lf 15906513093) (lf 15906513093)) (node (lf 16175177963) (lf 6789149493632830849036) (lf 16175177963) (lf 16175177963))) (node (node (lf 1286285) (lf 3219847) (lf 8707800059272789360708) (lf 1286285)) (node (lf 3959873587) (lf 8265069186607118663734) (lf 3959873587) (lf 3959873587)) (node (lf 133605092909203) (lf 1004410481660166204) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 846758097833033748) (lf 8121147495) (lf 8121147495))) (node (node (lf 85772108734596) (lf 7600923328666862616592) (lf 85772108734596) (lf 85772108734596)) (node (lf 136901614297241) (lf 1135043461646352504) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675162) (lf 1004423677142073424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 6789167522324991524902) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663780156267462668) (lf 9150548914451132366872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 1099000914021089292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 7674611221371986198536) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 9002857878166480322602) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79790579942186610048679940) (lf 3277139) (lf 846777890921480248) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 1008919572671741992) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 107758515421232) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 76971719917580) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175854093) (lf 1008919579315667022) (lf 1098987168514900038) (lf 26939175854093)) (node (lf 7852154901) (lf 8265123232001670463546) (lf 7852154901) (lf 7852154901)) (node (lf 7852417045) (lf 909834889686761540) (lf 7852417045) (lf 7852417045)) (node (lf 66528305946681) (lf 9002812830075578630164) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48929945346057) (lf 1080987065535692816) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 1004410478170505224) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 122610311200856) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 7305739406784581795878) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 7084333436405832597532) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 1004406080929234964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 6936804508817045258248) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 1044932977064558640) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 1044938474622779440) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 7896134290838605381660) (lf 1564815) (lf 1564815)) (node (lf 1044949476048404616) (lf 1098983322371915796) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175145189) (lf 9002857859474782650376) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476770955) (lf 3473761) (lf 8707908139066776682552) (lf 11476770955)) (node (lf 1548459) (lf 1080963977804431406) (lf 1548459) (lf 1548459)) (node (lf 184724396580942) (lf 846774592856358962) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852679219) (lf 7748569336651822268428) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 7084252365015470014480) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8043744299713359953998) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1004417079401119814) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 9002857866071852417044) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278484) (lf 1116976278524985368) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139101174472891) (lf 1004393985764278284) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555800657) (lf 630578717843881992) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067521) (lf 9002920926362240368678) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 1098992666072973360) (lf 9463472261)) (node (lf 12953329821) (lf 9298275991627431346204) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 122606955397162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 1098953083654438920) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940491) (lf 3309933) (lf 8560280145480326545468) (lf 9731940491)) (node (lf 1071961176664260774) (lf 9150548926545760272430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 1004406083345154104) (lf 15101206673) (lf 15101206673)) (node (lf 991349) (lf 7674593213570546450452) (lf 991349) (lf 991349))) (node (node (lf 1946329107) (lf 7084333429808762830864) (lf 1946329107) (lf 1946329107)) (node (lf 4362543145) (lf 9150566962934502342742) (lf 4362543145) (lf 4362543145)) (node (lf 12691900407449987498008) (lf 1004423676739420234) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 68727329366077) (lf 8560235087493820203028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 8265006119719660945432) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1004417075508805644) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 8559955857719852957704) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 801734195516145706) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 9002857882564526833714) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 864793387331960872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513037) (lf 1062954526829281322) (lf 15906513037) (lf 15906513037)) (node (lf 139104396091621) (lf 8707610877302113878028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 3506557) (lf 8560235113882099269700) (lf 5301985295)) (node (lf 133602945163411) (lf 1117024661198012470) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089988771729391762) (lf 1004418178241675324) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 945837291111579668) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 1080969473349386256) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120780440) (lf 666607518017028104) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321755) (lf 1098992666073096272) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345131228) (lf 9002776811174164250662) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 1117024659184746520) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 1004396185324437524) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 882780298319101960) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 8707746001783609655338) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098951421958) (lf 3539285) (lf 7674728341350577111096) (lf 9740061028098951421958)) (node (lf 57728186064937) (lf 1008923970718318632) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858300615) (lf 122609103093808) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943791) (lf 1098955282677366796) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398541) (lf 1008926176385433690) (lf 1062964968028831826) (lf 44533509398541)) (node (lf 7852236821) (lf 9298276008120105762874) (lf 7852236821) (lf 7852236821)) (node (lf 7852466245) (lf 1004417079266902084) (lf 7852466245) (lf 7852466245)) (node (lf 113643491687329514818043960) (lf 7453313349478921994260) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48932092846089) (lf 9298275985030361579536) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029082) (lf 1004413776705437704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 129757338239064) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 8560118003799113007142) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 6863008536317934354460) (lf 221199) (lf 221199)) (node (lf 13893165191) (lf 891794096455729172) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 7674674271766769500168) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 891813885987192880) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 107758045659184) (lf 1597573)) (node (lf 2214830105) (lf 9150512887853136592924) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 860285396503117862) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 8560172030501967134728) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3162467) (lf 8117450201319434911804) (lf 11476885643)) (node (lf 1941693) (lf 1080966176827719726) (lf 1941693) (lf 1941693)) (node (lf 1712335) (lf 891810589130145842) (lf 1712335) (lf 1712335)) (node (lf 16443662547) (lf 9002956940865608237068) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 9297861653864642740240) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 9298122896727891165262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 990900776048754758) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 8117450179329202356244) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 7895990173451506008088) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 828739303625916428) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095471648) (lf 8117197971152999383048) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050873) (lf 9002947947960004640806) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 127550328864816) (lf 10000375941)) (node (lf 15100813465) (lf 927837185984806952) (lf 15100813465) (lf 15100813465)) (node (lf 14027415693) (lf 1004403883382341674) (lf 14027415693) (lf 14027415693)) (node (lf 1639378441399517284) (lf 666609713886167052) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155211) (lf 3252619) (lf 9003074060844199149628) (lf 1155211)) (node (lf 26941189333009) (lf 1080987067548958766) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728595) (lf 1004418177973239864) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 9002758786880050085908) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 237589) (lf 9150368766067990708240) (lf 237589) (lf 237589)) (node (lf 8120639529) (lf 9298167937122211463254) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961242) (lf 1062972121162809418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 1044916484390453268) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 7896134288639582126104) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 122604942458892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 909820588183650346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 9002902918560800620594) (lf 11208417415)) (node (lf 100067236438150) (lf 1116994970222805032) (lf 100067236438150) (lf 100067236438150)) (node (lf 15906611341) (lf 1099000916034355242) (lf 15906611341) (lf 15906611341)) (node (lf 16980517101) (lf 7674611223571009454092) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892722831) (lf 3473791) (lf 1044942872669519940) (lf 13892722831)) (node (lf 133053122240658) (lf 7896071256936496496698) (lf 133053122240658) (lf 133053122240658)) (node (lf 5973368901) (lf 1044940129527726140) (lf 5973368901) (lf 5973368901)) (node (lf 16577880279) (lf 1062930883168043028) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 8265069165716397735952) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 860285394489851912) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 990907373118521426) (lf 6241869853) (lf 6241869853)) (node (lf 9335178535360133824700) (lf 936839987327270950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 819740897712603164) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 1004400583371014164) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 990866690986606600) (lf 1941733) (lf 1941733)) (node (lf 3375377) (lf 9002947950159027896362) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9731907717) (lf 3178841) (lf 9002893914660080746552) (lf 9731907717)) (node (lf 1400875) (lf 1008926169741606952) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 6376063024) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 7674674273965792755724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072136) (lf 6715299469142098378768) (lf 1044956066809086040) (lf 82209907429036952849072136)) (node (lf 1387172460931465236) (lf 1080977173152120896) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 6241689621) (lf 122608700555332) (lf 6241689621) (lf 6241689621)) (node (lf 136905775554745) (lf 8117396136133673811988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252196339615170568) (lf 7084252369413516525592) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575931) (lf 1004418174752014344) (lf 4362575931) (lf 4362575931)) (node (lf 16980353181) (lf 1062970465587028060) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 846767995316830246) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 7084387479601361141788) (lf 1319067) (lf 1319067)) (node (lf 14027382981) (lf 936830092729516052) (lf 14027382981) (lf 14027382981)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 101160975794224) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 873778601320824964) (lf 3506487) (lf 1098986069003108400) (lf 873778601320824964)) (node (lf 2214797329) (lf 8265123215508996046876) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 1004410480183771174) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 936823495189987336) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3178857) (lf 8560199080687033729084) (lf 1155085)) (node (lf 1433647) (lf 8265006131814288850990) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 1004418177570586674) (lf 15101206735) (lf 15101206735)) (node (lf 16846315731) (lf 9003074034455920082956) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 864770297587630096) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 9298140911126400680014) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 1098987168514957382) (lf 5973401625) (lf 5973401625)) (node (lf 16846315739) (lf 891794095985967124) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 9297942723055982067736) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 1004406080392364044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564941984) (lf 666607514862911496) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 990883183661350950) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 1098999263142838320) (lf 13221666949)) (node (lf 8265006124671490523280) (lf 1116988373152940072) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15906611403) (lf 882810541734133802) (lf 15906611403) (lf 15906611403)) (node (lf 1639378441399517284) (lf 7674512144379207122956) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1187981) (lf 3449251) (lf 909834882774548548) (lf 1187981)) (node (lf 1369129474381430824) (lf 9150422830154240180278) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 63228026183699) (lf 1062972119954849848) (lf 63228026183699) (lf 63228026183699)) (node (lf 136355885498596) (lf 8707628896098669903892) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 702645114753925252) (lf 7084387473004291375120) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023577) (lf 1135039062123446362) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139083) (lf 1004418179583852624) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 9003001981259928535060) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85835946946058649289785356) (lf 9150512885654113337368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 869299194305118368) (lf 1044912086343999500) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1089999768121016514) (lf 8707610875103090622472) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326211) (lf 828755795830571050) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3244369) (lf 9003001997752602951730) (lf 13745036271623)) (node (lf 1035927981531652230) (lf 1008911876090232872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472298791052) (lf 122607894986800) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2072813) (lf 846753699786522636) (lf 2072813) (lf 2072813))) (node (node (lf 13892706439) (lf 136347495235619) (lf 8707908145663846449220) (lf 13892706439)) (node (lf 3825623061) (lf 9298023806540972556346) (lf 3825623061) (lf 3825623061)) (node (lf 7852499027) (lf 1099000917242314812) (lf 7852499027) (lf 7852499027)) (node (lf 16577650871) (lf 7231925398996240449556) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 1080981567977472016) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 846751503112175624) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 1062972121699680338) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 7231925408891845099558) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 131951864643612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613957) (lf 1004403881905946644) (lf 1613957) (lf 1613957)) (node (lf 1892455) (lf 6789203534629336137736) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 1098971775352111146) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3391835) (lf 8560226100085774745656) (lf 1138699)) (node (lf 12550791339) (lf 131956428505128) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 127556167467056) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014928) (lf 7674692288364302270476) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697043081) (lf 8264825971336519286800) (lf 9003074085033454960744) (lf 114908697043081)) (node (lf 65424767508519) (lf 1080981571198697536) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262711091220) (lf 1044942872669577284) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 136905641238713) (lf 7231970434992514236436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094462613) (lf 9150287705672744402968) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107771) (lf 1004423672310235144) (lf 8389107771) (lf 8389107771)) (node (lf 778331) (lf 1099000919389798492) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 7453367402570055188518) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 9150422815860589019164) (lf 1826977) (lf 1826977)) (node (lf 14027382921) (lf 81370236518420) (lf 14027382921) (lf 14027382921)) (node (lf 1621353597059760168) (lf 7305757404690416893960) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3424553) (lf 1098979471933243440) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p31518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc61d58370a40f0eac38e8370a40b06940f052038f161ab439a5201845a02ec08442b3875e0aca8ffc3a9045e0efa8f8d1f123e947f62e38600a183187c31090c0a3f70abc8fcc6730cde16fa8fbc0eb11e547d6121808504f9168e25987a50b4547ce20a841108ea0fd2889c415222610421e3c7a9078d11c6217847108c547c689e87cca3df47bc6e580ed1cb947be07780f11b2147b67628dcb02d63fda8f5c03d027947a63b987690e15406e7aa826b2035479e0ac8514a3cb0eac34a869906e544be1e68621225e477a8f1c1f7040206328f0c3ab0d2a1a641b651df8486022413e483b910e20ea8eec1f70402064a8edc5dd0082091a8ecc5db0d75475e3a686bca3ab16dc2dc8728a3a716c42d98728a22f17dc88b51d1826e070a8e7c5270b2947361d487a9047a0f0a8e5c7a9095e16828e4c79d0ea9471e3d4823d0789471606a810887370e6c8e1c79d078947063c783b6a37f08e41e251bd8792172c1ed51378b9244da8ddd1a10f2e1e1a8dcc3d30b1616241fa41958f5206528dbc6f90e021e1a409c08904f504364628812820f04340fd8106a36b00f412341958b0a08f42d14191832207e40ca44d38252134a181c3a5060546ce01383db00d246c63e28836a3230e848c851af804e0f6a8d6c3d300aa03841fa51ab860e445a403c8d3100d46a644591a791961fa28d2c235234705640c951a18e321c5c2df519f8c5219da8cec3a90f460d141e3519b87520f1a8ccc5d10dfe18528cbc239021912162c580e1090946562be82292322165c8c9c82f1123224c448519184520eea8c7c157046a0d0c0c9518d8e2a067c1ad518b87561c948c3c6650f0d45fe2c383ab0e4e1e1a8bcc6a302520b5a0f2c6930b7e1b4435f41e383c607dc0f251778b5a461c31f48ad8bca01241f447c5918e1f123fbc66b0d091ebe3d785d3211112d625a91528f6f016c20847af8f5e37cc2ee907322ee1fdc83d83cd0b82175c84583db10721edc45688008e1b1c743c347098e1a1dac3845177804e45fa3fbc7f722fd45be0ba887190e2234c3ef47f78bb6423427d84f509c63bd48439083023e1fda8b5c72d0c7d212601180ed014d1fde2da85b309c645da3d7d1790fee176c84685c10bba41cc42488390f6e1ebc456907b013644c47df484987920f6c0158e79011a45aa3d7c61d0fee177483985db211a170431d83c900fe00742da85b311521ebc424841f0a62138c8b751898b5a461e45488c5112d45f621c907a9003187431d47f78fee16d40198801003d44c630f863a9003177483985db211a200477a811f09c6420a823c22b031d20062ee90730bb613ec84647f7a2fa175c84587f720ce1774839802b052a39e23fbc04f1eda1fdc1328ff68fef17042ed908d0086013c7b6805120f2178400d917d230e3efc30f872f0fee1ebc89847f78c3e000c12085b30fee2004128827d05ca0bec1ab82db208d461e8be85dd20e600ac1488e78a2fb45f47df85dd20e6014483c83cb0b82175c84583db10721edc45685db211a0a3c83391858e5e18f28bec04f1eda177483985d72116014483c82410bc20f2c02185db211a170430f917d0c3e090414a90671fee1cbc13282a10c72093c89388a8a3070f6c31f8839230322dc456517d9cf202141ed88350f5e20048be827aa2ff1774839517d85423fda8b9d173100145ee36f8163062945e62eb908aa2ef420c29d84d0a2eb21248b9c8c5106945c66f980eb1fed45be2689082a2db112473c516b879213ec77a801d002632ec65e83db09ea00ac01390871cf237cc0eb808b027e45a60c1817d0425459e36f81630a29459642488c50f99458e37a86fb0f0d45860dc80aca2bf053c364915d82f21bc48adc7e3112623028acc49b22af19a434251558cd60aca0a3c71b0a8d05060a380150281454e2c285a2a2a317b4344c30b0c83015c12e463d8c82169c31e46838d061db4344514f8c3a18fa406c16f0dce240a3d9c5c30e5e0b04405880d0f661edc45588a30c7216a42ff514d82360464109513fa27e1fda242c6750909452e1d78675056545261d782b08eb3162c33a84888eaf1d5c3b48758a26700240019132a28f162c24247fd8ba6176c87047c18f821ff2423c887108d21464288800a28b2314424483f8f5e20fa8a1c0070002178c1275141907e44fe462889ea27b2314400513b9082212a89cc0070006187c13d51378e5e18fa433c61f0c3a3f223dcc7b910cd44d600480010bc20f9a450c7b3114121063d98840a267187420e5131915218fa897c41d0f7a2012896c63f22572124428c8c511511fe646387f8855b0ebc15647bd8f7a2142894c7f9118e200a893c8c50fed44962f18600a247047c0a25121911e1f6e45a87daa23f05740b0801ea23b057c0ad801ea23705540a9801e878b0ea41e251198e36069c2a3511780b609721dcc3a107711b0e08e82d68d7b1b0c2d986bc958b2b14199831d065e292a562d117158a0c7c531511786460cdc5215115a22a445c19c83231341445e88a8ac5064226ca88ac333063a0cc44d349c78a52149c28d89c6a227125c1fa5111823a1a6416b510f83f208040f0510d8456055c0c9510b83f6080c0f051098ee21da40d2836ea20f1dc43b7805300ae084a59dcb3b0a4e14745954b3b9676146c5975105806e0512881c4d709d23cb2880c229076d) (ReplayFast.packedGroup 6 0x4aee0199252a5730cec15d83b4a56f1f8c41752b5833a1c44959c4b90a6d4ac63359148a55f19d48a442a58cc60a92956c5ed243d4aae6ea8dcf09de3772954c38b05b14a9e1048192a54b227444552a389521a0a1e3c3a9078d460e11b9182a54315cc2d0528b90761fca940c03d24a7174c123523d845e466a90cc04b009a084a8fdc5cf0c29473e11a919aa397006403e51c18b9e490a8d9c6690cfd46be1f58516a32b033407b51558f1a157c2ca4673856645543398614a30f19643fb5183894e454a8b5c1290d460b626edcddb0b96373a8b0c011003605128afc3af251511c61ea8470a25f0f248c15101875e47ea46cc3c92365235e292915e91ab499c91e48d38f22473a465c02922c123262e4916a87430e848ca48c787564a02462c57f24a522fe38c9186916f022489748b5875e4862459c5852395224e1d091c0910f0f248d748138c42204a440c7a70d090eee1d083ba85470e9c151427d848609f213dc24304f5165e2be859687c70f2c1f143e987960fa2182c3a5060909461208250849b0904126424f8482093a152c3a7054910761e6841c86030e941804279848609e2164c245059120ce1d09100876f0e841db43b587420ed21edc3c907b50f961e583e487cf0f2c1f344c1879e130229cc57f0a7111a62c184688a6b15fc29a4831906620c23f2c8330fc907d644981f48fdb224c3f64827912622023eec8930fb91f8e44987e2801f209c0074811904e20423eac8270fa91f2e41387ca8f77221c3dd4861910e21823e9c8870fa5215e45a885690db22fc4364817917e205a439c8bf10e5227646588c890ff232c43f486b919621aa411c8cb10451efe46987be90fb234c43e485591a62152410c8d3104120664698818910b22cc442487b916621ea42fc8b710bd213645b884c8fa322dc3e8485d918e2172405c8c710151fd646287f48f5b23143d64865918a21923b3c8d70ecd226e46c8766913323543b345ad913616b244bc8990b591fd644b85ac8fe722742d641f58fea07d23f8c7f303e91efe3f881f4801f1efc00747bb8f76003a3dac7b5001d1ec63d8800e8f5b1eb400747e9843a15f42cb888b11961fa40cd81c311921c4c39a888911a62084173835aa53f10bc237846286b70e8c1ad435d87460d7229bc57f0a6d142e2c0850a8a131604284450d8b021432236c58308d911ae2c1846a88370f3420d441f879a107a20cc3cd083116562be85948b2715f42c9510389e2440a935c22924d549461d59250828f161c0a345a38b0a168a908c3a924210f1e11e83c6a44f161491351e78b12479a909c3ab242548961eb9224a35717dc8d551918f2a46428efc62123bd4a7611c91c489a71a8c269518d87464632456c3cb115945561d79154a23315bc88c47fd8bba1ff2157c3af055d12262c584888a87161c2a1442f87aa10ba241c58b090512062c58480890f162c2434313875a0c4a18bc3ad062d0c661d6831889970f5c265437387560dca1b6c3ab06d90dae1d5836a899b0f5c26645198b12146228bc5890a2d14562c4851486230eb41884315875a0c521fac3d307e913461eb84d08a23162428845138b12144a1e0c3a907810f0e1d483c2877f0ea41df459f8b0a167a2a5c5870a95151e2c385468a8b161c2a245498b0e15222cec5850b39166e2c2859a8b4316142d0527187a649c2936c34724d948761eb921ca537176c8da439b845e0e6a8b3c58922cd45ee1d6917aa533174435d529782ea4a5644687e1917e1f82158c25704ba17c41585293a22e09742f68410a5231f9c0e1528f8956041a946c2ad01ba035403e528b823e45348f391aca513174430a92878b721aea3ffc8bf0ffd4a1601f813c90eb224c43a481d917e2072941c66b0d014a0613f836aa4ff06940ed527d84ae0964008927b8b5e091a93cc14124ef08bc1e25275846a0f12939c05324de096a327c6430c9e16fa3dbc04f0f6d49c602d85f707e949be06e80d9003d49b61d686d502ae0c52935c57d0f2a1652934ced3201a06dc7345267a4ce136427984ef1e25499e93384e709c63c52933cf2b09f6432a267c3d7099d49969328f8509f63ac2932c4f309de3aa2931c15924694986008825ca4bf086c1bc925d8336070a92dc4e72199496627d84e7219d495e3c885270aba491410e9255912a070c3f7c8330fdd48be114922ea4a7067c38a84b90a6d494638e836c8b3315f42cc524f8a4e1474537524d9d623ddc0db8e4aa49714ac293851d1385199e33386650b7d49261d681570621491e44688bd917e22f2922c57d043a15742ca524195fe12e45814dada48236b40dd81bd1b1936b66d681b71b2d490e2f68614a48336946c981b91c1148fe018807ca47b3c7486d84db21a548ee79f90dd09ca43ca267c6a3099d48e60d180b303b548de3cc86570ea148d62c486db07e2145a919cc131ac6139468550a79e1e429c272909ca46308dc0c744cf8252133a917c57d0f2a16548c983b8a45b0f5431885be86df0eac1b7522b83ee08040c552298066013c03e5227846e167a912c11f09a1488e018813f2443006c03e521f809e097290ec5870b12132a90dc5f50be21e1a90cc27f06d9485e115818aa42b0f5c08f84cea4271c741b751878f32461a908c79d0785483e1eb84cea41b1784023860100da482e45287c9910e1f22904c5ed04b1)) (q (ReplayFast.packedGroup 6 0x8c5d04b4d96c600ac5a647d198ca115464047c78f8e1f44a16544d8d0e04240778958a89744ec20e544981d6029aa1fc5e10bfd2f26a1f8bc8a88f1a5c90754458d2e16fa673c085010e30fca158ce6a2e745cc1ed544387560eb44a182c7127951061ed8839230218eaa1fc3ad075e49f2a1ec14f10de50ee8ad8174a873011c03654378b761aeaa00c165280150d634b9214a867004400d8142a8631d2c3604c17875a0ea460b542f808e05a4036542d810a029aa15c3ab075e50a6318809b0519509e30f87f4a653188420e481fa652207aa12c3ad07520d2aa11c46712b150862fb805b04bd507e9a681c2a83b05bc03643e38bc20f8aa0dc0890c42107aa0cc0870155505e0ed845303bd505634b86b8a8270eac1d682db82521a8c16d54118d0e113c340540f8b8618eaa06c69905a9502e04280aaa8131ccc31e51f58c3e47d2a03c69726bd501641d83daa807075c88254018dc20d3a9ffc5e127fb011c1f453fb823e050a614c72b03660e7a60bcc170699306634b9224982f1dc43bf870297934fcc60b8771075a1dfc1d493fb18520b9c1708bc9183246d41a686110e054fee9f98c17041607f41d683a92536176c5e4824705be00cc60c93f9831a0d2a9fbc03327eb176c12353f387560eb416a82d30b664fc600a8246a7df013c12b53ed870a224a9d9c1fb04064eca9f5c4c70a311a76350869ca70f007c9379386a66b033c99a53e98ed61dec34053e78066007a9f2c095011611729dcc227019a4ee42cc53e3817a08b40f053e1846a0efa9d4c1b10e4e151a96ec78d2751034e06880d3003d1f763cd92dc87771f741dd53df83361c4c1ad52a58726481a3d4c23d0f51441e3c685510b2d12d611d84b48d9b0e5c1e243058eda441c15941518d9a05441824737a54a1cda961d2c30b2921a61968868a7bb0cb40a686cb06094f260cd83810e264f229edc6c910de230444888750b3207a428553d982c61462984c22326114f5e111817890df1b243764869829a21a20d0c1a103b5048e0938123042521a63c882230a5a4c223f2c221070a1e3c19883b682e713f4434886f10fa1f9429b81ed02e54f561d581a504254f4e0d28370a7a3069c9e7c4270a914f365a0896b091a2c9a9e5c67501c2121a9d1c15127454dc69b883daa79320841ae53c7834a484a9e2c6990d7d1f9e0ce855723a10e8e0668219091a4c84129d12101e905c613f837081d3037412982b281cf066c1d1821901d206fc07380eb0fe21f840b840e98fd61f9c3f087bf01d205c29e1c04504a14e9633a93a4a783082418c53bf8262085c0e153bda722070a9ddc15b06214ee623493b790ae223a9dac0c7072248129d9c0c703b54eae2ad822327553a168088e8501d6383a9d8c11d05a54ebe0b18516a75b056428b53ab8a524ea62ca92a50e694e9e93782b2a74b038415953a38d9a0c0a9d0c4a703294e7e21481af0a914e7600d813ca73310849cc539b8356084a3d4c7a90b414e663b4876d272f15249cac203228d4e4e1c591c6838b4bac0e253918fda20929c7c81705f14e363f087f0a717171c1ed5389a5d61cd23f4c55f0fd14e1e1409148a70305648d7453986ba4e0429c53858fda47429c1c2c506294e064138824a6ff067429b537d840615229bdc4330a954c6e1c5931aa55f0384957537980564dde1ed9375814e1f5441e5373907a0f6a0ccc7bb100904be0978198a6e318049b7c8a1106d4db61479148a6d71964440536987d6121a999c3ab26654d9e0189219003d4d961f58480a6c742b478384fb21294d8690c807ca6bf174435f52d98e364b629aec6570d094d6e1f78482a67b08742948133267a49129acc157031d4b0611492c0a6af16c42dd86be90e721cc4465355a23644741a853538266070243fc87f11154d4603280f6a69f0ee40e2934d8fda20ba2bac79b0ae94d2e3cc86570fed4c6e98e827f078a07dc0fd931aa6931dd4978534783f60f129a2c2530596007a98cc19b26314d0e0d081a3003d4c661c09318a68308e48e1533f834e078299ed29502f54cee3b587730ea94ce63ea88b0a66f1b5c3c353358cc611a2999c72106de1a7634e8786a6631e9c1e2532f8cc60a8a94fd29f08c14cb63b682b2a65720bc994c8910b314c9e3de87f2a64b09fc9788203240d4c8e1c3878f07714c862af878d0b2d4c7e3ce9274a63b09fc3b4876d06e2080c978531ba5e21dd41b853198e260d7298bc7a525414c5644e882aa62704ec09c801ea6231e6c2538574a61f1ea42cf530d834e4b62985c49725ad4c262cc929502f14c1e45088aaa60b44842cc53038412062a980c3b7256e05e297fd11d062d4bf6067846aa5f71c9c2a541998332070a05cc6530b7d02be05c80af003d4be636681510a194bde32c8682a5eb08cc08152f382ae0c52978c27f22914bbe43e87e6a5db10bc22e52eb8fde2342974c0d524014b9e0fd820903194b960ab8316a5c7013c12d52e184b60c6296fc5ed04b515d611885750b414b762b885a0a54308c495052db8c6a118a96cc4210a914b2605e822d25914b5e2108484a5ab06c43938548a5a704cc0e152d187d6121c967c77b0a2d4b3605f8108a59705cc3f28882a593035c08447dd8fba20ba963c0d522914b160198246a58746a40e2480991222022960c795257a0ee295fc19102ae0d3295ed1930b2d) (ReplayFast.packedGroup 6 0x1a04011802b2916027c47680071a4e33cc5bb83fb088a34448998d3e800f027c10881ff000e1ef4695844502122fc46a140078b8600ac0048003000e33ac60f861d0c7622a48a287f50976107a3dec4451a4a07fc108809f0212170c01180010b0a162430e8bf116e60fec31d8d0f0bc2140c3de8b3297e3008c8998b8501de2d541fd8c6a970b16242c38d5c91db522c69b8d5f1a0a2e146b7844507f6353468e8bf10a06524225fc4bd291623b425f94cd1abe13646b754cda91e12f2a59c46729654dce3b7878108961a1a25fc8ed097a4c1460594cd08a24dcc64384bf18d14dce98284bd11da533460594d326e612fc69d5373a6e6534e228929b1a154dce0438c0b0b8e12fc2258d5107b603bc9ba44bf8b8e4dcc25f54cda536362a9bbc0eb26ed23b625e930518161e043b786350d025334a4594d311da4a6c6b148ed8c3a021c1e685c30b0a161c31d88a9115e45143e9841f015606cc2bc872b0b86162425c84bb11da45dca6ac5e30bc24a6ca6554d3a53634eaa66c7810ede18d43409305097a522ca668d271a4a11142718cea9a4b31bc04f82110b1207fc2c38d25021203bc6ae54cd9816170ca4594cd29a600fc2ee8246a9a7187404383cd0f021dbc31a86811816170c2c483db19e6307c346863b115245143fa841f097223b2a66c61d010e529e2c28587107a20e43ea94a6a983170c6a894cb1002119c45491450839529e8c080ab0c7e06cca52544d806248840a1521d8bc60114135824e9abb258c25c895e988b1ba49e64bf1a916357c2c4858b07f634746b78d5d08ce140c4db47f383b216142c394a6897f16142c387490af206cc055940b010e0a4c62244bda60a2fd425f84bd17f2119c5fc809f0f0208443b781ff0b1651345e944bd897a2fb40158c0b0b8e0f6c41c91810896200460644bd888a12f23dec8a9115620fc45083e90a4217ea25ec3cd181653443c0876f0b12161c2c58bf908ce1144606867f0b86187420e88e916362c4c42591450f7a0f7445088a90fe617ec31b868b097a1aa4370872b243a1ae479944bf97ea4c146058bf1298253345f684bf08a2303225fc58b0b1249c45e583fb16a20114135802329462ff41208087079a53442e1861d097e227c2ff44bf8f5a12fc3fa54cd97e2302c01585c707b620dc450858b0b1249c45e594d10bfe09945e954c197e207fc103809f2982076ca698bed181653545a88051299a46e460985af0b721d3436054d58056171c2c5858917e249c45e594d104d651e2a60cbf129822fb4a69c3fb16a2027c3c082110ede07fc2c3844508a22fe4082867f01da258aa60cc0b010e171c01583db106a451420f861d29823032a66c02b1816171c60083db106e2284a6886e30bf5530660085850b0e15e43a484ef182551e6a3c83daa60b530498294cd180953462c4858b0bc617845e594cfa4e22fc2a66cc13299313ac6005305a9825324a45930509aa13ac6b153059ae6137c6aa4ce5891a0334113930501ed307e2c4858b0bc6178460f927119c9308e2c4858b184649c468a54cb8b12162c61592711a415326a608d7f2916356426c8d66a98f138c6ac4c258b12162c2f185e1184a49c468c54c198164a6ca6054c589ba135467b54c3805602ac9b9c7d526e55306a43809f03fe081c6028bf503ba2ff429994c1181a170c30e913b228a22a431d54c1a98206f414b8be6a98316142c38a1f0ab6197c5114d87914217ea6b5c11d05b1302e6c3929b1815357628184672981302e6b58d87290e357426d8c0aa98316142c4858b0a522c42a59c0490bca0f9aa51c5890b0e133490e801b0b7246e26c3cd872966528c60554bf909a1072a59cd87291652cc6ae54bd878a0d52a5dc1d9028152e60a782230a461e34a5bd2970b2952d602891b8a96713646b554b188961052897c5cb225d52be2c3858b295b026c318842ea9570474a54c69905b1529e3a68578a94b1cac2bc54a389e635aaa50c5890b0e134aa4fc11d0285527634c86c0a937466c88a549983fe081ca4bc1dd052a077a997c0cf265d525618b82d4a92316242c5949516265244246895ea92308440ff848b292152562c285891665524603d8104a7db08a43ca87110aa20e149f693150e6952365db94912919524e150824ea923135ca458bb2a91f175c8da548d976e13c45c65405a80a2292a45c5890b0e5212a44c11d23d5521e34b921ca90b047c26644d387ae134a5d4c5d725892e3e5d49271171d520e39381b106e14c5e2569316a90308d41a4919aa8ff1284243547d8afa156c35588d328f7491c376470d8f321c32a3cd36f0bfd51de024824ea8eb17b4a34482390460d6aa39c77b0cfd46268c4863aa8e31c6c2a1546f81da02b2a36c087014d04561e7811501061eb2a35c1a70a951076043861d083951a6183825ca8cf1c743a854658bc21802a31c7f90f61518618382d6a7b31b7c9ec545f87ea014420a545d810e1874896841ca8b70a140d6836aa8af0eac1d481d928ad516629d922491871e4c1db88c30dd94d3e10d934ea8af1d341cf54558baa1b02a29c16b00d9514630f863e918720c446154378b6250da3e0c7c1107950ae130942aa81b0eac1d6940ca89f0eac1d693b0a8570a841d982bc857f0a8415f513b810e14cc20f51358c3e1874626942b1a6144ce2339133227644d25a6cb4d004e))) (q (q (ReplayFast.packedGroup 6 0x15ac96c4d6f8ada4c32459c2391165204e121881290671e544194499893235ba88cc5872231309e5938c269fab3f541508f94a98f07dc1018108a983171c44354a7810a187c13d5491807a07640a245bd8b7a447c00f83f30a2d52368a68144a903109406d8482a75f1b7c9d7547d8bce17a43c346cd845e1b32a17c52728f90c0e3658302a84f0e44a11c27f29054e6e2cb93b708d54e2e0d38546a6e708c42ce536f8ef61dd43528666a64f1c7c9935341840207e40ee5327834e130c2b68546a61f18a421753058c46173c2df52b780aa084a236c0cf0cc611b270fce1f1b2b365407680f11ccd36566ca80ef1ba9387e8148e1f01d63a42952c5e3049d47f694d91b50ba6305a8c4c69d05b145de2c580d70425343e2908d0e966b15f42c08b34a26704dc09a8976938f271c4e689c70a3e2cd26c3c399268119b633685be9adf159421093990b4207dc0fd85490eea451a1d0c7950741357e11e930e9abb1e5c3814d4d8b0e4e6a69bc7a32901349611783c29a3b146c462887f0b25343e3c8886e9a0b34eca578c5699ef0d0c0c74cdb8d321aea666c5db184700e41234b278bf21aa425d48e984fe4a92354c6a911d22c9a5dbc5b3048d2c9e5938d0b09e633da593c4fb09e235ca474c8e90d52521c67984f11aa923a635484e509b633da354ccdb27ee1e0466d84050ede17e461184510cfe10e42298bf907962cfc3be858b0e0633342e284f31a562edc6a18d6f08ce187420e8b270d5223a49934ccd9a762f1ca608d8a9847308ca438ccd1afe13cc6b34cdb97f20f842fc8cdb290e104c2228c239846356426d8d6699df0094a174cdb97f2333466d84f31ace2fe41f085f919d711142094cdb8f0208443b781ff0b1617e45c48d7f08a610e42288445178e041469d867f1aa203b4a114ccd89f213b46b94cc7a90e308e27684e11aa92fe62fc84bb17f2308a624c4e7097530ee08e814497f313cc26d8bf8984b04b425d4c0d83aa050259fcb3f181930868ed8410983f006c16b4c0d8bc2178c6114bf9a996521c5c74bf5895219fa59fc5e10bc62fd4a659487167e2e3c26b8c1e97eb17e427984ba967f17842f185f9290e2e3c26d84d5000e30942298b3e971f16242c58c2124e2344259fc5890b162e3a44bd1270f8518de2ea94308b5b156c58f44bb967e00e49fa8c3b182630ec6248c0b0b8a534459f84bb0f021dbc2208457089a2fd4606867f17f20f3430e8637112e16b46c346378b12162c12088e91796119ca6745ad8b5a46043558636989316242c3868d0d1e2ff42698bd698772cfc25d845725362cfc25d876f03ae1ddc2c285870af22f0e14a8750970b517c2054b3f800e2e34624948b176613645db48ed8486170ca1344bb8eee1dbc25d88ed167e4a6c3a74b3f91da12ec0038b3f17860a545c2929b18752f0e5dd8bc30e5a312694d8bc69887031c0a04c3b9b1635fc3998cde97e3006c0639104970b2e14396873117860a5466d4b85977635e4397829519a92cfe25d80070f021ddc3b781ff040e1a0459f8b8517760a5414883c519aa0dc4586837715d92cfe2c38b3e970b16145c24baf86622e460ba92b7076d2e162a78b4291db301425d8c0d000e2e343c0877704221dbc0ff8295052202fc5f3875517a6452434083c50e6612f65868abd057225b225dc00709760a64a468ba5088e2eba25dc00709760a645c644bb85260a5c24587810eee08443b7858903fe081c2c38371097612f4a4588ed05322e445cf8bb3172645240848687078a2fc4a558b95170a49041ac82b9152d2fc626f8bc691db11545dd44bd85322e9225dc2992919001e60585870b16001ca5784bb087e189c21a843b085e01fc5f888ed1896310c14b938b097a30ea5f8c09f0f0208443b7858503fe081c2c3802b19f633bc63481090d0e0a5c077896312ce07842a9891291db161c2c58627085e01fc21d8435087e302c4768d4719de0a5c9c58ccd097b20f43ea84bc91db161c2c58627085e01fc21d8435087e302c476938b107a1f54a1680ef052e02ac63181bd18f923b604f81ff040e33ec14b8cc703c206f447680ef18d123b604f821103fe19640848912897b06f405544bb8976300425d8007097a304c47684eb180923b6609843909de2fb225ec007097612f4a438bfd0872135c5f644bd897612f4a438bfc897b12ec26a8c048977302c476800723b612eca4594af097a34145f88ceb18912fc6a57868d17e233ac62b4d05a9161ddc1038cf30d1a1a446858c950fe60dc4a5544bda916170ca5784bd1886307c67982430c3e0f3c8c444bda95e33ac25e4bf1813e2fc2675c02b0b860f6c30f80850056529a25ec09f097a2fc462b4c6ba6de47f225ed48b09c6312225dd1db295e12ec6258c432916137462444bb8486476c60585c3295e522c6358d0519d633cc1e784bd115212ea675cc0b23b6522c6358ceb253613746b14d05a9aa302a675d29b1afd31ae63584f5298d31ae30f82430b8633cc60f8cfb079e1cb4346917697e31fcc14e48eda3b630344768d0496e700740a248eda916357c94d84e31b151ef60c38142897f20f43ea942c897b187c89e87f523ea1a443468357192a52ac68544bb9a0a44c46214009823a04f2003d305097a12fc015800726e6522c2288cf3089631a404f821103fe33bc08480ef1709001e60587810ede) (ReplayFast.packedGroup 6 0x1e349cd55ef87324722af6c793129d57ae15c8a8eabd3257c55682b915fd579e4b58b0b05722aeaaf2c94f2b3a244aaf1c9b112020ae44cd55e18a462aba72cc52d0a4a2aaa725ce4b05423962aefd19b03f20c5aaeec977064e25d2aedc2c72af54f263c18781024254aa04ec2850139129611d80d7094a0422414d3c91051576609a8176876f1e4c1db55d7828204aaaeac5ef07e9574e25595b8aba3035c24155b3ab662b741be8a0aab9f1e443c98b069f1b011c0228f8cab9b04a428a55cb845208741118976ab932c341c48a0aab8f18ac14655c58476454aa75c1f929d556d62d795b4ab870b8c82455c1961a282c1c08adca08b41b477482e7208956fe5068553160955beab8956e94030ddc1c18385140156f69db926aab7726bc10b8a089723053c5c851f3a3e617bc20855b9817e041aadbc29d06de0a32adac5b10ced4d362e594e0837f086c1c1959d269a06faad9c38306ee27f2ad8c383070a28b212fc7830eea1e043b6825eab5f0dcc1cf55ad811a022c10955ab8022004c071425fa436097aad4c2d9063104f608f813cab4f058caa98318ab37007409f558d83f256323efd59b0fbd5696294855d2a91568e40a82f2aac31ab43c89560ab4314b4a90543ba8761bc292bd29703da04cc92b559f87061f9aacec21b07060edaaacc55b2ab1549e1999526ab3706743df55998b7216ec33b55978aca151a9c2c22107062e441db81ed270a20ba975d2eb240556560a686cb2aa949563ca833124a9564e0fc8514ab230c54189815f04b5563e0a694b78f1a52daa90c78d0262157ca90558d84120422ac1c7750ef60b34ac18318a4ab0e0c92a558b86fa039aac4c1f70789556e2b0955aaaff1e2c10e957eab0f066c1be91d0a96f088c29481350ab652daac2d2950b29560e1008372893b08b406b80bd093a0422ac0d2470ddd55fe1c4957eaa43085c2ca888d11161f848d3952102e955fe2af86ad2ac355842ca557d8bce1852abdd3d10702066c9de5255844604c494b855d248a07b492a466d8ce219b2abcc1350d5e3bf2798cf3109ae3c6aabbc7830f0253b2abac331172308840988383172155ce01b813eaae30f5c1e98510aaa70f5c35185be815b088c2969553015a223294bc529044604cc94b9244aadf447c28b46a5858a1a92379c6970d7d1bbe379875b0ddd1f7625387dcaadb08dc2d1556b834e1342ab4c1a703b9559e08e9490aacb087448755638d6604dc27e5561911a222c45e889d0dda1d7c90155378a2e54dc288555f84460534aa4555d8e220674aadc73525d6070aaacc38523254c260a7878d261119463078650aaaf17742ed90e2917722ec3765555a8761bb2aa9c52d2aa31e442cc554f895a1a0aaa6c01d0036038aaa5c23d0b45552694b85928ca31944951554782c60c6239bc55f261a0e2439b55458eda1dec38140ad829a1f8445e817904e202b2aa1c3450e0955063c88a84908f211c1b0553f8f1a156c2ca553d8aca166aa9dc1f70a8d54e62af8387232554de0ae84d0aa6b053418147b180d61f143d855338a92150c0d5920ea57b1e5495e8832903f1e4440f48bb913a22ea40fc223103d4f7635786ec903f4f74296881eaa63539ca1f552f8d960cb4378552d87d619da9c6d38d02e954ae0928212aa53456c0bc55278706464aa92c1b103521342a3bc7c900d544860bc915b0dd9224e0b1831681e7448407943618bca51da0f4c1f90a2d079e09283608393086c1c38892838f08ec257810882f7071c0f381c882ef05ec0f48176aa4704dc92b552183da070a3f4c78d0fd1547e93891ad055953a62a58578a38b4714a74551d81361172a8dc32114850cae1958ac2aa3329841938a48aa2f0ce4542551596160c8c5615513aa260ce419189a4aa272b3c19089ceaa230d044d84df7aa2237dc1328db6aa2309c41318f6ea9d353a4084530184424c02a87d16b063154364c6852914fd542e2b5874eaa1306c41b9550780b6096a8d8d1b100e154162968900aa07178c90e913f0bfd540657b848d160d2d065a0852b0a4e272a5a0cb410a52273aa3dc6ad28f61662a7fc6ad10dd53f6365942e86c30d8416c54fb9606155458654f98f161ab437654f7809e013418c54f58f22088c2968598a9e74e3c4165129a252093a423c7fb108e22b2995c229265553c624f9152a9df0e3c16c516f8d961bb2286d16f0a1953b68a6813ca9d7082408154e981ae19da8c9d26b232620ca995c795265620caa73d20b00d50bc616282f0a9cb08e48cd53718bc64dc2085c49d0215538e09a8174815b1b2c37840a9815a000c05454e1804e01aca6fd1b1110d537692385989c633eac1318e30a9b7035415654d983ee080c08154d7804e011490e94d5912e01aaa69c22d03b553462f185ff113e2294893883b22860f6aa67c02b28f1533637086bc8f831f041ed54cb8c3a44baa3fce0f1bfa13ec6d24c1f860e307ca3453718b8e4dc2a1ec52528794f6e29093da88e318a423845bd8dae16f268ec54f1a3951be01583daa85f1e2ca1753b9804651ba9d5c48d27714c163c693aa8fd30dfc3f4524b8bce4c124e3d24b138d1c361d5870ca29f172c8a743058b86200206ec0dd06094ad62ab92b4a573087c95c48d38afa234a9f5c66928fd4f7e36b93eaa7a30e049ef53238ada4f42990c21b26454c3610e9320a5b3)) (q (ReplayFast.packedGroup 6 0x13ec2c1857d091e16cc2e085830afe216c42e9145106e0f6c001841b18aa35f2b54c4ef176948962c1857f244935f62208bf29ac301442054c5589de13d46b28d5328b234a2608c091003d232e047801e90c731546848d611822160c2bf96a9170e54ec42d8863228a1f54b568bc501da232c9128d38919710e44658d7cad5b11546c496ab087a34e2b55c5830afe187420c56a998aa3424b4c953b10b620fc62a8d0907c60fec68f43e38b0616041f15699880e3612912c0870835358662a8d091ac234e4912885b2a77160c2be848ea44b160c2bf91450832106c30e80871b1211545e24d6198aa342421c8d609ae3047c00f4d619afa3154684803f07a2160c2c0857d244a10a421384212a762c4488f8d7109aa3584261960587a20f74b02553b98aa342401f848b0b365a649b9859d0ed204f4a9d52259afa3154684803f091648946b8969926e604f426a8d60a44b35f462a8d090b0615fc2c0857d16562c64212803f1ae213546b0811f0b7a4892b53c04707c95a9634884c0ac7f007c09c807c98ab5a945e285830afa0a4414c8c551b12187c2e5863b2c7e123ab52cc8501de00ac2c1857d0922218c42e87d5106e46f46c48293285a3152b32c5772cc95a8e3ce83c0ad43187420f406b804601aaae8c3f92ba1489e3d09226ad3f4b142d792e2a57b08a495e569d8d6a1adc336569b875a1b543c340b98c8e02e2b4cc2370b394ef636d8516a633066c9de9318ad2f1a7c34d8786ad2b1b5c3c3869f0a315a4e37f935ead2317b412e518d858e4632b47c49510bf217c41c568d8d2a1a4c3c34cbd8dfe475a5fac5db0d810a963098bf4819f033c1524cbb997a32ec109465b8da21b3c2df464b8c96196a846d083211a138c839568b8dbe543ab44c34725c95a1e1f591af2d0b08242435165a8da459420e43bb844a019415d83bb01ed5a063059680ad071c6c38b87731aba1adca9b83f123415a0630891a0acff18f499c80a8acfb1ad46ae534f8da6145a038c2b5070e4d3a037c071000201ba887c5172ade02d4887567b947a249415c8a60acf340ec81f84e9203d189e313842eacef17cc3c3566f8d5e59ba7f2d03b05ca3f92b3ad1e303b9167e3d0859eace704ec09c83af24de084c0d19312ace3007c937804f056559be3598a88acdb08941dc563b82ae062ab19c69709955886b1990e0ac3f58ecb10961eacd715cc1189669894e1672b33c4f7202940ce80c903309ca3b4ab32c39d2cc7197c3ab56618eea1da4340565f8c12183c8d0550f82c64ebc8b393df2a1d597606381e2acb71dd43b486848c1b183430391a0acb3055c1aa4b27964e302ab2bc2372cab1e848a9565386921afab28c5cf0b6e18948db8614aa63011c2e182712a61593e13782651ec9590e0dc81bd1d8d2be61e9964295ab280c56a838115f159361bd8a2cac6b0aa4b1a564b8f1a2c32510c55d0a9e2882b16d62d14fd5926130826f1ef1591e14082ac9f2b09841378f94ac8b171ca37561d8b9651bab07c1d72c39555e2eb9556a5fb198c97e55078f4212d2449c6df11254f7e2fb9506a78f05749ef53238e464c8a1cac395278d444eb079112a3e7583c8f956438bde16fab20c7910b2958fe42e88aa897f12fc1ed563dac221b9c3749040aba310e4ae8563bac3e13bc2788ed8ab4f569c8b34f77a15609947bb46778302084a2f3c5e70ced58e61f593aeac6f235493384f109ae3ccaabbc0312aed58d602794d69d13139c7445633a1ea13947a15631a11209947b6562f8be209624e2c51b138958b658382b5156d58ae28f8a6eac33586453056299b963fec1358f50ac4f174cabe55a5843a04ccad244758bde11d433b554984465522994c0892651389e1508e26ac4b3bac77e84e31de5588e229874ea9af17c412d450f8a1e152a713c26b29ad384e70984fb09ca4212709d07709ce41c26d4ce131b4e36a42718db29c27384c27d84e51c4d384e70d84e71c25588681d84fb1da1587e80f901709e63b22b0ec0370279586e6ea903704d63d62b0cca5506f2277a7dbc61d1f6d585e23c919eabe7446c0c951b1910e009c8d855dd8d4657caae5c77b2ae2144426191f8ab7718ac33b497b92f656ea9dbd3b726690c96aee8324ab77572cadd561582461332aeec33f2bb93cb679684e31e2d584e73586e51cdd58467fb90370dca40ea9a9c21726a504160fc82090209583e1e983d1082125eeae58221043625eab06c0bf08b954b613f81a507220dc229bc711033a156429b432593ea0c944bf54f1846e53c29c8c5ef2a5946361be918d27221f9aa3dc79128f553763c8852129ba343ab05d53512a50d6e0778e7c86070c0c0f6835aac13149cabf56078e260dfc11495ff8d56149c2ad92dc9cef39dc0758deeabf345ac9ec55a180920942a94c14f2a5221baac5c3852bf14b4e2b092d2972314945c85535abfe243c1c0893e90470ce4ad0481b8262053419682c70336562ca9a87631046206ab02d2350b7d57aeaf5893cac070df41bf8a0cac0303340658aa6abff0dec1c3890cabfb129c2cd55db842e04c4aed4ad98e222b62503c551140d57ee552837f15292f0e3ba876d05322f0a9eec6cb27b957e61bf8adc8cb7196c2df55ebabd62b0a983c1350d6613f231cd3070c7103ce0798596abef12a497b55f58a563bd2af9c12909a107a60f49152abe3) (q (ReplayFast.packedGroup 6 0x2acc216886309d61c8c6a984c30b7e185c69983f90afe35d46968d170833011c1f28843109a10626bac25f10c621762be85830ad62172699c583012204fc559842d10c635a45c08d3309d635d42298451177e360c076802322c9354e2a582010a260fe468dcd6909b2356a659c1ab003d10b6559813f0b0615f447385811622097c04883dd10c6122c6598d69082613641f983f1085a356a659c3dd156610f409f85830afa239c2c08b1104be122c65984c3020a32d621385be820b16042be8583162248d4931860b020a26ec5918a6712ae14ac0328b7899670f7412f8ab307f2160c2be88e70b022c442888427092110b626284c30a7616fc216801f007e5af4b5f4ab384be218c5598b97972e13bc27584d919f214ec6784b9799ea138c27a8d530a763592559c5830afa218c42e85810afa160c588825f1566239c09f848b081a10542f583dd098619242df4ab38b0615f443183dd04be04fc2458415081a17ac2c08b1111ce1c8c2a1854b040214543698b230d565a14592413f90c60f74048825f2b26160c2be88e70b022c442bd86b10802315409f85130a222fec10081f904160574248854b085a4d9a358cab31ad104fe2c0857d0b062c4412f886307ba0244ac9857b09164ebc2058ac718aa04fc03c8031005e26ec53392ad2d7a499419496bf049614ec5539685075e572c59286ab0d622c8c8db8cb5196645d45cb413f90c60f7412f85830afa0244ac9848b081631542c08b11275e2b1c26188e72b8a08040ac911f137604fc68d8549085a16fc3058b2329e30cb45974c558b0615f4473871b0e462c9430594f0827f16042be8583162257140ac88630122097cac9848b08164ebc262853b2d0a2c9435586b11646182c320856d0b0615f44dd88630b02284c09f813324ca2fac5f98bef18aa22b2b42c56b04bd571643183dd0122097cac9848b081616042be85831622239c28b934f09222c8c3558b250c93109c2b5864908b1564e2c1857d0b022c441fd8407006a35a427584f309b235d46048d5b0ad615b409e8b2502b24d3ca78c6ab164534d63368481090e10ac10493bd0b7d2e0e2109146891f080c23d854a84bf160c2bf85810afa122c12f848f16562c64b5b8a6d8a261444104877b090d123e2bf858109162e0c2478a6d1661123e5c1825f0122218c2458d3525720fac24752b9acaa1b4cac94b8389165202327c64f0d092cbe2958b8284bf15fc2c0848b04be5a14597948116612cbe245825f0b0215fcb428a6d90c6256c3d086ab165d256e0ca85810afe2bec2c18b0f2b8a4a84a78895b143227041c396bb234e20ac95c8a6cad7715fc2c08583161e53c44e081f103d64b4ab42c48b04be024443185830afe34d41f596850d662c7ab42c48b04be52063cd85710b3534d60ca85830afe52040fc81fb046e08c428b934f0ef6121c5798b1d13722844099852b1a695206b2a91530ed61db43cd85172d0a123a559c4ef19fd097e24583dd10c615f42bf858316325adc9e58ab30b022cac9d78acb07ae5204b5a8209223e058424383df04be10340188a7704964992b5ad3bd235e1dec36b848126fb108c2df4bfba6fa33c427d8bfaa6fb138c9be559b8902120c3bd851984121462a9dc48109061dd4101854aa72b122c9ca543b8d662cda9cac56b22b94df62738beaa5f715ac59b515d8902120c3ba937c8a8b150c2a28775272935f60d892fa9aef126458b448f8b0615fc24747238e3e1c8c2df4d35867e2e0a68dc4fb17ff13e467c4b838eca07ac0f9875d287522ae3b281eb03e61d748ae485d8d662c9242dc0132b3512462f486d70b7d123e58e86ab163d024643184910b8a160c2be80910dc6123c42e8861115622942fd85a90c7502464318491012233d42c1857d2d6a123c694885d087222ac6b2872d0c7902462e2953b2d6a13bc42d885d107e20dc1f184fb237a221c271802100562ed469483d50122344c5ff8b791aa6047c028801e8923218c2488b831a0613bc6b64c558b0615fc6be405580aa0fd25c1c49110c634d45c1843f18a92e0e2e285810afa122c22d8b830dc613bc5d18ce9244a213c425887b1082217429783e31a3613cc26c816519c62d945f58cf1006204f42b685732d6d34d622b8c5598aa13bc2758cf898ab33d427a8d64970733d45da91751a5112462488b8308aa10ec5da8d29244a212c420885d1a362de41fd8c549a37160c2be96ba970735b4248c8630b0615f4b6384eb1aee114c21c8bc11a6a4894425884110ba0f8c2488d1b01da0fec5c156c788aa114421d88630b0615f42758bb91a5a4894425884110ba0f8c2488d1701da0fec5be56c584021452b61c7a10b355b065bc84f3169d5afe60184f31ac95af627584f917fd5aee0768490ad7321041f15175805648948ba83daad6f160c2bf85810afa2cac1f58b18a25b187489696aaad6b160c2be96ab091e5ace42e884aad63160c2c0857d16222cd4334879f0cfd5abe3cf86d30e0531561f18d1287bb0f742eb96af18aa160c2be8d032d625acc42d848ead674514b55844119d15ac662a96af10c616cc245845d19ea13cc26c8beb28b233c2b57cc5510c65ab667c84eb19e931564318c552d5313d42778d6498ab17042c1857d18aa00ac1ed883710ba123a62ac86309c631526bec843107e213441a841b00060f6a62ac8632d52) (ReplayFast.packedGroup 6 0x1604588857b0a2e07e4104820b02662cbc59186ff22c655dc5ee43298652299a28cc5830afa160458893af158e17e4931860b13762c8c09994f089870e5c998403b820a160c2bf857d163215b401d449982b2123e115818c8077024408285830afe15f458c8581162211fc24c848b11ce00ec23e93230b7e1b6c1ef83f12ade443c214848f08bd00ee991847d007602d488f96048933031c04881050b0615fc2be8b1908fe122c231847d0cbe1b02247c47d286111fe2ed8090838b071439a41058916041409f8499098611fc082876d0ed20244353876303e207ac3ae85810afa122c28c9399084235bc3a19147091e286c35c8b3703f60824a1a87a30dfa063c57e83dd1385146624c84c3020a02440f8875d0b0215f424585d90baa1da496b9399084235bc555854d0e86117450d8b37013e2ccc3d38afd00e229ba24cc4990985143e11c83be898704142bf85810afa122c261813f1655130e2c081050f4a15fc5968105091604fa23fc1050a1e1e94261847f0a31151639a9315076d14662c0857f165911fe08280910d2e1db43b5848b08fd143e26180910d2e04143b6876b0afe16042be848b165611fe1f5847e8987024434b81050eda1da42458421091d0ee698a83b8891f1204247914688ff1464243442d88420fac8ae442b868a3492082c48b020a10b4261857508fe130c216857109160414215842d0986143c2d0823709161ea42bf81f30eba160424c8afb2aea2702287c57f0b0214ac8a9859b046e159c4e044c381225334215447f8afe160424c8a1888fb1a5434b938a885b10ac37080910d7a15fc2be8581020a2cac048848b0ad615fc2be858116561c6c21095330d2e1512215c10501221a9c3b1857f0af607c40f5875d0b0215f423f8b2b11d62cd42618a1b026e10b41ba955b166e1c6cb4e86b50d6e1d342879533286a10ac5a4847c8a1f1c6cb4e86b50d6e1d340a39533040a10ac23ec1e50f0d06fe0f8875d063606240df80ed169d10b623f8581020a15f42618a1b026e10b44e18b350afe2cac048857b0a1e2d2c5f294350ade49b423e811d0466060c882895d16be03b45ce456f8afe15f42c08b2b1592444464782c715c606c4393836e88fb1b5493681570d3235ac0d88d7d22fe11f410944c986921322287c38907062cdc57e86b50d6e594c264c2350785130e082847f0afa160421689c3012215fc595822b0986132436086950afa160423f81050afe35bc59544c3834e44642b79435292d10b6082847f166a15fc2be8581165602442168a1b026a143c59b9119286a2d24261450f8e56160423f857d020a024459a842d143615fc59584c90d821a546b744c9812216042be848b0baa1744b588b32885b16042be842d15fa0ea409981b302ca1a9c3b181f103d61d740a084c308322cda261c5810afa23ac2bf8b2b0af61c6cb4e969b0f0e2b2437b832117b910b609981b302ca16042be88eb0afe2cac3b1857b03e207ac3ae842d166e1c6cb4e814106622d245ee86f70f0d11fe082857f0b02122c2cd849912b615c4598442d8d4e10661c483d087bb0e1c1e843d58da646ba082c3d5020a0824048857f0afa122c1ee88ef07d65ad42ec85d108150f7608281fb0916454a1eac3d5091610849b243d5820a08243bd847f0a2d0f462b0938925a50416048848b020a0f441ea869707af0fac53643d58ef60faca9b43d189164da212fc3d526f904162458b830eea122c08282010842143c24141058ef646ba048c48b04be0244a9e81050122097c1ee848b0ed61da4ab883d10b3a07dc0fc85490a8e48d42618cb487a3097c2b28090827f1db43b59686820b024412f85830b02041409f87a109322c5209fc48b012254f412f41058122097c43185830b02122c08286ab027e166c8a9856703f62e0c58b413f90c61aac048825f0b0616043cd8d76820b024412f848b0eda54f2048c25f10c6122c082813f172e1064048914707d616042be8669166502462c0857d020a10641f583ed07a20f5c1ee88630af6083c23f8091242a1a6c35786b3166a46ec59b409189160f7412f810507a20f5c06b842d0832218c048813f0d621004b6080f12c3d1066245810510c6097c09f8b970b0215f424084830ef608248d7939528750f46431825f027e2e5c082848b2a76122c431825f027e2e5c08285450a9a2fec09683dd0b0215f41e983eb07da1c8c247946b14364bec2c0857d03d635f48a38ae30ef619b4352957a827f0244431813f0832101c68d413f90c60f7412f8105084204fc048848b15662dd41fc84810906036c06f810507a2097c1ee866d09920f7c00f4b759ad213cc6044ab388420f4401f811f156645741f7801f0e464e7a559c11f007e15b40a2485d87d64e043bd8480885b16042be895d07d6130c69a441990c6097c0828421012216042be848b0a8a114c20c885d09b2356c2168b7490bb041404885810afa122c6b48b79085b0fe4ae880ed14da257220ccbb109b22ed209fc10504be122c1f6867108421202082c25f07ba218c2c185810afa122c588813f156610b4699841918aa48d4082820108a6152220ccab31a660fe42c1857d07ba024412f85811622239c09f842d10c615fc3918d53098616fc30b885d1a262de420c8d2890bb097c431813f09d6345c42e8b7c9a2f160c2be83dd0122097c2c08b1111ce))))) (q (q (q (ReplayFast.packedGroup 6 0x32c48fe8be903b606dc4f246a5852e330a349cbc9054230fa325d14d006252340a181cf22d119263248f3921b2139487746499e6213c426d90d08b37088411288fe8ad3192c3a841bbac8638dc0dd8e5e8acf159c2b487810ede122c3438c250eee07fc103859b05220a5466a8371078a077cad9459b8ace15a463e87810ede122c34382110b0a16240ff8bbb021203bc4b3864912bd15a66b3856919f6166c2788c048b3715a467d948b09ae35622b4c56709161e04108876f0b0a16240ff8569087a10ec5dd8d6718fa042434280ef12be146c4b345699a5e15a41fc8d190ace119c24587810ede16142c4858b0d0a1a4c589456988aa0fe468c856708ce122c10885850b1207fc2c58bbb0212101c5bf8d6701da15a22b3cd470ace12ec3528cfb0b3613943588d7e8f53090c35cc0850f59159e3528cfb0f5235e435c8d2f05322eec04385670b9a35fca438d5909ae359a2b3c29917764aec5bf80270acd1ea635c8d2f0d4a33ec95d8b7f0b9618743b2c887107246042e5863a8d731a9467d92bb16fe009ca578437086a312c5dd8d79010a172c2b3c5670af51ac6a438d588d4b1a942018c0a8d4b1a942028b7e8d4b1a941fb8d188d4b11245dd85f9097600a42238d7918fa1a6e07595308d272c84324c51b1acd166e27d84e3180a522c6ac457ba6ea221a2b4c9570a3625522b3c0eb18f911fe894827a883726341eec13113bd0c0e19182c70e261ab4ad1881910420c0a119c55f043a4b720f9c55726fd06fe2ab87e725de2312082c38f242502460fc919a80e31f7c0ba403b843a4b0a01ac0350122122c03881050aca06fc2ec859d0b3607dc3d094150075041604880710bb200d408287630b0615fc0f881eb0eba16042458b0f03e6065457986a70ae215cc58f8a1104660f748a9965513721dac35c83258d2e479a038c48b006a065408280910d4e1d8c2c1857f03e207ac3ae858100e22c3c57981f30a9a0c9458f82332caa2c742b98a11070e0f74aad854513721066096831b0653056491843258ae200d2119c237137208c41ee8a1083e7160c082857f091600d42cd87a5163501c62458035012201c42da85d50ba207cc19281f703f208dc194859b00761dac3b485490466131428b8463082a0fcc28c43298aca00d2192c48b064a00d20f9c48b006a07cc192c5650b3907ce04880710ba2122c0828583006a106420a805d032a280c2c08a0f0d4e1d940f581f30eba07dc11b89790652459c95c8325142e14ac89043298b02122c01a8419020a160c50784c50aca024403885d1091600d4205841500a217542da859b0ed2152428c84628467122c01a81bf032a041404886a70ec6160c0f881eb0eba16045788b1707ba26da038c48b006a10640df8195020a02443b1858303e207ac3ae858100e208cc5788329141d10662b4937286532c5c35383dd136e595c35e423381221a4c34b8695006a1454100959680e3122c01a8071037f1e6c2b3859a80e3122c04880350d721e84a9e403b8a8e1da42cd4035820a02442c185810afa2c4423f803b037e08cc4dd8159006a145434986d326bd00d62c0857d0b060414588809108fe00d41f881bf07f2239c2bf8b1909161a5c2df80710c921ae2038c5810afa160c0828b11012211fc01d803507e206fc1fc8a13080208cc4dd857f1632239c391857b03e21d7424586ff234a468c5338af503fa458c31486230cde192422c845d154e2c942a6809f00e108ce2c1857d1426059409983290dfe299c0a0833517b906fe2c0857d0b060414588841b0da600ec50980910d4e1d8c0f881eb0eba06fc34b967d23ce2c9420c89ba837f160c2be81050b022c4420d86d3006a0fc401d8a1308fe239c2bf8b1901221a9c3b1857b03e207ac3ae85bf037e26ec0998141169208cc59288bf164108ce1e8837507022b841439482837f160c2be81050b022c4420d86d30afe2c6401d848b23ce13140df8233082a15d601f8144846700c40a241bf806a06fc1fd857d0b0604142c08b11006a0fc423f88e70b7e15fc58c80910916192436041bf8b0215f42c181051622056401d8a13031a064411a8233026e2bd40df8956883716042be8583020a2c4423f80910aea080434d86be8653160c2be8b230b022c44353876503d607cc3ae841b06360ca456393c522f51a6e34b86930a2915d62c1857d020a11fc2bf8b1911ce1604588803507e21c8c04885750a8e193e2b586bc8aeb160c2be810508fe15fc58c88e70b022c4401a83f10e46024434b85bf279e024423f86970d7215f42c181050afe15ac58c41af835e32ca28cc02f182100d62be81050b0616045888091006a1a5c3498510806b15f40828583007611fc2c08b110122122c28c803502b24d3c35f40358b0615f42c08b11275e2b1c50986a70eca07ac0f9875d137600d41948b23083704cc2959554806b15f42c1858116224ebc56389bb0652284c2bf8b190da64d3c0ae8133250a2fbc5ee86ff0826302401a83e32ade210c03f8429109a106c5f9456f8da61e8c38545198afa04142c1803b142611fc473858116220244245840b0a3215bc0ac93ad269e1dac3bd86150c9e1ae22b7c47f020a160c2bf857d1632239c01d8a130916102c28c8723081a01742c08b11275e2b1c2fc809113760ca42b786d3164614ac455456f8b0615f44dd85f91426) (ReplayFast.packedGroup 6 0x181444f88a5227a449c41d808f1f220944182cfd105fe51bc748408f99aa02343de80010b8e181444f9127227a0f4c0288033003e0ffc1fd84f109d20c14047849504a23af4a018fd2892b3abca018f92860b171c30288a510760c14a378e48860b171c30288a51076227c893845d01360f6c01591430542395a046c3d300a200cc00f8cd50002171c3de8401060a309c7d185190c0a229441d946f1c9e023404584948a331b8c9fb8fac892b2f2427884d709d23ad47cd8cfd1f4d0c1666a83d300a200cc00f80010b8e1ef42f185ff114a20eca378305011e023404594d107b60a840168c4f1d7e31448b48142860b3a6427884ef1c864a6c74f400187fe0fec02883d3000212541828fce892b0fec0008f8905420ffc20086830f7a01441e98033003e32cc51e430585fe00cca8e801e85ff01441e9802f1195000617f8cd50f7a170c67385e30bfe228c8c083fb00a20f4c0198001003e026c18290be85ff1ef466a8ce70b86178c2ff889f227a449c12883fb00023f32128c2a10c3e4a94005827a800333543de85c319ce178c2ff88a32302227c89e83ff07f601441f083d30066007c03f80010a32023c433830504a23382000c5c30bc617fc4519181113e44f40008e8715f63f2c04d88012179000603f951d0b86178c2ff88a323020c144538811114a21843e9889f224e0004a074251854209ea000c0350c36186430f8e55187a03bc31e8493014e125416082c3015211b40008591070e216442b825110621d9c17f883299cf170c1fd805107a63e14019801f19ce18144519181060a3dfc04d8f4919f7187ca074ce78dc64fdc7c54ce1805e01441e98519003e023c7e44cd58f7a0ffc1fd840119aa338467d80b719cd33f68b4960e99f701441e993e699cf1a0c22e809b19ce01ec0e3950d147a3e841508fda99cf28f47ea8ce701de2492673ce4d0542396a670c3ff07f601441e9803327ca007a66ac3d319aa00cc9374cd5855a01441e980330502007a661c399263d32ce937964699630fd42db842e8f7b10041fd87bc981330241a88355165a08e48bb83f48ffb03bc0db80a8896b4b142d7803307fe01441e9818700fa1ff408f811b0232047425a8c0906a22cb44e34c0996920fd48bb823906961b5418c47fda3d6034c90047bd80664b142ed87bd0ffa30247c28f8724ca1364b27818727f63e0a604c26104ca41d486b84d909e6433c6618f188ffb176c3fe82651f151ef63de8c091f563e9413784d709e23dcc7ce8cc31d6d30261308265181232c487d818709ae050c08f90f48f7b13bc27187bd04c209943d78cb321da330e0c393fa8f7b49947d08f9904de047c3de8f6c996b13cc8704cb389de13ec79b4cb19e8613c487d4c938dc63e2a647c3d3055e4abc15687f90ef65754263926e896b0654a8384b506a61dac18c4c6b805603bca1647f98b761fe2632cc6b18c931f60fd82b298d70adc15a894e98cb24d415d8aa098ab08dc8a94c4b805a0f6a61fd50512cd30467b682a11f7d131e1e983f102ba131a604d08909de4242602c5c729a1131e28a84c70b7d2fee2e385e328f11a1e3cc868697e709947b54be9853e4f7a5eec76b0ef61a1a5ddc05107a64d0ca6986b1045601f25d0c0ef0b4f00ac04280a70f9a1f5489e883d04f6169c1ed4b97a7be445c957917b24e12dfe24689bc96eb45ac8bd4b638cd257525afd02909de404a5a7c0d505652d2e0ac8b498da6145259ac2272aa12cbe0ab8640965b1b7caa34b2598d65302591c53b2bb922ae70780eb20211fe614191008bfb45249714327915649c215fc2672839093613285e30b862bec15088030ff22284405824d0bfa0c9c15f469b80461a6a58fc29f294d2c7612e920900a6452258dd0b109f6425a58bc6d52d112c5631f885123bd13263d184c8962757e48bd447188c202642384b0f8b6216ec3604afb8542529a4fbca012c0627da57ac0c703c12bce34b86c095e30a8490e4ae38a763062564c589266d2ace3d28659095a1a12261c22f09852aae1aa917a954f00c46b84a8b95160aec4b34a8b95fa147c4d74a6d89da13ac76c4a6783fa082c0c64a198b2a13fc435c86b1115285e334849b0d0d1bc6133826b0de1283e3d383c093831c748e449bb87325a8a4dcd2bb0d0526de2d785b90d810c0e1bf830288571e8c215497985760cf48c8495d8eea1e043b6947d2331256e1a289578daa1c2a4aace132c49116e22d862708c523be2e585c70b9a43fa475d0732106139477a48e7867a5442462c5b70b621852455d167222d218e9d793df11250bd619983850d5a0bd23efc6d506291ac69a181da8d4b199c340424fa8c6093a349cbc907560ebc63286b1187e1a4c3528ba127e6324c3ef8b6304c6218a3efc7df0d4a4fcc6498ba118ca1ac43498c3f07560ebc431c29519860d6451947df98ca2f2413288628d4b31945e488ab0d6230fc3528d0118ca1a4ca5388030ff22f241b08ce10d6230fc3528d0118ca1a4ca53913d1152187ca078cfd08021ac461f86a51a02319434994a7100a1f4c673809f16c62d34a2446b1851e330c3ef8c930d620b8c5f448ab84c609945b18863a57633f2410c029036e02aa358d29b05ca341a352c6a518ca0a4c14c8c3f0d261ac464987dfa81a513c68382ef17d11ac65d0837517920eac0fe8205075a0ebc1ac8a8b05fa)) (q (ReplayFast.packedGroup 6 0x16441ad449587a60144019807d258a16bc8dc93df165e164420085db0e1205e41ff849506b7176c2d985af096a0d6c199833714c10d6e2ed835b0f5d12562d78b2f222e4f7c1248495124905e60bc8a84896b0dd4ad98569263a12d4ad84591845659cc0c7456986ea56ccae4931d096b1c742b4435b896a1b8c8369081052a0d6a25ad06920fe0a540778e7a892b01442d791b907a601744a795ed066e1ebc24a812d030659cc48995e5070620b43ff881704ea1b8c17c4495866e57b44a7818f246208ac4b389132bca14841c1882d12be1ffc40b917b04ea0b1437182f282f325ac15d8b0a81f3125414884b523560a5407c92af064e0f4c028803302f201f40c48181075e17dc8dc95ad003e049c1b58123222e0d0c0c393f707fe10041fd93b30d0656cc284d3630a123bfc2778f0e8a1313c4279909c896b125414a829100a200cc0bc807d01f24fdc64782af0b5e1db493a84b4892b0144019817900fa06240c380f927ee0ffc1fd840107a612541478283050209fc358801f0a12164422e93a507a60144019801f0302061c1ff83fb085e118c29d92c50b5e16cc2f98203235a04ac8b382d48be70acc8a5877b23ce57522c8c27f075e1a0c2fb82a72372048cad99267214d1426028803302f201f41a191170be51256028803302f201f40c0818701f20ffc1fd92af053a4b142d785b307ea12540ca834326360e5c1cc911705aa000415682030b2204aa24ac05101f24abc96285af07ea46e42d8803302f201f40c0818927ee0ffc1fd8495055e1db425a4495a55e0f4c193845d08e2007c262842e88e30ebc06c8099042505e607c93f707fe100403d8495222e0c3442c8179258e1db4381835482f31254b1a83ff01f217dc34480fd00660fec02883d305060a049c3817924e211c41934179806603e402884952c6a0f4c9c391ab07fe17dc34480fd298e0a3c463827701aa042411d822d042a445c42c830d00f64fdc20083e100ba0facaeb84b7023e0c6c34183551aba1c0c3c495b3114605e44e889ab136220a4ace417982f22d0c09888571e1a1cb4787417982f22ce4098855f10ad05e60a7852302f221c428448a3944a25f45058a1d029e148c980486790ae2c3459c8b4313a2148c9c24857a6322b945748857135521861c48ade81fb01442fb91b901aa0ebc01983d301fa56b4109801f024e0c9c14892ae90b34a7414a91bf05221db496348578a46548224ac0f901aa01ec9fb840129b60acc147877b0eda1c0c8df835481f34b149ef80010f7a00cc1ff84010d0601442d980f900fa59ec0c48d37068617cc24a8857078a0e2c1cc876690af1a0cb3d87690f3a0ef41b68767950e2954542830314911ca6293851b14e5125609282d507160f143b4837081f34f7c3de93f706360ffc200868300ba01ec07c898d06960d5424a95070daa277cb1687030f124cf2238c4c525d903e611c83a900f601442d791b927be000400e93f700660ffc1fd840107a617cc238876b0f460ef49aa8351053a0c6407c952a88e3361c11c85af0d9a0f1414a838b0e5211c41fa86d30dbe0d42394c5ff021208b411c839f053911c60ca83a90b5e46e400e80150d060f4c38193550e5217fc6a6821323a61e1c2bc84708e5316bc8dc85b30b620fd4ada85150f0e131439445f3a58a16c42d78001003a0ffc0288291051e17ccac694c7237e4a7411c810901ae1dac3b483f52b9a56da2f9c3ff032a0ea402891b90002007400a83fb07a601f488d818703124c7c93a8bbb0ed61db42f9828d0352084c07185ff88f611722f9c2b3235a14542c8c4c50a3315e423144958f7a0ffc20086830002125496285b10b5e4fdc00e801500a20f4c28c8591051e0a345dd92e92c7d16461ff84010d061ef402885910ed61db4157967b00f64b241a5950f07e9164602883ff080212d403d92c906aa0d2c1fa86df0e0512d6000801d002a0ffc20086830f7a01441e9807d2cf6446c15792af0ef612d228cd2c50b5e4fdc000801d002a0ffc20086830f7a01441e98291017601f4b3d911b055e4abc3bd876d096b0fd43818515069a04a4596449580a20f4c00a9343258a16bc1c8849524ee12d414880bb06e259ec3ba82ae896b0e441d5805107a600549a1801d053a2eec13f811f023204749898c092cf5125600a876922124f4c08e8291177511b63ce9466860b41c426c907685ff26941988ac2838f3c742758f16816302c479c84ef1e8902c627884fb21f9023603d898c800300041e980510066007c1ff84010d061ef41fd83e127ca023403e80b108ba118c08481c7082e026c212854d047229fc1568a6914c228f4ade846c811b0fec1ff83d300a200cc00f84010d061ef404693e5000201ec17f8925055a03bc51e80b71c9500061e980510066007c1ff84010d061ef41fd8001150a4f94182807b1a6e0bfc156967a860b01f4a83950c811f17cc36983f48003335437186e900020f4c0288033003e171c1ff84010d061ef49fb808f29a20a84278852b05fe263476081871f85023e9fb86e30dd22f247b984b509e23ada046ccd507fe023c0468f910dc64fdc7cb408d811e335404683d300a200cc00f80010b8e0ffc3de85e30bfe227c452913d224e20ec12883050dc613c417f8ebd25363f5a17fc3ff07f60bfca8e430587fe0c12047ccd5011a00042e387bd07fe) (ReplayFast.packedGroup 6 0xb5a93fc77b0eda1c12939c39d03c549be01f93faa4db17b42e886fb22c65a3431785be8c0b176c301d3f12951169630285a50c0549a601294528b2317bcb3b4017802e164207ec01701f926ae00b89aa8c0f005c3035267802e4e9a3fcc0170ff12a9e00b8aa68e47005c3914491802e1242352c0170d4906be00b81ae8d63005c358525d802e59c292bc0172685492e00b9680a46b005cb41460d802e183232dc0170cb548c600b92fea43b005cb4e5215802e597a05cc0170171484600b95f28cdb005c33651fd802e4dba8fcc0172495477e00b938681a7005c06951d3802e4c4a8dfc01723f146ee00b9344a373005c9b340af802e02ba8d9c01724e5199e00b8666a203005c88051a5802e46ea0f2c01703c9468600b91a0a23b005c88e511b802e446a00fc017003d16fe00b85bea32308dcb3451878a52538a841c79f210545fe359855b0e6923662e588d8815b1e440564f91843a3e427e1c4eb1f85452e1c9932492bb1e0c4ae4b918f262e427e9c1a91fa5323e3d18c8ea2871e9c3fb459b8452166a8a0c6cf2cf92fde3ca964a806b00d45fb4ced806a33b25b8c03516e1352601a8d489a8b00d46a24c9d806a3272623c035188d2eb601a8bac9a9700d46a54d23806a348a69ec0351a79353e01a8d4e9a1b00d46864d41806a3502894c01724dd03ce11380f290370df440d45598ab25572056c32d0159448618d963c97230cfc5c8511f8f22495a88cc3892a411cde3c68736a21f1e449ed510586ee580a87fc21b2b3d43d6957951ea1df15649df4ccb806a332a129c2530b2d43b6015940aa1d708bc99f50e98eda4d1a867c159269d4336156876d03f6466a85ec5272a7d429e24692c08777157c960433b86760eea22cc3f908b120ae098806502ed0ed68d3882b0769420e30991b281230c4c188876b012142061a486bc9fb714b4ab04fd5842e4f442af88252af622440b685949fa70b2c1b94fc98b8e51e2692ced114da3b4a46ad26711aa58dc6924fc389de13648664fa789d613a426a90d29f3b155c2b0855d167906ee0dd92689f37087410d821912993e66632967a9f2f05a40b68dd49f274bc410188c6901320242c94f918aba561a7bfc4af2b713dae36a83168b2b1e342ca40718afe01c2798c23506861e741c783c29a8f009c6a34071826601c2793c6cb064653e278bd14128c93abe94a96409d331e74a724e5b867a54e272bc38124b93956a7792109c9f440c78b84db2199392e26a8f129c931e84afe4305860a13bc26b90849c2708040c74d83871e13226bfc7a3078935e6a0f966c9aef1e848c141c3843606740e14d758e221e3c39a4d718daa0c4a260c5810afe13026b7c7cd228a44ea6b3c7a3237d356e9d085789ab303ac04385cb0af5354e3d183c09a9b172c44347658b961d926a3d4df00d934d63b987690e0d34ce1cb84c89a5f1794ad04d259e7613948784d178336345a43fc55f043a1e3428d92b510fe165268dc78d0712087467e4cd5871a335268cc30d04b9345e389838119f9256e11a834302ae256c18a45b5894e117200bc5b5002e091a683c79d071e562490942a58f3e0a92680c7a5095a461a67ec1370d66556a673c1590a25338625394808fbb08dc3ee4759a1d6435427190f881c303843ac4cd5a21249da659d4a922d604940a34c8f868a0f0263ec3450daa0c540fc919c8c0f16bc2dc86070d493146355852b2b29313e1a39358987b445c9d24c27846a1e9c1a1919a982308acab44c098472467242fc85f09252eeeb4b84d096730e4493f4b33a2d2077204ec1ad0139275e4ec89e30606275a576d0c321d213ec7934ae9813210ba1b2c62f06ca0a3211dc23b2ca92b96198951a87a70f4c1f894451691189631186250f0d2b7e296814d065a4f5a411c38910452a2e63e83c494e70fc450ec6df2b4d00065d4800093a3175457949ab8cba19342df445b8af2116a4d2c96d05762c324adc76b2335232e15d8b06914f04cc4f048a3826a04dc4be43b7876e2632433d5b310ce228a438c7970e15216629d857890af570442b89fd070e2bb242bc3792c99214629d842e905329a42468a7e8fff244c15c89ea8f7b2cb409491668ecf07ec3b691488d1344c442888128be715ac0a345698f424a8225ac52916650ede48082bb13610d6e2948a8a84eb05745a440fd8d6a1adc2df40f9872e47fa046c7a312b500061ff84010d060f4c01980f906b603f40ca850f29ca1dac3d1827527be1ef4000808d150a29fc51e801d0a5a4bfc524832d051e304213ac295253903f61ad807b01f20ffc200868307f603f44d8808d056a1ef44cd92e912fa086c124805d258a4fdc19783830e121ebc4e783b7105a1ffc40b82750dc641dc27882f881fb0d6c07c83ff08021a0c25a92c50bb61ebc38480fd0f7a14ac54240fd88024b142ed87090f5e01ec1ff93df222e035407e8b9722f60a444e3823b021103f61ff93df01aa445c20092c50bb61c243d7807b0d060c3c07e810904762d0225ac401258a176c3848495866a545a17fc2ff06420c744d8435b81f200cc1ff84010d06014403e92c50b5e176c384835b27c208d44dd828f0716466c3b5876d092a0f4c9ef8b2f172e4e1c08e818e892b1ef4972876686b7100407c92c50bb61c2402885af237200cc03e83ff0d060f4c0bc84950f7a0004b3d892502a6))) (q (q (ReplayFast.packedGroup 6 0x136c66846b9831a52f2313c35f05ce062c108820d03fe081c3138cc1290e1ae465b477d8022091a394c211041a07fc10386b989b632ea313c35f0c4e302c59f82e7022209143c082110d724fdc14791db258a0a548a48c571a1616bc5e38c872d3e02141e4802d296a30ac69082a104ca012412746b986be189c605812d058a1e04106876f03fe1df4593818d04920c648ed829706961a0436686b9025a08340ff818d04ca106a35ccc6909e231e2354c1352bc5189e173812d058a1e0410892bb0ba60a3c14a91db048e0a5c8a480110c4e1aa45e34627841a07fc0c686268d5304b42d6934718ae321c6858b890b9602149bb4627800e159c106877d0e9a1bfc35d83510b724b821afc35f26aa148e25d8781042207fc95d828f16a20a5453e9149179e2e345e981030542098c07589188333066457d441380224e721afcbe7250230945f342bf8e522a020c5c627290e1aa42e992bb0f0a1e043bb82110ede062c5aa8c75079e104c62d869925362f4c174802502262cec6318b9318f20afc90d8a76857f0c6c106877d062e305416a8241008a0afc1af87c30d7230ba209c18b0c4e001c2b382df05ba2f4c3f98c6283171dbc0ff831b23361aa495d8211041a1df4598818b0a462cec0818b3d062a2dec6008b51171a104c0b780eb063a23da5bdc20d06361df418a86a925760b7c33f8b5901d605a447b831d11f12cf631386a90ba61e143c0877704221dbc59e921b048e004400a825b25e252a259ec6270d321aa4106831b0ba61df418b93f105ad2cee3548b378ba6308a291cb310d52174c95d82e90766308c209cb5103fe083418d818b0ede466c10885850b122e3408180eb129a252447c852308252cc694d862695cf1cac89746278d52174c8da8626915b001cab385668c4f0c6c3be820d115a092418b86a925761dbc0ff818b15ce2e24313826713060c748cd898695cf476c2c4858705da0b845f68bd709a62b2e2718bfc915b1aa445682ed05d64a0453ec5d30f0208445e58be70bda29de147824722922726008825a915b1aa42e98781042230ac94085ed1826091c174801119be4db412d46a9981612ec354831b0efa08341248317184a1dbc0ff818f0e16526a343c7b704b919fe64882951729189e6608c1302d22e222d6c5ad005a009c5a845ad97da00945b3458b8b12162c2c7c5eb07e915d61908ac08827084410681ff040e104a22cc4a9081910ee28188ac882732ec5bd81691801001e21d85ad14ee001c27084d5082611641fc8407041a07fc2c3858b180234542ba8141003a064c20186ff1a864d7c23385bb085e34aa22cc00709c212ea209d4c5000f10eca43800719e613a46aa40078876521c33f8413080611240038bb2882710eca438a7d0b5a19fc3b78bfd1aaa05043c085850efa162c69f8413080e01ec0c38c0b0d0e1c2c6228cb6882710eca4385ad14ee19fc3138bfd007e05146aa8d3f0b1e006c00e8141041a16142c481ff0b0e162c5bb8193082634445c78cb108b20fe4605826b14fd104ea438d3f0b0e162c1f084670826349c37f842f0b764d7a33fccc70875189e32f8a7c887729f42a687770ede16242c3858b0e9e2724313843b003a133433f8d6309ba342a33fc4df0cfd29f62d685850b0e3e7453e854f0aaa28a253ec5870b0a3e74511855b143d27262d689c9159629f453bca770aae2b9a565cd3b09be2b2a573c5850b0e162c508855d163129f62338a7d09be13546b94acb9a4e522c5654a7d94fa13ac565948b1aa929f66b194a31a4129de2c285870b16284c2a78a10939329f44e4948b14ee2b2e27c94c894ef304c6a884f714ed29f626f84dd1aa229de2238d0a9393358c69f84f5088e33ca4b2c075003d19fe27a8cf28b5b16b42a694988b5b19fc1ce948b0cfe075409689c90aaa16b44b283971766001c53b8cb71aaa16242c28b370a3a13ac5a286ff1ac529de2c28b09065e2a0a4e4c5ad0cfe0dd42a6858503fe081c2c380c7276a0e5c1ce81dd160227241978a769393161c2c28b3d0d661e3ca45812d14fa272426a8cb71766358c37f8006939304b42c385850b122cac108820d03fe081c59889c91976161c2c28ae7068e4ec456582c719412cc61108bae94fb16142c4858716761af46b945ad8cfe161c2ad854f14fa16b41ce8397160929f62c48587073a2cc22d6c67f073a146c2a7855b0cfe0dd42c385ad26560cbc53e45ad8422122c90085aca6ab4a046124af58dfe1af233fc54d03fe081c57a44598a9a1e043b784590cfd25962c285890b0e2cdc25c8b3c8b5b153c2c3858b12ca12342d649658ab625929a3cca905ce362a5fcc045008e2fe29a2ccf3294232529a1c52724894cfe1a386d5162e1c2c2f692e304b606448869160a66f134434b87170ea54cc635985610e694c963cc935c8cef004c00c809700fa062433b5319a632149c294898ea633262c2958a80a62b0ae415d8a3aa6274f7c9d74f17a7fe09cc78b5285a50a057428953018ba21bfc66d52ffacb20c6297dc71b2a154bbe3698706975f053c5d750ef833a43ba96ec22701e9051e0a3842ea5af5144895941aa5a7446c0c652c98ba21b0295bc059256d4b0e308860b0b7d4ad6115922b03b5486e124921b0bda2c9a956c0df003d4a9611395fea54314a41989192a52b1d3434b952524254a1628893af0dae) (ReplayFast.packedGroup 6 0x16fa36dcac90db616fa650c227254a1d7ca174b058a9e156c5824c9f844623e264dc5c50dca3c5a64cc7250b7d32560a082350edd32461d78591235901be075806e991714eca564c8789ca13ec74b41238246483a63cce3d1c8a138c72047478e8e159a42cc85908b9289e517855b144d31d627d84f921a931be27884f309da4372634c6dd0db216fa423cfa5108e439a2a4c723035e1522316c62d0acd318e37b86fd0acd22fe11588be98bf14acaec4c5b825644a262bc2711f9130be04980e28dcf30bc62b90b50dce42aa62bc6e50dd242b2624c22b03b531165ae8c391c4e335a61bc3bf078207ec9964c3381e24d32617d06d20d21b8c8334c2ba9b2534a60dcc1b1cfd30963cc92150ea1306e07780eb1c0530562fa8d1898271e5c3a84c0b84ba495c88e8212980b1dcc3b487049803217ca604bfd8f4e49d2168c2d10b7d2fe63ce8a8a8e831d043c24bed956e14b44cd4be78f0a16fa5efc2a118092f5e0c4818104252f4e2e394ce979f00545c64109847204225e5d59923f12f1e92b82129777047400f4af38bb22bca5d9c135026e23c25d7d1f128592e963918b88973f446c8234b99835e151a5cac2870c65150e391854297271dac3bd8684971f24cc15a894c8133026404a872883ff19940ff4a39857228e25c6c69d05ad2e26316842e962b187c58a4b7b8e4615225bbc2b705762a725b7d16b25aa134a0d6c1ad16d706a400f4b6782d209b48d84b61914216925adc02328912d669db930c96ab07ec9814b51875a055c1094871868e1b543cb88710e0e182c30880fd0b1619bc99f4b3f8a52495259ec56124050caea8c833d06552cee02b805304252cce09486a328c12cc62e29124964f1dbc0e5821282bb14548f3815d028520ce18e883295bf2b7c5938f3309ea3c4a593c4dd09be3c7256fcf2d1e7d2b2e29687912a5e456c56f4a7d812e084a53bc6d52a850e0638983810465272611781a5071a076a4c4c6df02c6543c3de801f01a606b4109494987fe145a003c007256d23f6003936091db001c9364591800e164233bc0070ced233600394ec88e3001c23848bf800e2cca312c0070c4922b60038bba802f001c00b464b800e192a40ac0072c291fce00396948f5b001c8c447a9800e56b23c3c0072d2d1e16003968c8f03001cb284777800e5a6a3b7c00729191ca600391688e1b001ca3e46b9800e1c3234ec0070d391aa600393d48247001c091468d800e46e233fc0072665191600392188c4f001c8af4603800e22fa2d6c007236d162e00391a48b13001c8b14587800e462a2c2c0072299159e00387868427001c10941c583361c4c0e243b584360e0c1da90fe8a470ad415b8948801b0034294962a801b262428d898a800b003400280a68977013c96f43cda966119ca5f884286bf112c20642f3881a17ac30a42118b661852106c68d11d9081e00d911283ff1914342418b8b721afa003d1db26aa001c1af85890b0e062c65584d32465062e103837526aa148c1af84e709f64d12003c207000e159c3a6818b03331a645fa418b8d4e0d7c0c5820706ea0bcc40b88cd0332001c2b3874d0fe60844106858503fe161c650867f27ee0a540c68b5918b6040c0b580eb120a23f447f87110f1a1cd20ccc207000e159c3a687f303320d7c25d930117ad081e1af8627040e521ca508caa840f189c9aa835f000e159c3bb876f03fe081c1e68cab193e32441b793f70bb62d642c585ad192a505c22292f7078a56ca2d6d35506be13945eb458ba6aa0d7c5eb802502260f3c8ed8247192a004401c858b172a32640db80470b5a30cca578293193632a46ac8c5a8b5b1ea43e690ec879b1ddc10383cd06e2189c00385670b5a114c228829c8b5b4d543029232879b180c313935504221dbc0ff82070522076c2d684bb0d724fdc1e28103079a2e4c5d986a909ca2e92354cb27049208443c082b327ee12ec9aa80070ace08340ff84450d510f36593824904221e0415981ff27ee0a440818241097652bc9aa820d00520f345bb8b6f16aa0f3c089808710421f343d6804916d613945b383f70d534bdc0c686a8879b2c9c60584bb295e2fe439483cd18dd1ca625d81b70f021dbc07582930d02244a1e6c087079a00a41208c7502261eb43e688208d734d548ed92328b5b0a4413b862726aa4aec8ed85ad05261ae46828bc71712342c6c58d59190d1ae60cc86992d25180e313819926aa333c5f38cdf079e044c34c96930c060a445cf94af1992021c9aa8be70c4e337c9fb8b61004a0d7c0c582f3102a20643c082110ede16240ff8c0b164e2cfc5fc826b0482093c3dd829f0ff64f0c9d182930d02318c1e281032bd1180e3138cdf0bb61ddc10383710c05189e2c3858926aa1ae426986268d730d7c64882ef17ad189e31382ef09ce333a313d35523b62b2c5f641998316189c6608199195e0bbc5ef928109750666147818b0d724aec5ad835f191622b45ef80250b0e16242698cb70226174c14a8b99079e1e041088c37052e32fc62f91490332306c2f689c9048d06660428243008a066235cc18b0b0e16241af8c8b09a632dc3138c491981189e0c585870b120d7c64584d3196e4a6c3948bde86bf062c1af82e505c61ae4313929b17bd1ae69aa8c128c4f12ec37f8375041a1dbc0ff928127ee1ae21afc35f05ce189c66f9487199e)) (q (ReplayFast.packedGroup 6 0x8ec9a24009a3b60d541a586d5075a0c6c9ae929700ba4d14a63958d00ee2ea496293f708c616bc2d9933f1aba1c0c2a68789013604b4a2c9167170a45dc24e821500120c644d1969f053a4c7413b886681370d541a586d527ee3574aa292c50b6617042d78ba908c64d14ac6807701ca102c028935d19620c645a7822d175e1ef400f82d900fe026c1ab80a68f7b1ef42bc842117092ebe989802d005638da053c0a707b6398480e8fb50c3e2eba053c83d10721f548c080a71cda44c4729422d845a12744c4945e99630d541a586d527ee3574aa28ba92b1a531c028969f2356477c97490d7025514fe2058cb1170a14fc2c84e9782ee088cac249b393663a5c198833914c54d868ed840aa6bb4d145d491db2c194d563d186cca68f4c6cacc526d8f461b5493653458066494c8ed89c4a59f0eb436a8624a1cf4b3c873525d8ef6497299cc829267130f661e93caa687483c46a52e185da3b52913c28325c11b7636e92e2a1f71ccc0de967e9ac3489c14e49c59ac201f225ac4b5138a272a25ac51f0969435e11d8d429e6f435c79b84fb21f5025e0d28096a67f1dcc3b48702a6074c0c5055339949229fc434898c9917117464584629a7f34fc23142118b720842878c4dd21e14cce7ff8ec509f63fb281fd679207e405c27a9034a4bb0b44910925d1f314bb601992ed1f310d6e1db835b001940fe27784eb203129b65368d2509e640fa890d32b15093e7e89096111ff61b8c7ff4f779eee3e7c998873126594cc687d82651f494cb64b682b71579285650a8913091a2892995cabb056e25aa5f6cc3f056e2fb2414c82912494c265388a8714fe4c244c653298cda121a989ce6100523b22074c0e923bd4c0e4ef82b513d54bb6914928ca5c309542df433d867a4f3271ece3d1fc5488600a9220a56f4f7c2fb90f4a52f12a44dc4a9d85760adc54e5287a4621b6436e80b927d14a167c2826521ad2a765518a9d0a4a2652936c3452bbd496e0fc81da90e30eb443852558ac2558a927c1572b5148d61c49330a2ff1e348bf51878446461a196c78b065931d62798c7498bf0ce462f4bcb8cf22f2a3fcc5b10ff1472e9259234976f00f45db5155843a4552801c791268535e612490028bfb08242fe4c51843235e2038c21700e10f4e1e9934e849f090412743d1842e0f422bdc0270af50cb61968c5099fb0e2467e51c58c3e1d9287bc4b123891a262e5868894e729cc9d741bf86fa06fa3c0c22b2ce9188e3118780a1ab09aca8149b98cb226e27cfcf9f04ca43da690d17b04aa554a168c013239506a60d482d098df13a469041c7a1aa31bc0e3523b845648e45cf50d5a1aa436c27c8f14a0e348ec77584db20e119de04986769a4313bc690523b89ae13c47795233938e3fda913d42908b9486e3d28c54a43348644d7833514bd4866198832f1315447688e8314a1a7474c6244bb7976e35aa655c4e11956434a7efce09201a09c48574e279fbe38bc87d90db1f4a389c81d45458f16151290ac7870a29268e14795ae8aeb15d4198831d13450b461688370a4073db47fb82631be546960928212896346942585201a8da4ce440051a5a57646925e7cbcf048d47c63cf8704a3b341a47f582711bcd46e6000840aa36f58c47fb4df79bee58a283fd6491ea609a48074f779eee402a541c15915064eb27b1cf631fd609948344bf3a0fe2fcc7f94a838efe439a4fdc9fb07060df456d49fb94120ddc4fd4a47948e2a0c540830314a51bae3c586ad0dd54416aa2834c85a30a1c168836e90c3441443051ad8c1a1bfc91b4097812e0a32654d23b1952496c56f44b1896256e28d2c4b125ed462e86781590802064a8c4c6130d051b6e36d85668c0f1e7c3035169a7920b4a8b1c7990ea9457e30785be8e17184c385515b8f221abcac09342a29b1e149af4e418e3a39023adc7750ea914360a78223252e04cc3ad850c8c671dcc3194989875a2622892c24904b2400e5e4921a9f674c4c59640899f66401c7a99003011240122a4c3f107e6152287fc4cf11a943b61b881a9171a0db25eec5c7280a17ea385c79f17ba1c2a873c7f3277a16fa4d9c335065e0cdc4d950478756084a511c0fd0ea1153e2a78a2280b301640ac83f49fb71daca394f2dad1e51ba42fc5af250d188642f91bc8927119c24996b326510226310808908ce512ca594f17a236007c2c2818e9e27119c20e96b309253a5e4c38333131d39fe4c88339151139063cc87509c7b40441738ec69b17087c4884d73a44e112cb2b4d6398d20c526accc6925e5355610481fb031d354610491510565350e42c84629a7f159497645bd98d20c62263c5bd098e4f1a69dc7250e424b0a55cc70d233126664cc8e59157134ae09a813712e5349e2e887850d7534866378f3e8e0f1dec3b68706959317ac9de45878756159c2c38ac88a2f1dfc10585168c6718cc2484d198e420dca68ac65b0e05281e2af8a069a231c9ca84442788ba118c21385789a171e1c9074d05884a451a679c2231fb5337e0fe820f02052dd65ba916699a31e148ec4a778f4629da667c26d04c236f23a3c01d01c50afe92782be8e7f1cfc3a34cc98ee60d8c18a4cc7875e0abc8a4805319753306029825c997f1e5c3bb4cbba436097265bc21d0432248a657d179250932ae27b8ade99532b7c27d923a8aeb15d44d74ac98e42) (q (ReplayFast.packedGroup 6 0x6424bfc97f1fee37cc7b68045130d25fe4bf9202937f26fc130826d1b7526fe6e782671ea9161e3098586930f41cc8458c3320f91ff64c382b91301161e25485870ffa26cc3d38b93228626fc9ef89cda3b610324dfc9b32bbe25fc25f47fd8c1e12a46f98ff7137e419c8ed907d211641cc01391bd107a46d459b87d51dea1ff473c49bfa3b60a3c87b49ad94c60ae451f497f999e3fca2c3caab0c12183c2588c4b1366161c4dd8a0f0f4e03e41c5833513a626b44e6897f0fd2122c8ab89be9557476c4e3860f095210341f98b3708ba118c55591b515c92aae0b085f52d22450c5918aaa95cb4c6489f8ae50b96393c1ed8839230218f439586bd1c9544fe6fc8f7104c63ff2572cfed1bd2098c7b2412b82562b92881c4210af143de8398df3211647147df50eb8ba618520dfc219037d3e5e5f6858882db47b40b68f96a1cf129c206432582b21b6c873877b064a2be202cc0590821435e2548b92a0ef07ec9534ff39fee3fc66ea82671eb13e5e7fb8f971da13fbe24380df25bd39de8f78e771fe53ed67258eeb09e641da7bbc70d0b7d3c1689f8b30963b17b458e49bf920626fc4e64ecfa22e1042189cc69062505b60b7816d1b3d39b6ac892089cc3009c0344e4f804e00b46d14e4b89de13c477e4d5d8ba21852658d2c30c5618bc2c44caba75e1902637d3df081926fe24689be9897183c30483370b0f26cc3d389c7097e218c36f916722f619ac2c3916a93070b148bd44bf897e263c1918982897f0ce425f4ae595ca357261bc611186d190688b8641269d30de37d86f50b161e149644bed8d2a1cec96445f5a2ce445c28885130bea19020b0c86304ae4f7c12c816127792dfe09283709687048416c427585ae45e413a453f866a0cdc29f4b098ef64f02577c37d07122bba2a7cf9d0ab6153a56dcd3b06d927168818e4f09da392a4d3cf151e56137479a48fd98de071a2d0cadb06fe2c22125cac314c2092c55042d18062074c0e788fc84bf16bc90f422d89e2135c78241d187da097a026c20124b500be22985a080130024026802f24a504260d7854a80fb2dfc480404d83a20024017807d021208b43d186cd0826476c0848009005e01f4028804d269e32c2116c009005e01f4063841300124d1494b840527ee0a44976961e8213476c08481d1817e0022084c10906a20024017805d00fa013c0e883c7252e08b44e28497052a30dc89089a700ee2fb48db422d801200bc03e81d102120d4407c841303290746004802f00fa04241a881d1018e4a5c2098e6083a326cc004802f00fa04241a88fed052a3fac16881d10826113422784371d8a3fe47fe8ff1005a1ccca6541d1801231740e8822c88870b8c7f042d1936604241a88009005e01f40278fed052a3fac7fd85c71ea201447f78ff3018e104c7628c4b106a20e441f918129663fc422084431ff250247fe4109801202fc5a18001001200bc02e82d1244201f4027804b021232ac8e380c7252e3ed418d8ecf0916113422793af138e435c87587571cda0a44b3782ad1eed43ae35e89c12951435e8e38001275e271c004802f00fa104ca7b933b11461af4823cf071dc20b9479d4fb5a4621dac1e04ecfa3722d0a74cc2d92b321eb2084c35502112d0e00480bf00124fdc4e2844d207d2716004802f13892ca64b68b43091a2ca2655c295001132a614893d2824304848d249a7a67244820e8c02f0396074447e4109801200bc03e804f009a0b4418b928724b900264d3944d001210140844adf99522b7c27c8caa92af1e844ab4e6da6624c2211dc23b131535764c1831d130d08ee7298970821300242558d5d1312357411d92971cc20f1c11d9297258a48a40849121168201dc3d74e61876e26cc0bc81352be9394e4c287e913212b9619a8ae49abb3574658d221258a4fdc6584d5d9aba0b4411d80010da600ccab74d5da7ee08ec0008351275e48849628cb18b664d0a5c4c5850285292e76484dd1d9d269e255800883cf079c16c8367053908ee00484ab047526860928121208e0b5211dd44d27ee08ea31bc501241d14fe18f89a6897f0cd41908a4a84770024202961e832b4fdcb0f412b866a0cbc18f89a0821300cc946828f186d034e2e584be81a31bfc2524009a3b6002203bc339066e2632004c0d1001208ec9a24009a5762ea49a280d102120024a72876b253a143c74c958d298e065403b840b27be0c5c96280d301f20e2c2d785b31a860b545c2815d02551296108935e81a32e249a28077001218dc9a2853f01ae563496884a50012034229fc53f171300045a7d2bb0815262601986368a7f4d1400480770a7e18de92992c50bb61c2229fd345001226cc7fb8fed1cba00ac5d48ffd237a20f43ea8fed1cba00ac072942d1f62322c26b8ff4845b3fdc7f684f11d8903464d99232811f3454039c8670d8100260049345253a08b43d18239078a04241d480d100e64d7494b91db2b1a531c8bb808f0df21844305862d21ee10bc39185ac811f102c04787030c5a10bc433863708c614fc29d8b4890cf56643c2462d8c5218b23dec3a9171a0b4c9a382d6893b0e5c875422da57608b211dc0d7021108b69b0935d045a002423d8109268908b6004936106a201441fd934500ee4a7411c93df1312517c053c5af2589002695d91db2372002204dcb89261e1dda004c3550012) (ReplayFast.packedGroup 6 0x2b945594123811e16841d486230cbe173c18d81231a6e1bfc38086f9068a182c96186cd02820a4c14b9253078a0044009801503ee07e40fd82b1055a0854206835f269e10d45bd84cd11a908561e281f9042a34dc1d483e107fa116c8d784b50282387c2864123811e168432f85cf238247ecabe82110bd6217c206835f092e0a4c1579253002a56ac09193af0efb483c26f412390be0ea41a8823524c6048c26f45a1a51e168447b808f0dfe1b0e940961e8b4323dc2d0808f0d863e64940829325ce0ab2361c60b068e173c3be825c8b43574c14b808f0cbe0d2c47b8701259e1bfc2d092812c3e023c929801105264a042e78f99274a0abc88082ad14e6163cac193b306be1b0a47dcd3b06dd168604788f706961bfc32f830725020a4c56d961f076e142409a85a10a52411a361c8570d8523de32f808f2512023c32f91fb0bd6103421a88c50b9e112c2f4957d23821eac1aa8a8303a62dbc26f42078022494a047c207011e0a5c8e3487393ae2782047c2972ba60a640478873082a112ca47878090e728bc103808f24ea1db41a184c910e6104488b896714fe0a4ca4782af13423a6cb0f4873840e023c93a876d0686132432f8635063623dc2088415222e112c47d8873291e149c51348738a4e21cc4f048fb8cbe23ec149948f055e2684996961e91f7149c54448f7a4ea1e24264865f0c6a23dc11388fb12c221cc5154961aafe51ec36589f291f7089c2cc888d117a197c5a393dd15a123de4b6891310e71acc39b450d9766143448889690d6623ea286caef10e64464286896090e7241443988f695df242c48b958f11e128be245841491f70e24787408f840e23ec20a87a3078a07e4326865d0752104468a808f07a60a4c6b548fb945e0a4c32f86bd0c9a19741a88b41082223ec53991ab15d73a4c8568f3b05c6417247dd2b721fe23ea517d4b1040e0ea401e8141045e442c5c449ff95de28bc1bf89fe944f289c5758a2a9c4f09941388dc095d73f7c6d681bb04e22baa5a2ca891502157c4f04a27944e15742b08b4491f723ec7138e939d260bbc173904a9d273b841728f069c4340ac74980eb1c413f964f582b713bd265e290852d132d23ee7f2900a91ef23dc97c88fa9d370adc55b4e2f85620ab2713ce9b1c5e03ac7134747a2c21dbc3a381449fe7579c28e95e898f336a40758c789f8708c42b993b49f4f05042844f9da0661384b334f3d801615ea103c293040d02ce05980c10456474c96942078532081a634cc6903a53a36241848101be535a6b5d2b7220216e487a4c4590c21a7c56f4b9b89ea3bfa2ebcf0f09ee427223ac42123a9081e2eb82971d1a197c62289b728aa1af44e886cf0d2a1bf41038f9d173611d2103c03d028605741034c45852e197c6228f9d1e793116746803d0286047c20a844b09bd2e6e6b58bc90d2631845cd8c448baf0a5c746865f291e175c7ced4b103c5175e2eb8f9d136e27447d34c5b855a080c1048c5a9f4f0d2c12391670022444a7cec297291e0d5499f95452292080c1b88f2e9eab080c0fd81da88ef105423b84109d1b197ca4791e325ce4bd414b8c491d193cf628488610d3e2352746c5d725ce478c533824700223cf41568f992c3e3a3435e4f3d85620d1c18386bd06d63cbe430850888eb11d420a4e9d9f3a153c5124e8d936e27445a5911288eb11d42084d6b87520eac4304a01871235aa4fbc0870af521864fb8a0110c112269ef82572c5e014c2444d6b86fe2762312c25724121eda06dc0db255911d631284750acd074e97f834c839f074c0e782129ab32cb4555caab22cd324e042857a9637324c7c346c39ab22c6a350d3b10d861a849e94aeb9e7a06dc74e4759a3f617ac87344df8eb23e9c57584f509bd2bae7d390f121b516862d0838506ee2baa6accd5909d213ac84e4d59a15a13d484a4bcb82b2145436dc76b0db51a7ea4195dd0d3d1d663ac8fc321ba135c8794b1ba15242c427790968d3f0db41b5869f2a4928a658d8f088aab28a42aa8a1e8db71dcc3bd86da82a71b0c16b815303192aaeaee948322d5132e26595991555268632f86bc8eff1dcc3bd877f0db51c7e4d082d689bf137c865408f8cbe197424b864d011d116e5e5845b0e3e159a2dbc5af0b6e16e46b58d5894fb29f495a4e89ac42496479784e31e31152e391854a990f598491b4c7998f2321c7448e8c9ea7176c3be4e4ba6464c9c2df4b9b96ba31840758b9a9a0303ac7f447f382b21fca637cc6f05da0b8476e4c6f9e1e0b7c8274c4b846e58ea619c02d004e369260dc0070426024c00f4ae5983603bc0788d929567397c80380ed1b99216e42d826d04c236e253ec0c10166446c90b4a39812629f2061c4632206117205ac0c3016a446a4bfd1711cf123fe33386848243006c071812090e721cca9f485b9ea6099c6e647fd844e16522d1c2e505de3b6a2c3c21911fd14fe113821d11e112fe29f84be83ff1964951861303fd131e6b8812a895b1ff447941ffa3b607fa18bca3914b507fe2c38d0103fe161c1e385a3096655b40fc8b93222a31bc18b41ff8c1e161c3d284ad15662e4c90d81ff22b24c5c333840d12fe216c69f80372ae6131c00d858e92ff161c2568ab31a0231bc4bf866720e21a5c7da4305860a4232564cac90b7e124490a4aab8f0e132a4e9c66b01d1161e2c38987a502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30fe240914707f64b9a07ac0f525ba253238cc7190519038e1ce80c72cca4a6c0714c1f8e861cec3c28f7697cf38641318f888eab18f476b418b8316176c5f347418eae1d540c585db23411ce6018818e8cf330fc4b546438b6616bc60f43cf8f32174439c86430cf21d047bb420d879e083224fcc9f093d128e2519156995f06749594623829a0c848c3449f893e0fac09f8623090d327e24f83eb03d31db43bd81e8992b01ec606c009020d035603d8009251e01ec60680d48b1f550453f45858a5a088c75781748633163c20a40d580f608e464f83a900f6325411c949f2866050c2c2811901aa0f143b5831924f6096a64fcd7f06a1325601b8031251d32469258c12898f131c4d94bf98e0e55f223fc5e508fd1d6e3b6875a8a2b0e645fc4435a2ce145421a942098df12a47cc4c458d565604a9f40e38aee078a025c04b01c52fce22a96228ebf1d7ca7c45ef8bde585a089c1130f612e36a56836a8f630f2c02387b088ff0a84024847e849f0f2c1508049049d14ce29992d696ff17242e1904096f7187c7db4b6ba9ce18025b1c76d0eea1d4203dc07b2ba523ae83888ea8dbb0c4436e92f29623047ca01479b8f361d4256bd2c90e761622569c5cb0af52b3e30595bb0b5923ee47d89e084d32fcc7ca902d04d23d5a513ced5144e367a566c0872d412afe02d801e831716bc0c54aab8e4e4dec9d44a3185ce42d2477c8ef146243842e490de9463170c2e290e2935f3c6c17790e293330c741998ace80b3064494091b50b5e0162081c157031902be05781028b37166c4cc494d8b3626bc10f894c8b0f085c2c34a2f802247ca50cc26b208126be2cd8999135d252e4a5894d0aa2254a503ca072b7d27d67e780851d15274e0158d8c8c83404c320902893a34ebc65749abaa02253a4ccc227193d23de47b8b8c928b299ca12475999220aca39bc77b165a0c640af8b628db3061c004464189e23b322dbc6ab1651151e4fa8acd157e1fa45694109a23a1dcc08445438afa16042c18b10897f0fac15f44358ef645221b8d2e30b6e4fba1adc2b7154508b67e989d283cb01d496941bb8dfe4a22026c297009901de7118e9501d640ba026c65f0cba01dc2ea829327ee0a6412391b5002206441b883af161e51540f28699037601347aa83151c5d06ee149807728aa478434c869513a2196432e93f7053217548da91db03220dc43b386bd136e4abc430822d02561f7c6b88aab04020c9c20684a710c2150c2a3843503760d6c854422d8c8208b4832437180ee1754123801123b646d49fb82930cba196431a89b704b626ac34c86d923c20dc47cc812b08873fac2218ec486e31a9c6a980f9239a4a2425f8df7145e291c11d88730e6e04c42868ec4837759740dd886106e2403232ec6591431194e3c58c4480ef196403b464d86d6516c5b546478a4624c2320d06712fe25122e7c2b91461023e7108b7b133101de8ed85cf00ee023c32e91b5175206422e7c6591432197c3208d53291e1c242e791db05260a6496281e303221d62320cd530c8e112c228864d0cba1c2432982930c164b14383840d14da3e6446a90f5055e2dfc3204653a5021c22323c6530c8e184c32d91f08b1f163c206454b93ba14a44b84543887e152c2bc4435886a150c74e4a05940a0df456b4c69867233ca128c26504a1037e06f935a88db0e3c2364c578b42574a319c77b0c652f3e9f98bce964f00dc5934c458a4a54a25cdd07f1ec52dfe690889294e7149c8ad4a238f2e288a2aac3a91929153e0138c5686e3153c2aa40778012197403b844f08aa0bca03bc29323b6523c0478a73077e07dc1e0876906e200248ff87670cbe01da539ca7300121974179844b291e597247dca7b0aa62a021f7c49707dd1d660a08c451f4d0fbe3ac83ef11f51d9e1e08767077d0b5e16b8b7f05a92dee07880ef1b2d01de53691210a1a1ab403b906d1bf639f41c4837f01d62432539c35514e514fe111853e96df0b5c16a8125240d1b662dc86d92b212d068df914892cb01e44b2477f8ed61dfa028c40b082a014491f4a01940229641be89e294e726cc5394af5a4860844880433f930228fc19f8a3495df1aac0bc42f385e61052572c27f0d3d2a0e113956494db2a0c5364adb9bf637a42718df095a30ffc9d741a998de41120c9c2d703520b5202cc05903252ace7f58fff05ca3f82555caab22f52a0e5418ed905d24042541c2eb05da3b1a539c14114da0edcabc817894db3fac7ff82ef1d892516b059535128a0de448b43ed87da19c42404a2784d63a8a50cd1db011d12265368d25207613e481a40e1a22e03842444485890a4f7c74649d78cda451a4d2c27b1026021473149a1934a2a1a4cccdd701da39a236bc55b1431057636b815c932f31a41a6496d802a51842dc946892c313e45cd48fb81b6121a47bc3ab05a506be0d7854a8eb3007c06d8d04811f2ea4047464b8c96076a311c1fb22a5168603d80088a1b4cb45434123923624741818928811f023cb358122811f048c7bf865f011e2bd414b808f0246471c2868f990d85143604781230cbe14342d084a72caa07ec14982ac8b43471c2538d73081a59548d581f711f621847d3450d82461d64047449184c6369a22dc4912759048e14c812286bf0ab487482ae8247574c09142b193320ac44cb899c8563266472c95e0842b) (ReplayFast.packedGroup 6 0x2c41f8ec119160fa42818f328ea3112c79f473197a21394639472984120c5466046fd8eea4e2c98746e7a012402c26b90008a9f172c58a44779fd63f8c1709010841f009c2a740559886000c01b820f250246d436c817f030a476c2d78b270dce01548d98053061a047c8f3911280ab083c3738003030a05fc59391b50b5e476c36c928105220a546ac841108ee0152373c003041e06140bf8b27236a16bc940929b05220a5466086e706be441415746e7841e05fc01b8003030a1ea494086d923b62c9c5f891d308ee1d1a107c02f006e494c94d8709041d1aa655982dd05d60932107c6a9052a4f8494d820f05220a648ee907706d61bf47cc817922921b9c0638b6310ad1bf614882952536476c9f08ab3158a45ec92492b708211aa694d8291016e1aa4b4f804f2502476c9578aa7064e102c22684de8d5302dc01b86a900ea2eea354c0b7052a4f8494d924900ea2a9c8ed8989095f2b14182420f85324a8c01b9252805f00dc0638c3a80074a6c354802f0d264fcc394829500061bf4107844105221de41d583af07520a643cd84af097a21843598cdc895f31846418c59185a320463685cd06b21cbc58a420f8e52083c0fe84af2599000e354929b03ae0a549f987510ea61cc41488bc91906000c62982a106b214e23a9c29527e64a6c3e847318ea21aa4394931127e60ebc1d4873105ca316405d84bc8ea3075c01782950d264a6c66e84f519a51ca614a86fd1622075c94d87790ee2081422084570ea253a237ed3f30d524a6c3bc8771075e0ea414a8753017e1bf425e82990e521f466bd8ca305ca334a394c3ab0752562c66e872d19b11bf66418c5905ca3182017c02f041e07f422492cc805f00bc35483af07523e6494d843d19060f643bc8783041e1dc45f9844908a61f44638914718f61cb4594402f8ee207f4224802e8d531e0c3b8928128211a865e483ab075a0ebc1d495eb0d420a8461882c715ba0ae4a2146a1875a0ea41d795eb179214e41638b57194e32942e190d48a730eac1d78a96899f3e64026868088f744d46c0419f833e14e2059c03d2956176ca4f8c3b01664f121cec9d1099d0306060818d0dfa11ec1ce93f723b64fd45fa8a67093228bc3c2464b8c9613dc27890348c973b442748ed288f708ac1cad239018e06861158c49034225948f1418d8182054c38440c181821bfc0a9d3f7032103068ed80c102a612642478a67045602d49a0856d102a23520a9d2e7018301e4929404b8456012c0a980c125760632060c04b04560e4459c92390182446a1b7c47b0815054e1c88152851710e461f41538456012c0d281db01664cfc65440b3a7ee012c2478155045602cc59c404b8516012c0d2839102a60e541b7872117ea4cfa0a9c347030e08ac0a985b323690a2e09d925280970eac0d2828b0e52012c11581390276024c045839122150a2e145910d07221a82145c22b0756069409c813b01b70a14049c68d2421012e09d8139034a076406d86a1163e0dbc888870701260fbc025409383ae076409d8139034a0eac11591290516192c908404b83b21a8409d822b00961aa4142911a809701ec83b809300952c7e1d5877523d234d43908ad68d430694350836a81b704ec09c81a5075608ac03d8b17221a2d4459d912901b630bc25d91e927a523de2d0928e8087002c021827b053e096a45ac76b061223da43ad3491169203e8ec826f04da382a2abc14f042e155c657813325951b6e30983548a231b6c288465d89620132285c44b05390af6023806a822b21d40fa81150a1509f6083804c849b000c14b8295051e418c7398fe91f7a187c1268de5004603aca1687cd0faa44f44588afb294e503c7b0829f040e4182126c003052e418c1478fbd0c3e0a547398fe90cba412495d9061049a503c7b088a92d3e44f458f4003857a39cc0018b3720c1000e13e800320a909f615e8e73053217e413e875788921a0a13ec65d20920af47398b67209e3fa41d9829920c6114c82f87570e662c32001c65d20920af4739829920c62d9c2e185f905223ef430f904f101e1a0ca0794411152000c063913d04fa0d5cad94b67941e0efc6a983c127c207e43b583152a25203e15e8e73209e0f6414c90630b860a447de861f0cba41241748ee72882009c06380b7089a45846f28aa709bd0af615e8de5257641848ed92c520aa1704015880f07b620dc4508fe9000250fc82b480fa576418432e904904de3fa215ec0230cba412415e829320c63fa4075880f20aa172c2a7906125022d9c773480f9fd2413c32e9049076609b4075802321f60b0c82f880f0fa651b421c9058857b365c7de80231a0250b43ea883d0f9e202c827865d209253048308fe904da0ecca1582bd1ec20a7c103c20725bd345662b804c8cbb19746cb90631a4a4a048308d151bca009c6b94d259a2a37948318d25209e0a54739828f23b63ef47f49055010a03ac5694d259a4a00e492990611afe365e8ed90549aff418c68a8de51dce00946b9c54f1fd134967738d151bca418c73981b723b641542e58887107a1f5468080a89a43172ca20454f8b86153c2d494409a2b417436c8ee723b613c482a4d059c4e38c2606c76b0f4e074a05ec07b017a30324e9c3db110e274a679c02d00563912589c03d27f5168e2d195c31df9224e44993df1625327e208846f0829)) (q (ReplayFast.packedGroup 6 0x426c28a8369203a078c13d4515935e426a1b4cb37053909ee171905281634aec05886490ba609ec37f851484f74aec058864909f638ca0f1c27b29524c040f1827f06d21e6c8b193028a2b139435f86971c4902c632480b10b4e1454278905b05ce43f228ad2812576251437f85150d760e643a2873d03a6435c55c45158dfe174c28a9357132d145637f9281257625142e9925300262cdc14e85150de6303493a83c506a207e49ab85bc8a2b1af43ad933b03a6472428a8d070e31169e94092bb128a19242f29253002a2cdc2e987370b4e20ac27890fd04f652a498087c324e61d6c8a5879b0d724c0a39bc4fb0c9102c6324925300222cdc94092bb0bda51d496f80b11ce20b9c74f86ff233219ac1718e83051e1aec8a4839925ce0d52058c5d32502476c92980110c925a4496f80b101d6169e278903881630a7c2d384f11fba2acc0584649a4a600448ed92810ba63c6c3248eb52d224b7c44b92271e7213bc39b827c912f494c00892810c923ad496f829f166e390c8ed8f1b257636c475f8ed701d6169a324d2bb250236c40228b371c86476c2e98ed701d619222f2cb3725024aec09b8db11c8617940758ed68de7174c37f895c8bcb4a0409b91db257636c42e98ed70bca3ad4022864984c63c6ca7085cd04fa1bfc37986488bcb174c94091db24a6004409b85e51e1a225c75f969128ea4b7c77292270c921a5c577c2e504f9225e59b85e504ee0a722f2cb37250204dc72191db1e364aec6d8925300220a3c76b8ebf01d62bbc2d342bd81d6098c2f2889705792bbe14f82a125be3ad24aed28912ba231460f4ab3a44e1cde34b86488d771bfc14785d325024aec4a291db0d7606eca1b86970cf6103433e8c0d132e349c3a9873706a119f62fa92b68cf719f433d8d268f8752a41c9930084f720ac34c93010e861cec2b386671571019e7c48be7008a0a8403387c3227a449c13d85a929252a963d890ba950712c403d898c94cf4a8c4924a5184d62cc2522c5212c81179602385e504c6524a517c0ed240101de03b80ed01e239ba4e9c0a100be003a4e2c0eb2401270630f8d208de3098c9a640ad8de224f405689668de33a6c15b86f0934f2a9453282b712a525ee0e38c7511fa13dc87c48499c1e0b9c6f0406981da008c3e587d500d2002c424496586b22c52179c2f30ba61052434c1ed1116469c9a9481f87e21042378ca3d151e53d444688bd0a5a1e4440f86cb0de221a217cc197240d0bde17c82f706364e0a4a6c2671d451c5657789a0833f1c540cf48b58b962002211d4570845088e2ad822289471e94251482b8ef622d23f9c4a121051e6e1c789c08b3725342c6859a8b0f08742c3477f84ba16e42d78b4104ad08a6114858d12f601ec54141e7875643b2092c12503cd14d619a882a8a2f27144d344239f2e475a09fc7110aa214d205cc66924c621741f59381027e145c21187f30efe02e43078fda893b15b4063849c8b2b15c4b3140f3813e03ca111c2230a5216523bcca470a42291453a830314a11d4e3a9877925451e1e5c993ac8ef3330c25492bb0ea61e9c34286652cb6455c3fb8bfd184e08d41d484b118aa183c14a824723b60044ad5838b098645a43bc8d4323f91de619283188ecb00fc8914753852e2ff23a8c0091efd15ee6ec80ed2059124e32192c484fb1de468a8f451db2124c7a1827d0f35124e2e9849318463912249c4930ea636cc76c875104da3bf41318eb7040e0a7c2e992430e0217b479d827d1e3a34547a285cb181e03ac2bd85a7010e3b04792922d05521e1cb1b47518ea636cc76c827d1e3a34547a285cb0ea2391407587648ea31d4c6d98d151e8a09f43a847d1804e09ac5fd47a98b8e1d9213ec5dd04fa1de60de8db282df09cc374816f241909f676c827d1c8a1de407884491e511de67a18271092624943abc05d2ba509f67a1809f0eae3d14223805d04f91d5e2e180eb0046027c138805d092648047928431020e2492249c1bd1b6619647a28ed90926391401180eb0eae3d0c34185c3041e3c7421892011e491d9679e94e08eaf177432c8f451db2124c72281bd1b66008c0758f1d01a63b041478f0f0926391432c8f450b9606f46d98ed901d6274c41e88390faa460405483890c791776020925289273b640de8db30ef23c943b284491e5203c43ab8f21092617723abc75707f21d9632c8f450ef23c9430e81bd1b661d9478e47579db219647a281bd1b663d0c3ab879b841e3c723abc6590ead1de632c8f45037a36cc21e87519e3a172c01394410c3e17761488ec0837b06f478e82518bba4b120deced90ea63d0c2e381bd1e8a1d4467982911d82094489847518ea63d0c0de8f450ef23ca42e383db288220e430f861d23023b04792863d051e3c3c39984331e7d06f63bc8f290ea63d0c2e38293052e0a647608f0f1c8a0214a6181bd0ea11de63a98f430b8e3b643bc8f4505260a647608e45010a03bc9bc47798ea63d0c76c848b0b8e0f6431a87791c8a33cc07794410c42187c2328ec1191623523bcc7531e863b642e382911d82187c898944104a322a489e91272272094414f969f1d6d1d4e20484071e3a10047908ba91e8a172c76c8f3b0ea60a44760861f22625104454913d22720a7c15084bb1d6d1d4e7948f451e3a172c7228cf301de51bca20862126f220d42d4861f08ca) (ReplayFast.packedGroup 6 0x47d43478f8306ae45ac7af41bda3b61b641329265037a13c47d243619e923a8427d8f4e86bb0d341a7c75306a10bfe1a782ff06ba09c413183611d664a6c68284ef1f410d862788fa086bb0d3c17f835d06c236bc2788e2a86c34a6c68284ef1c550d761a782ff04ca0d746cd929b1a0a13bc6de435d89e236f21a7c2ff069e09c413191db1f0d0d3e17f834f04ca476c6dd434fa3b6385a17fc34f23b6406c17f8a2709e2586a17fd29b05fe13bcb0d434fa3b6373c1a78ddd2536289c2788dd4869f1a9c8ed92aa85ff377450c8f5a85fb190c12342c98cd24f2c7f74005800a101477f416784e203c4533410d800a476c77f4005800a369408682c907b2059c20542c9859238ec78384e9089a3c22164c10d1e16345478680051b4a00cc1ff8f010bc23c1c2e5961d106e22842fd93f50dc609f20fac5cb22e6204a0b3c0011d8d043600292bb1b49001668a8f0d1d8e00141078f0a800b174c76380271a2a3c342e58be117ca221c41a883d107204343e587d523022cdc71d80eb16b60014054946d285a0b04005808301023c0c75d8ea7269a398431885ed04da085c2df8ee90d16454492980112d2251d460a82fb1dba0b2478381670f7e4a443f881f5102e209417b835d0c362322160c0450de109ee27a827c84d73254026424f89560132122c657190d082e2b29190840b0ce4a7f41fd84fe0dac101887483c7113428541bb84fe0a1c2f341898d5211da0c0c13712e1000e8ed80030312320c94d8003030231740c48c83281a316416f8bd083131a4c001818118ba0b8462c9413289e1cc20c0c1810bf2078c0018bc90302178c34985c7075a0ea45a9804504d62c94a008d46800706042fc87830ee207f414893f30006078c14c86810d4207f414a87830ee206042fc800305321a040f18bc904ca1a4c1d583ad0752039403d80bb069e1b840c495b316b9000e10281fd00064fcc14881810bf21e0c3b883ad075e0ea414a82990d0257ac0dd8bc9195a0bf4646420583fa000c9f98291096201ec14a81bb041507f610281fc84170eb41d482ff195908160c085f903c61a4c5e48181169a09945fd41fd83fa16840c085f90f061dc41d783a9099d07f61d783a903fe337c7cc41e3a7ee305a0ddc361179a0b8c61841818d2606ec102818103c631341488bbd00560a4c6c0847b15ce06ec102818103c60eac66b83a910c21a4c0dd82050302078c62682931b02172c1d783ab285234c41488bbd010e06cca6141e383fa0a441d783ab28520a4c22e84a903c6093a0fecc390416078c14e827b289e07f2105d3f3017e09ea0c0c1bb18fe4a040c0420583760914160418198c22f440c0820a83fb0eac0fe820507520a640ed865f10c1091600183690376513c1d9837b19ae32340c081e3048a32b21bdcbc903760da41d982a1000609dc14e800307560ebc1d481e30cba14e432f84bd06f657ea1d9c0031902078c026436984ee06ec31a836900060a721b4c1bb05830b040c08cd7180e4fcc1718ca4858306ec16093f306c22f8c65682df19190d865e482a106c22f6c1718c8886c32f241d683af07520ecc1748a8d05fa2f52160c1bb17a23184105c2e918b906ee0dd820b0ba6060414a81e3049e4b140ff427b830230c41228c34849f0ebc1d48f98848b2f241d683af0752098417e8a430b9e246a105c20b17a206ec122940d19060bb40c08c5c848b31645e8818105be3172105d2810375078e2d08cde83771a4c0dd802b18fe2f241d583a9052e0a3c6c08c4d0b962bec402913d0fa622a4a058c2928a106ee14a8bbc8313011401385c70bc62daa0c0c20b03fa0eb41d4928125764fe2092ca0b0576244a089c5ed1cd904461c480a881631b941399464814b1afc57c8c6280d7011493486e300d50256611829c80df02fc02a406ba4162942021c28f00ce437c7e780431c324fdc87186d9203a3c6c00090bb21b21b8c0358f8904ca0a84782836080d74fdc871849300d5010e14a8e8b00463f3c12189f5008606cc03390df012a3e2480e827101d601bc93e93df060e42ec82987b10222045c78d90d1007a448a037c06721be407413882951d1603ac951802300ba3f3c02181b3014a02c478d87c707ba01ba058c06721be46d494d955721b2551437195d3124d029686f901d04e24b1c5334095852a3a2c033901d21be09ac02280231f9e03aca6a8af080d70b9c829404380ce437c14a8e8b012a3c6c8da828f0db240742d785c12aae3f3c4fa8e1904e203ac01180a50f9a1f3c89e912711421f145788f8921b21b8c03586010b52010a04ac09520a602c49fb82e721c502c61478e19012a414c0888245052a3a2c014806721be3f3c4fa901d04e203ac05287cd0f9e449c4058af11f1202c414f93df154902c686f901d01d609c41604095852a3a2c014869300ce437c147901d1f9e27d40588033258a124c00480010b663e240c08189217604942f182650426093c23f8645021e430404a801e8163090c01490df1c3209c407580a50f9a449c5788f89166646ac86881132175019e8ed86490162019c87184f321b1019e8ed8b3701623a2c95d8e1903c64074075925300420a3c4fa8fcf0d26004437f8cbd00ce06ec33d846280cf1bfc3498e1907321d1439e83551572059403392df0cd645320f1d1db166e02c434986490bca494c00a92810ba6))) (q (q (ReplayFast.packedGroup 6 0x115c22a8ced09ea3512372c4f509f6300a358d31514be0adc54f40ff81fe36241278d4e81ff321407f8d4f0d620ffc5c346b19a9e03fc3588d390862342410786e48d63353c30e8c850d6234242248bc52d56021c42991450faa22a45ad940f2d322e1a358d6ab225622d207fcd1f0d622e1c378883f106a353c2028d0901fe58745e246f18de2353a07fc6b1170e353c07f805504fa1ae441a883f0de30f8c2048d848d7300b48de46b18b06160402383e5107e20d46a686b9178a1ac46a746b98b06160402383e5107e20d4421884d1a9e008c20e8d39237a1ae2372c3fd1b091aee2c185812d4d1ae62188d088d63112468446a98e262b62350c12b0fbe26ca34ec07900ea474c5cf41db834a0e340ef4097812e076a0f2d2bf091d0066008801903c9068662481a303411a4e09d817d04891a3e0ac8949234513160ac822b048a1ce48d1439ba24a00121a7c099154d0c262fc8004803f007c2628b98841b1d4c4c5839b13ba26ec1cc820d02620c24347420d8f3a26ec1cc820d069d1a3e529837d0d1b0504086449b82620432184cd071c820b3418485db0cce1ae2052c6690842126c9cb400380060292345c00317ad19ee0018b888127000c04940998006026233bc0031471062e001818a879f000c1e7451180061442265c003099519260018ad68c8b000c56741cf8006073a318c003179518b600187468c07000c5644601800645322ffc00318350c9600183248bf7000c61b45e78006342a2f2c00316850b4600182d08bc3000c31645cf8006219a2e0c0030e7d16b60018cd08b4f000c65d459d8006318a2c8c0031675162e0018c0a800f000c0034589800616422b3c0031199151e00188be8a73000c456451580062052285c0030f59133e0018784897b000c3b7449380061c3223fc0030d3911ee001868c88ef000c30143dd800616b21e5c0030b150f2600185888767000c2b342138006084a1d7c003055223b21d6c0031961035600480d5185509ee27b827a8243000c74c801d02410eae1be810c8753000c51c828c86f72dbc928436b80262dca1b3c03118750ca66fc82631ee10c7e18f894d1b3d0c7e13682611b350bfe1718aee84d3000c51c8f16848b000c1158bc684871f7cb484241858a31f2106d1ad0c0e1a04b308665144501ce0018072832b00ac4e0404383fa2182002c2ff032a0bfc004807527ee010c3bd876d24fe4b9400291cf1589001617f800527ee476c06dcfed1ffe13bc7fb404385fe4fdc0218009055e0acc148828f04fe0a041018b9b27c2434c43082452b65010e8ed824306d60bfc002800901b60a5414782970086122c10687091f3e09a49248241158a03e418f424191de3fec7a88fff1fda39747f08ffd1f6209042f183c900560f6c347861f25150c7e562831f078e330c1c5854684d300cc5db811d07220512106c243000a587a021c243000a587c106836b01b60a5c14a82ff00660024001818300ea117402180991e2d0836001836b04d2036c121837b05fe00cc002800900f608340c187091f3e4f342ce81d90e8d08361b5826904860dec17f8033000a002403d82470b5e1c247cf93cd06522e1206dc24306d60bfc00280db001201ec02a8a6c81b7083417f800901b601ec0268d6081b70dac17f8243000a062453680030012060c019811d17520a741b380da841b000c10682ff00120dac1218033000a01ec03a84970752587c0c187468753000c019807b045648ec02a817d23a628e414e41d183a2275a1bdd29705fd0dae17f8195800a1b648ed81948087125c2ff840a800b0bfc00280430db2090c1b5837b23b632d4942437ba3b63c621b5c24305fe010c36c800507b23cdc1b0c4ef09e209f2121d3f705fd010e8ed82ff000a2ea4021908f04c23ea2021c2ff17524fdc4778043000a090c1308f871c9a3eac01583db106a20f489e87d506c20a3c7a694a7056e50b21b0c2eb1ef1090e17f8ba927ee23bc021800520ea3dbc73d909100560f6c41a8839227a460457d8fc1051e46145cd404385fe0014004807b00aa010c1308ef9052a2e6c9fb812585de4242021c00505fe002403d80551d663e1c01682991f52348430f82911e99001617f800900f609bc1328043024a001472380551d4a476c2788f64800b0bfc36c8265024a010c9fb80051ca213cc71a4005841a476c17f93f70db209940928295052200147548f8b05de3dd2002c8ef0002102c0028fad1ef60bbc75a400589e2001413e8eab1d421b8c39785e10c3e18e42fd412584ca0bfc09286d927ee476c9988eb109f64a12092c26504de3db2021c043013e099417f8243024a4fdc8ed924d06c206dc75484ef04f90d867ba84f10219090e106804304ca09bc17f8001001201ec0c393e11ee23d9c7b6929b0b8617847b987090dc617ec0bc88a50d0620ec202961d1ec90496121820d0086027c17f800900f60d849f0807506d24a8c092436984561ac21b0c00305fe027c021820d001201ec962829d0cee068432883691fca09fc1b0436980f6244a1b0c2bb141627f466183431a6e28b44f983031455090e01982fe841b2ea417f4043852e099413780431ee208341478f46841b187c8ed8f65037b00ac690404385fe4fdc1328001051e1b6496291db0b820d8412181bd00863e2c7c28f7d0c3e2c6c1e585e10bf6227c89e87f5041a) (ReplayFast.packedGroup 6 0x48204dc5db0d320e4c16c801d0e9a32cc16a874b0d7e026c14a84608243026c22f41018e8a1a641c982d50e7a176408087770d7d040608081b90d320e4c16a85d90e8a038c8df866d02421afc046887119c208fa080c69907260b6400e874d1966176414a81010cda4c3c201874d08bd040639e8745020106e634c85d90cce176415286be822b35e412d409b8e8a1cf43bb921d0135007e00f8114835f007c9c640e7803e039a09ec01f1131045e00f889a821f1d1439e83b282030f2430040ffa43a167207dd2710eb1037e09d8244816726cc9798ac481570a9c2c5406b9f3a292c819405f92c2175a01fc8fd038e25ec13d8f34806f174426785be803f007c666805e806b00dc02a807b020203ec05d8566803f00fc2be80350b0602ac00f403f894e007a01ac497003f007c01f8d4b0b96045c087803500d600ac02f91bd22ea20d469188650166327407f80de81fb1bec9648bed092603f2059c10f006a02cc02f40df95c634f201fc03f027a34f201fc10f022e017c3a485d5006a1a5c60c80df282a14f401f8d48827b007c26b8d40822f351400f84dd1a7a017c34b81171a96197c5fa4117803e0f6496d410f803e13c46a040df803e171c035843f22ea348a01fd1f90791007e00f8497007e007c2c1857d015712a4590403f894e007e00f806b19da00d401f80ab1a8a06e402f85d90b0615fc2c0857d07be037c5098a1f143610842a4915c81bf351402f85d92d863384a0a84e11a7902ae01a85830afa02ac06f81371425037e21c805f0bb2037c1f584812b361a5c33640df8872037c1f683df00be176401a857f0b0215f45958a1b035e04cc34b89c30cda0a2a055c05f0aca02ac24f96331a7a136c6a040ab8b0615fc09b8a10807f350401a805f007e351426d8d3d0aee2bca01fc4ed0069007e035810f003e33b41fd8b71007e35146a0829700be4dcc07196b708fa2fd201fc02308a210e46a58d232d56214c42787d50f720b4401f401f80d6043c055805f07ee00f42ed84ab003e013423040ab80d60fdc1ff8b650046115c3b1858303e207ac3ae843319d2021c91288530faa112c0558d0319fa170ca2e401f88de129c21996b70a8610a41f883f30e46007a087c05f0b0615fc2be810f1a1a338c2188445094e125c58c854325aa4ebca558ae1158e0b1c64b410f822e33b41ac8d4907c6211442187b9110a21349128d230872351401f81b3027a350201fc03f0afe16043b28c3b028a34f464e810f2d490d662038d4116e21aec4228843110a21349128d230872351409e81b3052f1d9426a8d3c827b017c2bf857d0ac613543958af31a79045e2c1857d094e12a424b8b2080d72eb40358ba3088e2f0421883f708062eac5d38bbf027a5aaa035c117176a01ac5c5805f09d2135c5dc8bb1183215b40a04117976a045c2748bb8822f2ed408b8877228a0a5c26b8bb0852f01ac5c58bad00be1a5ca2c8bab2d56112c5e0411780be01ac5c58165176a16042be852f09ae1b845d8864f183103fe3488117098101ae0358bb909da2ed2035cbad00d611145d1406b89e22ed202fc359052e01ac02f80ff088a2ee42758bb486b30a5c224806a852f017c07f829706b20f945d18cf909f201545f543e586b20a5c02f80ff09ea1b9402a8bb886b30d6403d829700d6017c1f28ba317d6040407d80370cf50f9603d805f01fe13d427186e51772355c01b93fa86b30a5c07f8bff01fe04b4372429780d6017c14b80ff089a10cc5e08ba317561874b559145115213ec5c5805f052e2f0407f84e31762047ca489137173901ae02f80ff175a01ac1ac8d3d07ca33b427d8b1100690f9602f8bad08a601aa1acc4e308a633b2035cd45052e352c07f872d0b92017c5d684f519da10f48968d2280bf03fc02f806b1a8a13ac6a0406b80be03fc14b8d4b00d6350209ed6b9109501ae03584ef19d901ae0358d3d0b0610e4691861d083a45144549137199601b4279803480db047ca48406b89b2350202fc29700be476c6818d6d09de03fa02fc0ff00d60fdc201840500da1364275805f088a355a036cd1308aa35a202fc58309d604f4036805f083a213443c413d8b062da45c08b7d07c610e442194bf16d9017e27584f30b92160c2c0857d004601b420e945d22ca212c35588410a5e017c1f28bef007e17242c185810afa1074a2e91450d5614bc0b287cd027a0b460d9941880db11142188d2c80d703fc2c1858100d610241fe82d119ea2d94671804707ca210c426841d00da33a2168c06b07fa03fc16884ef1a250b4601591bd106a20fc07f806b08121aec2778b7880d701ac1ac8cfe80d70d6407f85810afa01ac5b283ff0b42338c67a83e30dc6211443d852f09e613ac0b282d080db13ac2198cf880d701ac2e68ce280d703fc67a86e30de2008c3798c1d00d601145988beb114a00f43e4806d02ca13649fd8cf08de71bc42fb805b04b60a7c3798c41051e319c66280eb0f651bcea538b6110051bc61388c668b9b1a6c633445787ee0ff467f42d197d633e4168922288ab2de434d8c7686b303fc2e6917501fe13bcb5484331a510a5e22a8297088e09aa14bc0ff052e33b422580ff2d5a0a5e27784f51aca0a5c2258293188d0a5e1ac82970896332a1acc4e309f60dd413b8583089600d469e869f087e348c45b8359176e327222ac0ff089e)) (q (ReplayFast.packedGroup 6 0x41ca1b8cd15211617e402e907908221a6c8b6436987f241e2187c09f11ed01f603e89ca80af4a042f6805704ba0c3c0ad816325be454410491db06d2511c47543698ba6168c0d4828f22924ac45fc4367884221721b2c1350d190d8e9a0921686af04540024127824e55aa1a4c3b306c6142a194c4930b121042012c029004a364a16dc60f25890af695d898705250a86690861f05223efa149c00903fd0a2e309879f0cba4a0a0decd370011045e1c383ba803f1a4c1b4400b803e002c7788117088a3baa08bc01f022e3bec005844b1de1045e00f800b1de2045c2268e38822f007c0058ef108663bbc30e81bc81a703ac160401f9d8a007c71c800b1de2045c069840300163bc42188eef1df63be420285c31b46008c4e240d381a6045e7758ef709d23bd2069c00b088e3bc200fcef7003e3bac0698efb0b96002c77884371dde187414882951d723ba43998b1512ca4b5c897853306ae3b6c2988e4f1de60b6c56884d281a7002c2278ef0803f002c2248ef08017002c8ed8eea8017002c71c801f05223ae200fc01f1b462ea477d85cb0c3e18ec454913d1d8a034c77c8d2122720a7c15084bb1d49034e5d48efb0c3e172c1ec8329288244e414f969e803f009c00f89c11df5007e00582991c71002e0058da301da00ac04f83d909163b1400f8eed01a63ae41498efb0c420b042328ea50223322c19340d397420a7c15093df1d49007e00f8efb0516002c6d18ec502223be45d082bd053e081c752401f8016368c02380ed0056027c1ec848b0c6a172c8de8d2111b2118c7968835107216a42a6883f23024ff4a5c863c8017044477c802b013e0f642458bd917523bec2e58ec501de034c75c946f1a423cb43109379106a20f441c85a90b56186430d84650016020441f87d52302100464580a90c7a3bb4779821d0f1a0fa428281170a0e140c00f4111ac8a20e48c0836517523bec1a48ee90c7a04440778ec48223591441e87d502210d966d180ed1d8a09c43d44349ac8a20e48c08cfb051e3ae2194ceeb0bf23a942f183291c7200145e943299dd63a942fc82911d8a00145ef8eb8863f554c6b1428b85263ae20edc22f03b5096635e966f028209f2087c6b304f9042ea5d8d5e81c30dd465040d78a4e3112039c6f7021e1ad435b91be8037035c046807301ae0014070801b02160e643d18d79071611d2085c07301ae001488b801b0ce21e8c1e281fb090e35e42d780e10d9a042c69b8431086610845e78247236a49f47c9801523aa4cdc45185168037035c002807301c21e8c3668d3704ba0964008801b082619d461e8431086610849fa853915bd042e06b80730f46285a06bc7a30516466c0fd83c7247a042c06b80731376013418f848717060fe459b8518863f125c03942df8cba4562145c10b07ba035c03987a30d9a125c308860b009a492c39191db166e356c231410b80e6125c06b8073009a19d40858261a3b62cdc22e4239863e368c1318ea48217184c2f78d370012273206bc0731a6e002406b8239021507d612c800480e70a2c69b80090f4601cc3099253002a0d9c103926d0f7a07d4033832904c209b46df41f5840e4a048ed837103ea26fc1a48de31bd21bfc1738e1a83eb081c929802100264a0459b861305be0c7c6d08d8d1b3607d46d191bd106a44f457d82ff1b3a0d9408642df840e494c010801325022cdc27d83cf07be370437f82df1b6d0f7e309826103ea37ec6cc91bd106a44f457d82ff1b92383c1b2c3650c8907d630985cf0dea1bfc1d692c31b86178415081f51bd90f3e1268db50dfe09846ef4371840e494c00992810c26182c308826304da0dc48cf8ba507ba0f247528f5d05ce3dca1b8c26d04c6081c9408b3723b60dc42e583e30dfe0f7c71a83cf1d590f8e72383cf1ed10f7e2e5826309f63e3c72883cf81d627da1b8c26d04c63d941a48f5f0dfe0b9c7c5436780e61e8c36692810c26476c69b836704d21bfc00488a304fa0d24932836104c636aa134d19b078207ec134436780e64c6c69b800924a6004494091db2d220d1463e916b0c0a36a4136895480e7476c1458d37001200141b3807306e229dc7674371a3b634dc00485db048e4c6c008860518fa4a4a039c7a324fa29dc63e8c8f0bb6026c03943678f46181c340928304b658bc00893f514ed0d262488ea885370abc1478a8a8517093c69b8009009a465c14d8d6684f71cec3a183b283c31284334936a81bf08d41a4918b0add029e0fb8e1281171ac45c78922802f09ec11a81870062005c04583cf233630ec3b580a70e51022e0c381d927c1005e0278031030e05f411a828b01be005c34e925706e2022c1c681e085170d9c4ad828a879f00c42aa435b846a055c67b4359807a2fd40718144854b4a642e88799079e23fa13dc2a5001208d48cd876b04f65a7c97242d194924484286830314a909ee00493e101f20e2c13d42a5801208d48cd876d27c24b1414785af055e17f40c7427b846a466c3ce8d370d7a09ec14bd2bb258a097c002427bacde09ec439428b84be4b1213dc13704f909a614782ac830304d40c0423f8e0a301436a912483e3192c76484ed202d07ae85f88131f99071e4bf8e792116421c87d90668373060c1344121abba4a52080c9ad05760d6a04dc74d0e961a641c982d905aa32cc00e809b0bb2040435f84ab017e) (q (ReplayFast.packedGroup 6 0x16cc1a187690eda0b5c14b825d055e093432682d101c904762d092bb023a002496281bd23b60a5c03a85af04ba075436c961f0b424aec08e8009037a0a5c03a92c50b5e09740ea86d90b66330c8ed80010816077c8e39275053a1dac9d681d702ce4c6c3458497185d075e16a81d715d5077e8ed92bb0002102c24585a1023a00240de829700ea4b142d7825d03aa1b6418d80a30b66330c019828f07160ef416882d505360a7c62d877b096e4eb49d08a4703ae443c42341d78ef2028a0eac0a3198608d49f0919b1f3e0a3c1c5876d055e0b4208ec009258a08d41a1895b06b616cc1df811d255107461568b09055d073e17e801112d907360e8932883971abc46141a9886a06a20d2c04d0456077a0d1c07b0ea104f60268a7c81e722f409e40c9819203cc7aa417fa22a0d4c0234111822226ca09dc1d503ae072c9f180548273148443792471489049e1778ec281cb0bfc71e409985ce0432049c04d04560e5c1ca405980b209f408682e51dc5016602c904d05de093202cc2e3146101360268139027659ac115807b2502091c02a948f253616bc2d8817f01f201640728157165e05643848005057e2b1402340598276091c2d985b1291e01ec02a91db009a04e40d28059039a068c093829d051a499c9d286fd08c101660bf813b291e01ec02a91db027208ac0498461084a026402c41a582fe04ec12385af027208ac59791b3042609140d1804f242105fe09d82470b5e4a048ed813902fe06948d987b704890696115813b0272013403d8055291e091c2d8817f01ca16cc94d8bb72502476c3be903f09be2cb409384d107761274894834d2d5e3e62072c1d9039e0a7489483a8809b04e409d822b00f606941c8804d030e05fc8ed928100aa523c228829c809b039407c804c81cb0e440d28139027608ac894952d118e2d44390871e809b01ec026839100f6039402a829c81cb012c07186bd034a04e4115807b050a474c23d80070b22099cb3780e503fe3e62133d281000903960b28fff1bba3d6c8128ac504ce0bec0518d2f0ff61f248ed9281052250e480f802b01c911462ff8410889f37542758dd6887f2ba45c6443d8e4a2e5221bc38921dd0d9e24b83668163171405844358102168a214c5d3248501668ed80588827171ca204405886a144a16fc1b11555098628f8556845b0c6c263421d82ae1b720f6c64926bd05de5bb86468297108424240e5ac263972052c1f904121792051ca85014608b454040a381462a240528a570e2607b44f0819b1a3502960f6858d01462d1454489e101ca052c5318a850962249c0808405014a29ea0a5c1ed0146039451f8c57150a1e9c54489e1009a0784254814b14d61a0c5ac841704c103960518a8903da16345a289e1263609fc5318a85070e12c449392af14d6123407292c081472a140f689e10aba028c3a98a630cae12c449387990b1a0b7c25487f70201028e0f689e1131e028c59f8a628147163498c87990cae052c0f6858d085223ec1cc8a0f06361cac051414b8962249c245848d22ae29aa051c98f03da278409984b1124e087447088df0b265524209888d0292052c05080a30fc21ed40bb9181028203ac3aa44298cae1c6c2b595ee81ab01ec05d80d483db2a14254865903da0af434141ed8986038c544858d0636298c1aa86b32ab24fb415f8a7b24c619447254175911a222c3f091a702ea07b40e044138aba56944348592845b4c5c11642df85be038c1c189e085bf1e6454084b1124e4b0424682df14d510160ce87950962249c113838706d248bc2798c50814b2a042588927014a2a241c392c1245e122c2468a6b0cd2108425f8480814b12c449386550ad61c6c8b180a506ea429c535422d845a3384544422d93c255b44c781330e560962072c405131e03940bc866b22962a2453189e1070e09fc9578a6b2ada2a045a2848d257a4c34562888b113a59bc35e917f026e09f4387803d0459101607281790cd6452c0b28259114e263a1fdd1bf29ad040e1aa834d046e040a1f9cb370d050fc602384f100150fb6112821f13610f9e4cc951487bb18ac31783dc87cb469c7c843e38efe0ab21efc60922bd0f3e7da8046877705fc0c282128773445c07493de804f009c2e587c086e333ac20843698f1e0ee46ba43598b7216cc12d85bc861f1e2c45d873485d71c4c9758e5685834f7cb17848685430d1c004426b806600f40c84153a536054a127d1db049d026e34c809b0d81093e320929b205e476c5af41c7823e1a5c1ac41b793761af20b3c07500f206b2088cf6b025502fe0a09133001502a605f8c94810b08a47cd8a0881071af4087408185d60ba413e4047808e37cc3d792c4808f011c0408299211502068ed9073004e0a84023c047211609ac023824f2115011e31a8e790046059c844805d1fee25fc0239079010241cc0418fbf07fa0b0483e8f6d0c42119408840838b96324a040c16721120da4023c05d12fe18d473c80851f7e0a3c83381c7008e111483e8f1322f9011e023805d12fe18d473c8023197241cc1b885cb11b2221c690807f0106021c0408165106a20f42d4861720f60c3c41f87d507ce0fa421980a908ca053c69f8587036e06ba042c05d12fe39e404291db06e339e4569907282cf3fdc0b38d1506e2422a0b3c5f91a2a41f462b81671fed0dc61b883f7041e) (ReplayFast.packedGroup 6 0x72e404932e8393013490b41a7a4de01343b241a586c22bb20c0c7530301020e395808283470e2424d41978b0e14fc6c54175809a1e0200fc07500f2007a0a4c04d093104ee0a08d9e80a7095c02982c08217001405140df8c9607c480c40bda58a0a8412f407b829a06ba038c22f03b604ec902406380f6249406f898d043e01c409a806314920534190832d296e028c53f87a1017a0dd41c4838513be49dc53040bd80e2037c4c680631492053419094b714fe042c53080bd13be15cc0858a6100e2037c4c680631492053419094b71abe29fa085c07101be042c4c6406381be2634038814900c62984085c3310d6604d4a7987e480c7018c11e919d00c601c435980df131a04d439586bd04fa042c06f898d00e21acc39586bd014614ac856814980c601c41c4837f13be3f0c52a406380e21acc06f898d026a01ec492821f14fe5434111878d111a225436b87e1117a20c43f28a6101fe29541c581490712277c21580a3092a53e462f86ef0d8e018c7e4414981be26340388223112a20c43f28a6101fe29541c5855b18d20d9421580a281ff1acc389837f260901c654380df01c626344ef807114c22cfc6708a7e80e32a1c1cc80ff03ee038c4ef80bd01be54344c6807b124a0d941be8a5511d2484c51e83a7019605246478a4922f2053419080710be629e20a4c0df150e038c0a0898d13be04cc05184950292002a07fca8701c6277c05e8a7f0aba037ca86879d131a04cc03d83c306360524051834506ca29241be955f14aa20a432f871d01fe11b20a4c31b150e038c4ef80bd14fe157406f950d131a04cc03d8925043e237446d879111a6161499e81750292018c4e9865f1162050431e8f3881bf037c4ef966b14fe065c53c807b124a069453081a3150e1c440d380a3070a4a920d3c1a3150e0694530819714f2037c4ef966b14fe035418d86b327d9068e06f81a2834b037c04989de832f037c4ef81a7032e15b40d2419781be277cb358a7f00f6013411580e3150e0dd40e48a61032e3e64a138a550e26581c8bf80a311a220c46278833149107261ba80df13be59ac53f807b124a0e3452a8713254a34cc051419781be277cb358a7f00f6038c543855b245e4b0428d882906ce29c206fc07b124a08640cb80a30392295406f8a7f0aba234c1f2888a81bf02f4530819701460ccc0cb80a3017a29840d981c92c32037c53886c90a3a01ec49282190395072606f8a71032e028c364851d00f6249410c86af039202f453083830666230a0e4c19701461abc09b80df14e2147403d8925043229fc2c7855d11a6549c09c888d11162984191886d113a292427e8f31096e12e45438a79041648d20cbc1c901be29c46bb8a7f0a3601ec4928197150e1e341c4887f0d66090453c8233096e082e6be8761082e10849d58a68832f072406f8a711aee29fc28d855d00f6249410c8d8314c249ac1c1888b245e469c7cc91d1032e23a20e4c0df14e235dc53f851b0aba295409b82d11a6e298206fc0df046e02f45308221150e0e1c10586d32cae1a3c18d81c9105a04dc359938e8417028c03d89250432037c05e8a6104422a1c2b086ab05aa082c53c42d5870e1e3c388855908321512110c7dd01bf01ec492821914fe15741108a8705aa037c051858f11a61abca93888d1116298445e91a70f3a08d4ac38a55071e3cc41e18a49063645ba06fc07b124a086453f855d04422a1c16a8b4b01be04dc2ae807b14c20e0c168922f14aa3e641c98ae485ab29fc0ac807b124a149c05183d501be472c3cb86d3219e29a44148a6107660f8406687950cc24e6a110ca7f0f1a15740ac807b124a08641c482210146433c1f083d514d220a4066939b261a1d84445889d22fd09068aa886b24a9088635981370712157403d8925043232844698323111a292440b86df05ed06362a887fc81ab01340c640bda38e01ec492821907320e2c5438a55017a028c3c58d16817b02f469b898c817b0e6405e813107162954543823d00f6249410c859f0a9a576cabd8241149102f60988165017706cc12c407b80f62a0c05d8a61017a2a1c06a89df042e088416a8a7f2a0e4e4c8e380a314aa0dd420d82ea85ab02ec530822101aa277c05e8a8715060b541c58a552bb6208c5248c0901450b5605e8a87150603544ef80bb14c2359c41180a2844303544ef80bd150e02ec530854d0abe22cc53f40d5817629841cb80bb14c2143c05d80d514c1068e07189de817b02ec6c38a60817702ec0d18a7e81772a0c19884ab0176157405e89de81772a0c294822124d6325404f80bb13be04cc0ba424380ae090a168d25f235249aa15fc7ff14150a9654b82b912850a6e01e828b98760134a4f41d38516494c2e98207166e004c00a84a90cba0a743098b9305361d4c1a681d3054a0f7c143924e854b16ec166828c8537596c14e835506a21e9c1e2888103ee1994ae38667059a56da145c4a905360a2c0eb81df0cba0b6c3fb931d2502476c1aa81e51e5d0a6e0eb828b0d79075e32b8c25166e0a7425481d6834301340d04213809a123a0efc65d228501aea03806a83af494c00980110f32174437f8b932cb64c949a582a508ee0454ae386991a0e265a0eac5652bf9059e03c807522362a9c0c740c1809a030208ec0330b42047402a82950522002496281bd198601d49f092750b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x7c22284ed215d034e06980551d021874a3681690faa429445881c7119242d2054c0a9213106e65ad900e805b4a6c0dc90b4803f4bdc0168251003e403c095c80f00c500b6095802d2372403a0d1c4f7215d00b685190990b96007c8348e0b110e20f4408900f101e03c416183312361007e0698d152166007c7408055021a476c84c802d052227047e2401f803e1b64034d1db0829007e68a90b3003e42d49fb8e0b23b642642e5946f107a20e48c087d52166428c31e806903464ee200fc01f23b64262094d2c50b660ffc08684e7214a0b9c826812913a2483a103c433213d06e60dc82ed021906e6170829b209904ae68a90b281a716843ab8e0a815313a4855401f89f6043200ec009003a007c05484a90e15007e004822b009a4d6200ec009009a01d403c80d30952495c6aa869d018e1c2c00f8547003a475c2b684cd0255034e026807505d102a63a98ac480cf1e6497d4031806206e2022d56d00110086010865907e5008697b82a5257602a415e82070cb2019c929802123b60114690861f049e074c1478f4b01a6371a152c6590cd60a7c17d80a924a6008401e8041008a0af403381d31a425874147861f106a0abc75e8fd7039e0a9217ec35505790bee06893f703fd062e9ab818a81530bec71f80a909e23a4217dce9101520bec74a81c709ae3a3a17dc4ef01510bde026836285d7013460842e99aaa1312172c6990d6a268a0cfc943033e258a16bca0b15ba2b0c8c68b0285a70e648e18d15053a07ec8a4803927ea2f0a073c13106fa039a136c3c91ab9098e2dc85ed292905aeb0e88871b2105a630e8d6f28d902a68ed804585a64a041278169000238441698045049e05a40008e1121863c440b580a920de098c0c8826d23ee3a1a16ac03d17750b4e97b90c502d2093c000806304e23842137c00500c505a60b48b4f1c2105a61278169218a4bdc169416982d2011606890c925023c4459b8e871a2a431c17382ef20a2424c0e7828f008a3f2a0b4c0a9049e41bc1318e8704de384413680eb081e41bc9408169032223ca137c03304de494c16a426f806641bc137824e84c741bc054829500aa098c849426f84de494c86242d5a5ee018a169c27100c5098e1748f10808b3e040228023049e03ac1318afb28ee2012152d13d294e0b9c7dd425393560cf4414415f854a2b720adc75f167904ae023800b09b613cc84240af9a2a1c24308860b0e0e2354057825322f102be1e78191015e4bbc8bd87a3025502be46a83cf03221c2438380af02561e8c2f3801524a502be0c887090c16184c69a870718fa1b5465f87df1ae21ca40fc815f02b6587c05783b71342043e09a810e84a700fc46a90ff02c62dd418f8b2308790776562834d079d069657681a5219213cc78841bb9aa63454308809523b607741298d15192218441a287a307ba4b0c9298c23002a471c93b83c503ee06ec16982d48377184c33f81bb092e030a16ac50915d60bfc1b0824d05de3b7a129c4c90f4649e20eec0d11aa506de86682ae812302444bb831d12e90246198832113e1009e20480d1004e4a6c0c84027880610241fe848b166e4a6c01380d1008e015c30985d101220b540db926d078e4d544dd838b04760c8452441b7808e026c11640918ba203440238057048e004430586f50df632acb4881b718fa02420dbc247002a004434c83fb06910246068804700ae0a3c10385d10c161bd412f824700225a4400a83750c261ca43ef9149040207e4a758775237e511c4d18d1903ba1534b35856d2432166c2c9888b113a024480b8ed109ca40c2048c3b713424a84354917e80af345437a80d11aa60a741d68699045a0ebc089402781a2011c01380d1057a10a2013cd150ba203441fe8409080606dc12982fb05aa009c16b80911b7a015c7d142d7a1ca387402bc5cb1f1a015a048cd2f0ff61f2441d8cef0d7238b2013c5d101a206dc04883fd0812100c12982fb05aa3ac46d58f391e3e009c697425385f60b5470a90b91f0a34bc3fd87c919de3c54048c09119b6038ca44409181224eec12980e323d506de06881b722290b566678ff084a7336ca1b825285a30344014804702d6002a12fc6b5237e0f2a0e6c49703990346068825f0dfe0b441a6815727ea004435e87992d2616ec34c84cf0cd60d62168c25f0dfe1d4c252425f84be1bfc0e984a485830fe46ff425f8dfe0d541cc86bc80d7475c035425386264452120c9db056e243a0eccf99049d05a670881691e21015e0b48d46805309046f78d151bf200a41fc8de904a6011c6c8802b2c3a20f43ea8dcb1cee31ac3108dc308ca322c26b8df08053097c6f48047005237d402b800b034e13546f84057805237d427680468053097c6f48deb1a2a37e41208def0872114c6f68d91010e119c1e6841d1b6e214c02b87d50582379c0ec800b005239dc8b241d98ba2026c8eb842303b21bec3ef877522c2169a160c4531b222084150d29b0015097e12083d9081909062018de904a636440158241089610cc6fc8ded0b96021c30e84a72c3a530c897883503661cac8a296a10a6215e2120c24104af34546fc42418806094c31a824108c1094e6f4806f07e109062188de9086637d42748046847b1ddc58e42338daa4822110c60d0791087e69d91e8841715343cd41bd80ca06f46cf41f1844e094a0edc15907a9) (ReplayFast.packedGroup 6 0x147c52d421f8512029c04d80d5076e038c2129281021d026e14480a724a60044b4880af051e174c940809b043e10941cf82cf059a2d046aa823b821e0eda10fc0af051e1e5c11e40a7a4a60044b4880af051e4abc94091db25762cdc14480f9137634dc98d801b078e31f41e682c5033245ac11d8c7912aa0afc1b0838d1faa0bea04dc2890ba217b437a825f075e02bc1cf821f04da46fc04d91e50402029c45186a1001502be68a8b372576476c940829d075e02ba167c60b059e1b3c394870722910b3e8df8b41163a1b54394423d9a6a1c1c11e82ae85930c8415d8afe851312a4144429382560adc4ca42898cb246220f0d3af219e0d2a0e6c02504e2007a0b3c00500120edc133828f05a206a2062c3bd08460082061c1ff0012183c32c80c303fe01d4200818319ce4eb422d8167069e0a2431940c38cb20644200878681734bdc4dc829308aa064414980b901860b2495b828f03a5030e1fc89b9039a16ec307829303c21964ab684550fe619a44cb82cf08fe0fbc3cc80c503ca030a0e6c60f0526115497381cc859f0d34167899687f30fe420392f687f30a4c22a92e707f24faa149c6590fe60a4c0f0835487f30fe497b44558cb24a043414451844a068a225c0d12722104221fc8cb063d00b662b802c83b3315c0ec443d98ae19e2120cc570481094e62b8252832f315c0cb408598ae021221dcc572a99022e62b808a886b315c4d3442b98ae1c52056cc570159109662b89a081eb315c07a442398ae31ba20fcc570b6d107662b894a8837315c4d5405198ae01420bbcc5702ed048e62b81228833315c286407d98ae01f2209cc570c59102662b8ff28807315c29f43ff98ae12b21fdcc5716510fce62b8a1487d3315c99643e598ae4caa1eecc5722410f3e62b8cb6879b315c41443cb98ae2eca1e4cc570a450f1662b8f9a82f3315c0bc43c398ae31921dbcc57076d0ef662b8f988777315caf543b598ae4f321d5cc5710190ea662b8900874b315c496439598ae24821c7cc5712310e3662b89068713315c48f438598ae250a1b2cc5712810d8e62b893e86c3315c48e435998ae24221abcc5712550d2662b8938867b315c497433398ae24ca197cc5712b10cb662b89468647315c482432198ae257a18fcc5712cd0c4e62b894e85f7315c49142ed98ae23ca174cc5712610b9e62b88f48587315c49b42c198ae240a15fcc5712510a9662b896e8467315c49d421598ae243a107cc571225083662b890c840f315c47841d798ae242a0dccc571229068e62b8910833f315c4b5415f98ae24f209fcc57126904ae62b88f88227315c4a8410b98ae245a059cc5712d1026662b895280d31aac1e84057882e04fa02ac01f04e60092017c79f0d4900b615f815f026e0eaa015cf9f0e12042a012c02b00aa37f401284471c190096016801f0b8601546fe802f1b2600ac22284311c12380430e8801115222bc8a287d3227638140d3810d1b5a0094a0c40559c0e135c27884ef1c0a04340e38e0e8093187441a8839228a460420f914f0a625292017c02b09560154086802b089a112470484f71bf900b601584a9005a2cdc6c99281021a476c6fe9253002a00ac1fe8d151bfe3834b0e8835107e00bc70782e71bc227440248db9039e0bb46f340499c0e10ec70286a3241d00be59b80d102a6015c6f3402d966e364c8ed8dfd24a600542e9802b07fa490c30a82111bfe36e468a85df1c0e0124706961d106a20fc21d83e90c6e3812015c02f0c6a00b40158de100d2034494080991c1d01a6016802b1bce01a45c98a0f0c2602ca034c02b005a379c031885b085201a401685d3250202541d78112805b476c0168dcd25ee04aa016cd15033e38346fe92f700c601bc016419f9c1a37f400f8c33082616a430f8fc91b8a0a44016cd9308c600b40024113821a00ac42440698466044a017cd151c1900ae034803d291e476c929929b1c1a37f400f8e0f005e364cb22802b1072104c8c085a90c7a1aac5ee406980d234542e98e0d033e37f461981a30d32348420686170bd616fa0d1d47f033f067c706810d1c06114c6c98025042a10e4700916508ce0b020cfc19f0bba37f20cfc2a51c1105a6b0e8837114205a40cf8de71c0e1ba42d2419f82ca170c0c881692362083c80583d909de22ac0e386e682d317e4407816904e63faa0b4c5f9101e3732094d5f70732075cb5141078cb259841ab40eb8cb212c4106808a81a70cbc19980a281530cbc1da407b874a01ea01ac5a50b8618e2016c3d9005a007c01a820f01524a6c08684f11c0d02a600f820f1c1e13bc70340358db24fdc284402d805a1b640e793f71c7900b66e6801f2982073c41c91810a9a00ac04f802d082e00d4219824f25ee08540838cfb082630040cf861708ca10fa01ac3d90a761b9a016c01f1b9a530441e8839230240148a7872b0faa00aca0c81b3106a451404396a10a62170c517824f094e15e200fc02d20d2007c01a93f701d500d67058d15216600d406990992c3a20f43ea81b9006a02a4857801f010e081a075c6d9025242d2054c0a901a7007c22290af01a6043427690aa81a7403c00f8431213e1114857803504a2382c0118d15216603ac06940359d02007c01a8449213100d600f844d034600d4086402d805a04340b4909909e242aa152c4f7021905a601690ab021a)) (q (ReplayFast.packedGroup 6 0x5da087c01b05860cdc1a486ad067a086c3c5959d105a22f44178891021603bc43181768217006c161834906aa55b485e833280d30d241ba8069073d03ce01b801b05860cdc021812907260cf43c9959d105a22f4079810b06aa1abc077968b02ed042e00d82c3066e0cf43c9959d105a22f444982e917220b9c35780ee81e70b0c19b8129067a1e4cace882d103a0e4c1d2835d06ae1b2c16383010177092406a40b3806e0ad405d80b307160e4c04c40d5857a0012059c01b008600dc15a80bb01e602bc1ba80b301aa1d4c1cf836301f7066ca918ce1011503560958129064502ce057803700360cd40b28043056a02ec079837501aa10d4aa5911f0165035609480d481e7044c09482a4817700dc15a8043003602ec089875305821cac0a086bd021d02ee01b82b5017503ae29080ea81df343c075d56d011502ee01b80af0086006c05d80eb0ea605041e5808281d70cdc149956d2c12022a05dc037066e006c0b280bb071603561aa80be817702bc3958043073e552c10b88230f16345c1b240af808600dc1ba801b06b206e415a82410ea604a41c58207021608343568713015e4c140d140af86b20ad4aa5824081371e2c364852501e60812021c03706ea0ef41cb839907161064021820f00360f743c586ad077a0e1418187130336057c04d834307a20ea204dc385078e224c18f809b064101a635683a506061c4c0cd835700d20b9c1a183c711260ccc174809b8a420e02034c78b00d1010e00d83dd0f160adc7f282191a2e2a5a01bc063006e006c05180430ea6035407183912cd602bc04d808b0176581c1c440bb80861d4c01b80d501c602bc1c8809b0e26006c051966b01160dd49524043806e010c06a80e3072202ea06ac9d513b60ae41c640bb8036028c02180af0d5a0ffc1ba839f01361c4c98b93050115010e01b83750252130c1c589e312e2276438980432a962772021c01b0146278c3569304806f006c051837500c6010c05d875302520f1c1c5803701aa1ab4075878b1316291c19c8131287a224c53740eb8036028c35680370f22208c2af82ed130a394c07781c481ab006c0518991057e39fc52c881b01ce29340a7889314e902e625080b88177018c32c81b3026e02ec2518ce1003602bc12c8083046e02f601e8412817704dc00d80a30d5e018c1ba808b0f22548c293855d248a06740cd9527111a222c04d838914ba21b48d384fd02f612dc07782df0041010e03186590366006c051831b06ba010c1aa80bb015e1ab43c581370ac2020c01e81850536104c7d984a300e6022c1e781388177006c021806301460dd41c9809b03363384a9180ea815f299452082b9057d026e5278a3305720d82039c3170729010e03181b30302006c0318753025202ea01bc21704320bb200dc289006e006c1de403780e60a240ae804301c6109401b809b051e02bc94092bb017a0ab4973823a817b038c2129151042608ea057c09b051e0574144803700e6010c071842523b655141579149017a082420882130cfa0edc589810e81370a2401b91db02ba010c03980e3084a026cac580af00c6029c05e8004815f4a04284409b80e6010ca968d3b267d01ce01b80d10512057402180e3084a476c68a929b27ee176c20880732b16029c1478d6b09320d2c0b18b0f07a501ce13f83910129010e0ae91db006e345414480430136034403993f70bb6104405780951ad60e7c40f80d50b3a19bc8df83d304020b9206ac695193102be13f80d127ee0442039c6f701a234548a080730d6e46fc14e92c50b3a09ec140828308221c6c94f409b81aa02bc99f954501f61e5c65f809a81f702bcaa2933f01aa057401b839f051e4bc41578203039e268a057c0af23b60a2401b815d01aa03ec46a8425073e043c95d83b7068e478c69d917913450466009925281f700dc0218d1523b602bc06a803f0df2170433a9253002619bc46a80fb10a2117207dc0371a2a02bc8ed88d502ba494c00a870107fa4bec0f084cc81ab010c05791db006e345414e828301aa1c0492985d3002a03ec5b18c130e2e3544301934281f7010c8ed82891a2a02bc0ae829d04fe215c28440d5806e3454021829d04fe0a240ae933f1826044405e826e8087057401b8d1501aa0dd459b8ccd0522308c99f954518260abc321804281ab333405791db052a1422057c03d224600dc36c92812536476c208815d0512551407d80d5064e1e5c05782ae81f7551499f91db0822057414493a5255e445c13f8cbf02210356381933f2a8a1b4c07d40af84fe044201bc03701aa02bc144815d076e04d40b3800b007a4fec14581412866050c0718119136e1f7c88b93a516920fd20b3c28902ba03541db833500c50576144801b8036018a01bc0d5001200dc610411190ae0e7c05340d582a602be01b8708814f0734031409b851e331a01bc09b006e1e8c13440378512029c004803701360504451823900c5029e0a9809b0e0e0acc9408d54806f035401b828901c6109404d806305120edc133810e806f029c37d85d101c60a2404d87f90c164b0c06a8037293a1a5c1db822d02ce0aac09a80470016147c294803d0cf605741188a6e814f0a2404d82ad0412035408883b7026a0a8204dc289015e4aec8ed9253051e00449579691014e026c1c880d5076e087c3028b7504860c6419a8331004e) (ReplayFast.packedGroup 6 0x35e13b801b063e072c09f40d58e761d3435a837b06da481c165834503ee3952067c6b50d6e024433383a90ae21ad435b80910cce038c4be86b50d6e0244333866d137a08641be813707061ad435b80910cce19b403e800d01c605048df86610e921d342a686a70e5603344d8899b139606ec2c9888d1112223c00d886d100e21543ed84ff265e033c23480f70a9e1f447a040bf80364d44031400d8ae202fc1c1800d0d6a1adc0488667136202fc1c1800d0d6a1adc048873b0e921d343cb8529011a297a05fc0e30d6a1adc04886670ae225f42948a24811b02341d68094811b46fc0028f5302290036071800d017e152c35a86b701221d340dd808d237e58bc00240bf8e9a471a006c74d238e0df4048874d0376023435a86b7237e1decb17800d04ea035400280be81ab4a54b628104817f26142948a52801b02443a681bb011a1ad435b91bf2c5e001400640918e9a1cec2ce80910f2e0f02048c6b70e761e5c1d986d30b3a1ddc3a680e301220ddc1c180d513f227bc18e80be81231cec2ce80e30f2e1ddc35b874d01aa0ecc36886b503261b4c50280d7012102fe023851b0ae227ea048c141017e44cc16e80911dc20df428f89a881af09ac12340d58eee0ecc0f382870cb500be3338221005d03163c88138818701548ec402f8cb200ba05ec497085902ee68a829c804300840ec402981a200a205ac01b02f102ce0b28196815f19645c940ab8156096a056cd1510b1026e02681e48007176c001409781fa4d7a045c01b085501de02e8076810b05d4115856d009a4b9c24c851523b62352038c071003601340688073a3b6587a038c04d25760792034c0b50425017e1e2822908a20212022c8a30219010e02f8a28806f01a4afb80710036010c0318037077a471c15b843d063e01a400481cd000a0f74022831b06a20c1c039820f2afe0df41f48d07070901ce022806900c6001400d807106a20c1c01b8009039a010c15b83bd01c6335420c837f070901c603183bd008a0d0c034927d000901a60388063003601140388037077a471c1ee80690bf20c6c02182b7063e29cc1074071808a00dc0e94069808a00dc0e98d15006e006c1de88c5045e2cdc9408097053901160218045056e018c32c92a300a7010c02282b7057a018a022c037003601a405180450762471c50780f927c2022c0294045808a0af41de406980d20f0c15e804480d301142fc80370036471c50780f927c201a418f83dd08060ea41a080d6808b00dc00d804500e2028c1f28a0f022501c60388045006e01ccafb8389238e03e49f0808b94fe0e34411898c80e701c401b8073238e283c07c93e1063e083c41183a880e757dc1e14071808a00dc02980690786026432c8799190e3d4c0834069941e5a8c1f44053857e26ec1c44045876257dc1de40438086011415e80370086074c022d5f70087010c01b83bd238e011474d8332808b00dc1de91c700360f740218045027e266c0328069015a2a3c245848d15962aa4029830880d300dc0228009027e010c4cd8065004a006c1ee852d06821e441de806907d2038c7f28d1502620df474b820b152d01a601b8045001204fc021899b00ca009400d83dd0a5a0d0411383bd10461ab41bf8fe5152e03e4366807122121534183964106125602022c13f077a00dc661841927c20d0c18d801b07ba089ca7e8a8e8087006c05180431476011403187530252130c4c08a4110462752022c04314760e3c1de80450189010e1c7801b014600dc8e383bd146a19643c982252ada553c2598981067e17e401080f111ae010c0394045891a02e451b40438f4a196400d848b0d06596c90d8685092619940f4860f01864f7c50e8352806f006c01b8043008a130c071839100d20ad415b843506c6044c18182332d1600dc03482b500860114261801b056e044c071843507220d8c38983a70792022c149809b0cc602e4196408b806e01a415a8043008a130c00d82b702261b24071843507220d8c19b87130d5a0dd4b3580eb018e0c3c2a682eb083901a602280e30086130c01b837500364c5c04580690576040421a8337194101a6021804509860e4498b808b01c6006c19e8349074a581c1614045808600dc1ba801b00d20aec15b804502520e4c4f3810101f62a52022c03700d20adc15d8043008a279c4f68753071625cc4f2954b01fe27a2022c03700d20adc15d80430036011455187530716267454c833501ce05340a78a912d162aba022c069006e0adc0218337008a1d4c1c580af133e2a6c40d80e71526053cb458ab0815f0e2c0218753006e0adc1ba801b015e02ccaa582b081670e2cb45835d017502be3c58337015e2304467815a815f1d4c10c82b70fc614d468b8992808b006c1ba8037008601a415d8435008a0d5419b956d1942022a022c2b70576006c0598a8d017605dc36480af11821f8c02280eb1539011619b82b705761964abf8535011626542518237008a02f462540b3816602ee0b080d481671b2c19b8177015e22e440c80bb02a102be0bb86ad066e006ca7c80ef153901a60218037003602bc05982c3066e03cc1a4878b00d20e2c19e959d043620b4417881d117a2244085810f06ae1b2c3758265061205440b08176821f006c161833706921ab419e821b0f165674416882f1122042c40b810f05ce04c4a1e82f51306))) (q (q (ReplayFast.packedGroup 6 0x1c16440bf800e02fa09fc00721d504e600382d6823b001c08e4135800e0fb2098c007114504ae00384288253001c1794127800e10fa090c00709490466003841a822b001c57a407d800e01f2089c00708110446003824a821f001c944410d800e0842085c00711cd02d600380b4820f001c1db4105800e2312080c00717ed03fe003962681fb001c51040fb800e573a07bc00729f503d6003832a81e7001c92040f1800e1eaa077c007154103ae003899a81cf001c57b40e5800e2aa206fc0071559035e003831281ab001c50540cf800e2b0a065c007161502ee0038b068173001c56e40b7800e2c0a059c007157502c6003813e815f001c54b40ad800e2ada04bc00713d502560038a8e8123001c471408f800e2392046c0071361022e0038afe8113001c586407b800e2af203bc007168d01be0038ab480a300140288497064d019e00384b4805b01ec128802d000e37743848f9f033e022c0378076805b001c128807b049e019c68a80410e123e7c0cf808b00de365473b84eb09b2023c21c808901da09cc7328e63005a01b43978e5e8117001c0c8816d139d022612884f309b2367c0d38dd280f7019c223804116fe112422283f708623e7c03d8fff008e13ac7fc407b80f639bc73384eb1cd101ee0208251011209cc011807b207640d48109027193602c4906861d0a02227c0b69145159a44ec2989485206101ee03d902509d6408a044c44f1bb901ee011816e80cf3fec820806700de4b82033c2511bb23fec81b8709208239ac03384450af60eac0c8829b05c23f9a033d041206e13ac81e40639c7a0394093824c8073333403780392c3e01bc2298488807f01ec4ff403980de476c01c81a500de476c226803e80b7001c05a86af04fa04dc027c043000e282c15d820e8087001c0314039818e001c0378299052a0a44033803701120234045829f007202dc0278857216e3f1c8ed8043213a110434490a0809f019c34f91db000e00dc0fe801b009e0abc0e791bb07ce2552027c007003600dc24587752c4e05c474481ad00c60c2402d804f081d023614a85948113001c05a8291006e4abc00d82950532094c1e6841b087e0aec0638527041e396c2ae842523262d8c8a583790709019e0038037255e006c8e3835f0ece0b4c1e683fb076a107c21481cf0106047412682e303990126239843a80830104024929b2085012681c91db09de4072020d0391dae476c278901c800f12a400392f6803b17dc3138abe800f476c00383df095202bc23b80892ada00740248659084d001e16d91db057a034404680670b760224ab6860f003a12a405c80490cb211742318459015a15043188319000e0614020408d8b7602e40468119085d023625480490cb2476c22e40898112002425481df006e184c00e8049057a0d440e9954b02820e2cb4589c71c3e0f2c76840898c260bf200ec4c3011257dc36d801c811357dc00e875300e1007600e81fe80cf1964033407b8d5e0bfc1264049966e57da001c6970005011602291db1bd1011612b83d900f601241478045004901ee037807a808b172c1ec816b1072460403d91851bf6071c022407b87b20fc46f440499b8636440ca8de8808b37a46f88adb09ca0a82020c41501a2235201ac2151412123450180b9141500be0068d151826492c99f400d8d6e091c01e8041001a006c06f400d8d6a1adc01793f70d6a1adc006873b0e921d343cb8035012e288c57c8ceb065100d600680350e9a18ac0f1400d8e761e5c1d986d3006a00343a6801b0ad61114b1986e6806b00d400d800d0e9a1ad435b8871236a01140f680d1012e0eb48df962f0c5206442008088808b476c9fb8414806b00343a680e302820112006c00d0d6e46d2006c00d23b61d3426486b50d6e024433391bf0cda1d2407187970dc221c400d962f0ae215ac01a844d08662ebc024807b202e136c80a8095099618ac0a993f7089501ee2788027206e3d64002937080932ebc76b8ec91d9638dc2e583db010e012201ac02107e60e0c20d400d8ae20032016c61d0069003606780e30282024406a800d0d6a1adc3338063003604d40de400d81aa033c07180b3026a003435a86b70122199c8df866d0cc21d342a686a701ae0e0c20d807b0b2622343f0886d0c4613f455084b70b26222442a81410196023401683bb15ee11ac99a83e1082e4f646be9240811b032c2c9888f0fb6222440382a325ba09dc04f80ba80f71adc35a80910cda199c071854d0cc246fc06780d501ae0e0c20d80b3026a1d34b00962d13f62a7c03d80f50fae1f6440391a70546070413b82f880f7038c2a680910d6e1ad433691bf0cce003406780d501ae0e0c4fd813502821cec3a4874d0f2e06d42b5812100f615d4046916715f902362b58b0109723caa03dd1bf153e0e9c3369601016601ec0d78ac1029e459c0468a5a81af0fcc512930301ce282a06ac0cf0d6a1adc0488667237e19b42a680e301aa035c10a83f303464c0c073c3310741035e1c1831281ab1ad435b80910cce19b419780cf01c6003435a86b70122199c336874d0a9a03541c2837d01cd035606780e3026a00340a086b50d6e024433680d501ae0a142b5930f1e45039e05983f30346164c44687e10c46323c0eb40d78d6e024435a862b15f2199c06780e3016604d40068141237e153406b84671e3d) (ReplayFast.packedGroup 6 0x84245849701ca033419d80eb00ae025c08b807b005e1e5c084837501fa4b0202bc0370105008601380ad016234540078043006e008424680e500ae025c08980c7001203ac2948d9480af015c03d8797021202a40374057a64220bc448855f070e48bc05882250446015c28d80eb00de0d9c06f4027894e010c01b80272cae3924004806100ce01a68ed80d10d85019e00293df06e101863d0801312ae47a41cd4027a3b6129c09440138002006c940816d00364a0403980130c22308c0c8800d0c1634548ed8bf50bf62c3c34b806107fa009c288806680c3093c206845d08f201f2009c611048e004c61186fb0c1634548ed81d5094e16d42fd840d08f24c3a02fc4d91ffd015e990882f104e1fb41c385610e220da40e184e703e5012e2f480a504c500ee0028042806b174c08a402381a6003e03c80d7044e008c080800f00ea006c07b80890a52156c28d808d0116433c0ed83e10232039c2cb80cd2be2222c4478761113a1f6c8ca805d029248d406a402380ea00343cb8d15004601d4071800f00f203dc02f85310a5200bc1c9813910e20232007c07501ee010c007802f06ea038c02f803b023200d405e80d7016e0e4c09c87e710e21fac04687e10a6900ee00780e301aa003c03c80e3007603dc02f85530b26222c8d380f700ea00bc071805f06ea1f9a01dc075001e3454006879700474bec05b400f81ee008c03c800f140e01d42bc801b2069008e007807900ea03dc0d980230916046406b8069011202dc582808d031a2234444886d10fa015c07993068047003c03c810100ea006c06b8089016e089c883888f0fb6093c24b80e7019a339405f805d011a012c0a480ae801f01e403a801b001e00ec0308023042a15b4063855b1cd1008e01d802280d3044c01a40618076031402e80430132283403289b500d2021201dc089001e01e403a801b01ae0e8c01d80e700ea006c062804300ca049c245814b011a2c5c0888f58807701d400d8079001e035c1d1855f01ee4c2c0d98101023202ec0f881ef0075003e06b8079001e022403091551112215440380c500ea006c0768021092e1fa407780e701724cbc97e872703620b7c13b83e1073a0dca030c0d7004701d400d80c50086019406a80830119003e04f80d500f2040407b809f00be031406b80ed0b32222c8d3804300c20a7c0118d150142024404780890fd2157c05c827f28460dd4097800f0f7620f440282791fba3f647e8961d0866476c0f5409f818a027c02e8043010a035c032808c810b01d40608084818b01d400d80011ba902ee1ba942315a901e607b80ba80eb03dc06580fb0176035c0628043019e035407a811d011201d40858133011901d62ad804d045605240ac805d00f201d40c7824506360384064411d819e038c06a40f5819e035407180cb01161b2406780d501ee02ec06b822701120514a17804d04560c6c9ac80f4819f03dc06580fb01760314021855d01ae149c59a888d117a21b43f08227066e04dc357853529ba13f4376808d011612dc36291e6818b03dc021811901ae02ec065822701f6033c06a83370a4e400c2ae86af111a03143f088bd011614d437683eb011a1b149d640cf819603dc05d80d7044e149c07180892a7e223445e811900860cdc793811d019e58e40454129800204a2099c065028d03de67080d70112053405b871101ee59ac8c180d50f12050a07bcce10112053405b871101ae129c021808d00ca03dc2b480d504c2022c95c84b70a6e220c3f7843681ef035c021808d00ca04d40a68ce101ee022405b871101960514355852b02fe59ac8b380d5096e04cc0b9414d8aca464472480d700860234032800901963384044852b2cd638a42b080d4828f0d5405341438432050a0a2c0d70112032c09a86ab0086035c4d9808d0112022c03286528287067467e4127892e0082057c0b70116347405c4095816601ec0578303012902f62b58d15092e4e6405e411d8d921474a7c411b84fe00ca089c0c1018e000404240bd88424b6497d856b28e206ac05e94468213003497d40a780020112041c0c1009a01ca02bc3d507ae0fac10484b700ae120a024c399005d00ce01c829c80630a3c7d8402b803619cc01b4017a6ae051c35e4001a7ee005c12880010036587a000c0312576005c12881dd00560c6c46a961f096e016c00080b5008659ac20593af0d5e049c0a1848b221d00ae0048251002e00c40ee8157014e00aa018c0391a2a00c414e8017023a0e640048d37006500c600b8d15051e00c408e800919861324019c35b009100c6004828f002e00e412881a10057016cb0f401784a20a6c004807502fa060c0c38017051e00c433b83bf13122a9c0c48037095e0a9c18840178012061c0c1817d009a01d414d803904a200cc68a829d06d64aec0a292c5097a262455388ef023616bc00b808300561cac1c984af043a45ec084829f022601045bd863f115244f44d28faf1f620b847dc4113809e02d418280d3066e293c1c48a5d037e296a015c39f13461dcc3ba8cc90e52479c56282af0056044c02340839376256c08e8049852e59ba00bd2c50b6201340198145023601d41b58aa72576061c0c1829b04a20124957842f1a2217cc1cf8017036d012625e8145082601241b74077826209f404186af00ed029e115804d031d001e00380a68287)) (q (ReplayFast.packedGroup 5 0xc1a391db0002104400fd1170075000e011801f008e00b400180b50a56041a017d1b523b616bc343402d8006007c0168141007a4fec02380e31fea1af402f402d9a2a007c01c80411ff6170c0008003005a3fb40b5883923024ccc35e85db0d7e1cac34c94510062110a016c00b005a1af40718130803f000c1aa401d8d7a01ca00bc6bd00ed001e0008190800700e40008003000e072409e804d05ee08240aa8157051e475c042800f806e01ca003c003001e00e40008d15032241dc096929b23b6104406d80b5009e00dc3c983832b3a007c416828f102e01941788b968007000404d834d23b6003c0008d150822000c02780370706001c14780170106019414d92e6802f0a3c01b834d02ae476c01c830d0cfa005c01e818500da007403d8460802f00049738037051e4adc017876d0eea017402d85db0649000e01d91db000210441a68157007234545f4830d00ae000c94d803d030a007403a807b0092018403f809d00664adc202876d0eea0e7c036874e80070d348ed800108222fa418681cf02ae00e468a810325ce478c0448003051e012402280630bb609ec35f84610d2e327c00b400380024b9c5f492b7005e10143ba805d0006587a044c0f1011200cc03180450b59022614789a30eea00ba043d2930075008608d8020806b00d4010408587c6008200ec01d004100de14f803680a70a7c029408383a2008203fc0e9004101f66a8802080f711c4010407981ba008203ac627004101be14f927c80cf0acc0104065855a0082030c0d900410176337802080af0954010404985020082022c2a9004100be8a4802080530a7c146401f9cea007c835816920c9009e009810c804b4c6c010401180921e8c1c5919b000a07e40fd828f004a45242f8866f24fe176c9fa80110332358c12e40258f4649f411f860518f900860108043004a01740138cc3005200148c7927c8053008469b8043006e476c087807304ce463c3124027804a010c058806501d500960108043004e00941cc8397005e015c014833501d500a60108009008600dc022834524fa0014014928100e5015e059807b012e208c075402f804200941c58399008634dc00080b3066e01141a18094804b00dc0108d150082010c0178d3727c24c7c1a18057000200946ee872f00f5015e068885f03e900be02b8009006e00ba02bc0211a2a00cc01b81b3018e024c00491db1b1e376c6e794c3018e363c049807f010e3744a1489c919aa50cc16a4027804e02b2017cd2b0275009e9d08021804e003c02180b1015a089401080b312f220bc44890bd200601ec07180968043003c01380ad0f2a02c468a8043006e) (q (ReplayFast.packedGroup 4 0x463c01740078006001c07c80010076001c00189bb0012002c6a983bf0782217c0fc876b03320c5493093f48017001c00189bb0086004435e4009800e0034536804301860024053800b04e20492006c00f0006001c4dd800d0086004403b400d846a48ac5aa963b233601e4147877e8013020402a40078006345400380e326aa0e5c01986bd001200dc1cb822f2472018c01c89c91eaa00a42dd85e48013000c003935501c61af4366876d072e002400080391eaa019c0e7801f008500260318039039e3d540334007800e00340218009000a2fa4610400d800e000c1a1804300de0012003cd1500060034003803300360004012801d00860d4400281cd060e011400b879d03160bfc02c824d04e2006200ec01b007200041a18cc321020074051966f14023a14091401d800200140e681cf007d001e00680030732000400d91db0d7a001c03b400d800600048ed801d001a104200ec0031a2a007466183990f3a010c1a880330e820014183830d008a09ec031401f80b2073413882ff049a00661778da0801b0d1400f4007868608d400c80868007000c006929b2a8a00f48ed80070086002400284110772008e08f8050801b000c00d800300e6476c2ed800d0d821a5c4db800100761edc2fa9112800f000c003802325361c22003c0070047) (ReplayFast.packedGroup 3 0x1928100060004002801302410016000800500e606a4001800100263454013813f00a600840254005800a4a040014005800a0a3c00180010026014c01a40058006000400991db00d601ca000c0010006001c00280032502174c92980ff025601a4082810d006e00ac00a807d004a0b642de92e706a100160019281000600140388355000f006c03440058006034402d80688007000c00480f91a2a001c004803d00060e5c117935500660134021835123b646d4002830b0b5e1edc33b80aa8013000401d80070012010c8ed91eb00461042004c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31518 : (runProg 6 (evenMask 217) (s31518,get4 s31518 0) p31518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h56 h82 h84 h86 h88 h90 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z7512 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z5137,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1854 100),(R Z6152 u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2671 u36 36),Z6831,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,Z7672,(R u1 Z195 1)⟩,⟨(R u86 Z1052 86),(R Z5308 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2024,(R Z6394 u88 88),Z2024,Z2024⟩,⟨(R Z2907 u88 88),Z6989,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z394,(R Z4748 u56 56),Z394,Z394⟩,⟨Z1363,Z5743,Z1363,Z1363⟩,⟨Z2189,Z6562,Z2189,Z2189⟩,⟨Z3115,Z7119,Z3115,Z3115⟩⟩,⟨⟨Z599,(R Z4922 u84 84),Z599,Z599⟩,⟨Z1510,Z6019,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6702,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7355,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7534 u88 88) u108 108),Z35⟩,⟨(R u15 Z764 15),(R Z5184 u56 56),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),Z6272,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),Z6865,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z249,Z3794,Z7711,Z249⟩,⟨Z1130,(R Z5461 u56 56),Z1130,Z1130⟩,⟨(R u100 Z2062 100),(R Z6432 u108 108),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2956 113),Z7053,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4778 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1397 26),(R Z5832 u56 56),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2248,Z6600,Z2248,Z2248⟩,⟨(R u127 Z3163 127),Z7144,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4980,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6062,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2504,Z6735,Z2504,Z2504⟩,⟨(R u127 Z3296 127),(R Z7389 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3644,(R Z7565 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5221 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1959 102),Z6311,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6895,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u86 Z290 86),Z3863,Z7746,(R u86 Z290 86)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5604,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2109,Z6492,Z2109,Z2109⟩,⟨(R (R Z3016 u90 90) u106 106),Z7081,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4845,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1414,(R Z5869 u56 56),Z1414,Z1414⟩,⟨Z2330,(R Z6635 u108 108),Z2330,Z2330⟩,⟨Z3214,Z7170,Z3214,Z3214⟩⟩,⟨⟨Z693,Z5042,Z693,Z693⟩,⟨(R Z1654 u88 88),Z6095,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2541,Z6778,Z2541,Z2541⟩,⟨Z3328,Z7431,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z147,Z3694,Z7631,Z147⟩,⟨Z975,(R (R Z5265 u56 56) u84 84),Z975,Z975⟩,⟨(R u102 Z1975 102),(R Z6358 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2806,(R Z6949 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),(R Z4247 u84 84),Z7767,(R u79 Z346 79)⟩,⟨(R u26 Z1292 26),Z5683,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u42 Z2143 42),Z6534,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3071,(R Z7102 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),Z4893,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z5988,Z1479,Z1479⟩,⟨(R u42 Z2367 42),Z6671,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3238 63),Z7331,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z721,(R Z5071 u84 84),Z721,Z721⟩,⟨Z1765,Z6125,Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z6807,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z7489 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3542,(R Z7516 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z751 79),Z5144,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1863 100),Z6159,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2679 100),Z6835,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R Z7679 u108 108),(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),(R Z5312 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,Z6402,Z2029,Z2029⟩,⟨(R Z2911 u88 88),Z6995,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),Z4753,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1371,Z5749,Z1371,Z1371⟩,⟨Z2211,Z6567,Z2211,Z2211⟩,⟨(R Z3121 u108 108),Z7124,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z608,(R Z4931 u84 84),Z608,Z608⟩,⟨(R u26 Z1519 26),Z6028,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6711,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7360,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7547 u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z768 15),Z5189,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1906 102),Z6290,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2738 113),(R Z6874 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3810,(R Z7723 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨Z1168,(R Z5485 u56 56),Z1168,Z1168⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6444,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u42 Z2968 42),Z7058,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4783 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R Z5836 u56 56),Z1402,Z1402⟩,⟨(R u42 Z2255 42),(R Z6611 u108 108),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3175,Z7157,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4991,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6068,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z6742,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),Z7395,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,Z7577,(R u1 Z104 1)⟩,⟨Z917,(R (R Z5244 u56 56) u84 84),Z917,Z917⟩,⟨(R u102 Z1963 102),Z6328,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2787 102),Z6925,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3874,Z7753,Z300⟩,⟨Z1261,Z5639,Z1261,Z1261⟩,⟨Z2128,Z6504,Z2128,Z2128⟩,⟨(R u63 Z3024 63),(R Z7085 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4853,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1439,Z5883,Z1439,Z1439⟩,⟨Z2345,Z6643,Z2345,Z2345⟩,⟨Z3220,Z7297,Z3220,Z3220⟩⟩,⟨⟨Z697,Z5047,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6106,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6792,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7445,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3707,Z7640,(R Z163 u36 36)⟩,⟨Z979,(R (R Z5289 u56 56) u84 84),Z979,Z979⟩,⟨Z2001,(R Z6364 u88 88),Z2001,Z2001⟩,⟨(R u127 Z2840 127),(R Z6955 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z359,(R Z4637 u56 56),(R Z7826 u108 108),Z359⟩,⟨(R u26 Z1300 26),(R Z5702 u56 56),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u42 Z2147 42),Z6539,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3091,Z7107,Z3091,Z3091⟩⟩,⟨⟨Z579,Z4900,Z579,Z579⟩,⟨Z1491,Z5995,Z1491,Z1491⟩,⟨Z2378,(R Z6679 u108 108),Z2378,Z2378⟩,⟨(R u127 Z3248 127),Z7335,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5098,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),Z6130,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),Z6819,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7500 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R Z7521 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z5167,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6167,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2687 100),Z6841,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7686,(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5441,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6408,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R Z7017 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4764,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5824,Z1388,Z1388⟩,⟨(R Z2236 u108 108),Z6580,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z7130,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4936 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u86 Z1534 86),Z6044,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2471,Z6719,Z2471,Z2471⟩,⟨(R u63 Z3270 63),(R Z7378 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R Z7552 u88 88) u108 108),(R u65 Z63 65)⟩,⟨(R u79 Z788 79),(R Z5209 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1951 102),Z6298,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2745 113),Z6882,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3817,Z7729,(R u102 Z277 102)⟩,⟨(R Z1179 u88 88),Z5498,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2072 102),Z6454,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u42 Z2982 42),(R Z7063 u108 108),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u26 Z471 26),Z4807,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1406 26),Z5856,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2295,Z6618,Z2295,Z2295⟩,⟨Z3196,Z7161,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),(R Z5009 u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z6079,Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z6746,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R Z7399 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,Z7590,(R u65 Z118 65)⟩,⟨Z941,(R Z5252 u84 84),Z941,Z941⟩,⟨(R u102 Z1967 102),Z6344,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2791 102),Z6931,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,Z7757,(R u79 Z328 79)⟩,⟨Z1280,(R Z5651 u56 56),Z1280,Z1280⟩,⟨(R Z2134 u106 106),(R Z6516 u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z7090 u88 88) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4857,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5960,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2351,Z6652,Z2351,Z2351⟩,⟨Z3225,(R Z7308 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z708,(R Z5055 u56 56),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6798 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R Z7469 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3716,Z7646,(R Z167 u36 36)⟩,⟨Z989,(R (R Z5300 u56 56) u84 84),Z989,Z989⟩,⟨Z2006,(R Z6374 u88 88),Z2006,Z2006⟩,⟨(R u127 Z2849 127),Z6969,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z372,Z4733,(R Z7836 u108 108),Z372⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5726,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u42 Z2151 42),Z6547,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3096,Z7111,Z3096,Z3096⟩⟩,⟨⟨Z586,(R Z4904 u84 84),Z586,Z586⟩,⟨Z1497,Z6003,Z1497,Z1497⟩,⟨(R u102 Z2388 102),(R Z6687 u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3252 127),Z7341,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5116,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1799 100),Z6136,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2633 113),Z6823,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z7504 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7527 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z5178,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),Z6246,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),Z6846,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,Z7694,(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5452,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u102 Z2058 102),Z6416,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2947 113),(R Z7029 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4769 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5828,Z1393,Z1393⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z7134,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4962,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1541 86),Z6056,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2479,Z6730,Z2479,Z2479⟩,⟨(R u127 Z3292 127),(R Z7383 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3635,(R (R Z7559 u88 88) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z792 79),(R Z5216 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1955 102),Z6306,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2775 u22 22) u56 56),Z6889,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u86 Z285 86),Z3858,(R Z7736 u108 108),(R u86 Z285 86)⟩,⟨Z1190,Z5504,Z1190,Z1190⟩,⟨(R u42 Z2084 42),(R Z6473 u108 108),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3012 u106 106),Z7070,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z486,Z4812,Z486,Z486⟩,⟨(R u26 Z1410 26),(R Z5861 u56 56),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2319,Z6627,Z2319,Z2319⟩,⟨Z3208,(R Z7165 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z689,Z5031,Z689,Z689⟩,⟨Z1630,Z6087,Z1630,Z1630⟩,⟨(R u113 Z2531 113),Z6768,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7410 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z7611,(R u65 Z129 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5257 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u102 Z1971 102),(R Z6350 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6941 u108 108),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3885,(R Z7761 u108 108),(R u79 Z340 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5658,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2139 42),Z6526,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3057 127),(R Z7094 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4880 u56 56),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1452,Z5980,Z1452,Z1452⟩,⟨Z2358,Z6660,Z2358,Z2358⟩,⟨Z3229,(R (R Z7315 u88 88) u108 108),Z3229,Z3229⟩⟩,⟨⟨Z716,(R Z5061 u84 84),Z716,Z716⟩,⟨Z1712,Z6121,Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R Z6803 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R Z7479 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3727,(R Z7655 u108 108),(R u100 Z182 100)⟩,⟨(R Z1044 u22 22),(R (R Z5304 u56 56) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2015,(R (R Z6384 u88 88) u108 108),Z2015,Z2015⟩,⟨Z2886,(R Z6977 u108 108),Z2886,Z2886⟩⟩,⟨⟨Z380,Z4740,(R Z7845 u108 108),Z380⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5731,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u42 Z2155 42),Z6555,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3106,Z7115,Z3106,Z3106⟩⟩,⟨⟨Z590,Z4913,Z590,Z590⟩,⟨Z1503,(R Z6011 u108 108),Z1503,Z1503⟩,⟨(R Z2397 u106 106),Z6696,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3256 127),Z7350,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5132,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1847 100),Z6144,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2647,Z6827,Z2647,Z2647⟩,⟨Z3500,(R Z7508 u88 88),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R Z7513 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z5140,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1856 100),Z6155,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6832,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z199 1),Z3741,(R Z7673 u108 108),(R u1 Z199 1)⟩,⟨(R u86 Z1053 86),(R Z5309 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2025,(R Z6398 u88 88),Z2025,Z2025⟩,⟨(R Z2908 u88 88),Z6990,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z4749,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,(R Z5744 u56 56),Z1364,Z1364⟩,⟨Z2191,Z6563,Z2191,Z2191⟩,⟨(R Z3118 u108 108),Z7120,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z602,(R Z4924 u84 84),Z602,Z602⟩,⟨(R u26 Z1512 26),Z6023,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6703,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7356,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z7535 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z5186,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),(R Z6276 u108 108),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),Z6868,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z258,Z3795,Z7715,Z258⟩,⟨Z1153,Z5462,Z1153,Z1153⟩,⟨Z2064,Z6434,Z2064,Z2064⟩,⟨(R u113 Z2958 113),(R Z7054 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4780 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1398 26),Z5833,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2249,Z6603,Z2249,Z2249⟩,⟨(R u127 Z3164 127),(R Z7147 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4987,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6063,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2505 u108 108),Z6736,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3297 127),(R Z7390 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z7566 u88 88),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5236 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1960 102),Z6312,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2781,Z6899,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z291 102),Z3864,(R Z7749 u108 108),(R u102 Z291 102)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5605 u56 56),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2121,Z6494,Z2121,Z2121⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7082 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4846 u56 56),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1426,(R Z5870 u56 56),Z1426,Z1426⟩,⟨Z2342,(R Z6636 u108 108),Z2342,Z2342⟩,⟨Z3215,Z7171,Z3215,Z3215⟩⟩,⟨⟨Z694,Z5043,Z694,Z694⟩,⟨Z1655,Z6096,Z1655,Z1655⟩,⟨(R u49 Z2542 49),Z6781,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7433,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3696,Z7632,Z152⟩,⟨Z976,(R Z5266 u84 84),Z976,Z976⟩,⟨(R u102 Z1976 102),(R Z6360 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u63 Z2826 63),(R Z6951 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,(R Z4541 u56 56),Z7768,Z349⟩,⟨(R u26 Z1294 26),Z5694,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u42 Z2144 42),Z6535,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3085,Z7104,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),(R Z4895 u56 56),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,Z5990,Z1480,Z1480⟩,⟨(R Z2372 u38 38),Z6672,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3239 63),Z7332,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z722,(R Z5072 u84 84),Z722,Z722⟩,⟨(R Z1786 u36 36),Z6126,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),Z6808,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R Z7490 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R (R Z7517 u88 88) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R Z5145 u56 56),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u100 Z1865 100) u108 108),Z6160,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u100 Z2681 100),Z6836,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R Z7680 u108 108),(R u65 Z221 65)⟩,⟨Z1063,Z5431,Z1063,Z1063⟩,⟨Z2030,Z6404,Z2030,Z2030⟩,⟨Z2912,Z6999,Z2912,Z2912⟩⟩,⟨⟨(R Z404 u88 88),Z4755,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1375,(R Z5750 u56 56),Z1375,Z1375⟩,⟨Z2212,Z6568,Z2212,Z2212⟩,⟨(R Z3122 u108 108),Z7125,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z612,(R Z4933 u84 84),Z612,Z612⟩,⟨(R u86 Z1528 86),Z6031,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6712,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z7361,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7548 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z5190 u56 56),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,Z6292,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R Z6875 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3811,(R Z7724 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1171,Z5495,Z1171,Z1171⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6448,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u42 Z2977 42),Z7059,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z455,Z4800,Z455,Z455⟩,⟨Z1403,Z5853,Z1403,Z1403⟩,⟨(R u42 Z2258 42),(R Z6612 u108 108),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3177,(R Z7158 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R Z4999 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6071,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2520 49),(R Z6743 u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3316,Z7396,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R Z7583 u108 108),(R u65 Z115 65)⟩,⟨Z922,(R Z5245 u84 84),Z922,Z922⟩,⟨(R u102 Z1964 102),Z6336,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u86 Z2788 86),(R Z6927 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R Z7754 u108 108),(R u15 Z308 15)⟩,⟨Z1273,Z5643,Z1273,Z1273⟩,⟨(R Z2130 u106 106),Z6507,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),(R Z7087 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4854,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5911,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2347,Z6647,Z2347,Z2347⟩,⟨Z3221,Z7300,Z3221,Z3221⟩⟩,⟨⟨Z702,(R Z5051 u56 56),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6108,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6794 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z7446,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3708,Z7641,(R Z164 u36 36)⟩,⟨Z980,(R Z5290 u84 84),Z980,Z980⟩,⟨Z2002,(R Z6368 u88 88),Z2002,Z2002⟩,⟨(R u127 Z2841 127),(R Z6956 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z365,Z4680,(R Z7833 u108 108),Z365⟩,⟨(R u26 Z1301 26),Z5704,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u42 Z2148 42),Z6540,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3093,Z7108,Z3093,Z3093⟩⟩,⟨⟨Z580,(R Z4901 u56 56),Z580,Z580⟩,⟨Z1494,Z5996,Z1494,Z1494⟩,⟨(R u102 Z2382 102),(R Z6680 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),Z7336,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5099 u56 56),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1796 100),Z6131,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2623 113),Z6820,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,(R Z7501 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z7524 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z5168,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6168,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u100 Z2690 100),Z6842,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7690,(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5442,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6410,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u113 Z2940 113),Z7018,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4765 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R Z5825 u56 56),Z1389,Z1389⟩,⟨(R Z2237 u108 108),(R Z6583 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z7131,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4954,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u86 Z1535 86),(R Z6048 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2476,Z6720,Z2476,Z2476⟩,⟨(R u63 Z3271 63),Z7379,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3620,(R Z7553 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z789 79),(R Z5210 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1952 102),Z6300,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2750,Z6883,Z2750,Z2750⟩⟩,⟨⟨(R u86 Z281 86),Z3823,Z7730,(R u86 Z281 86)⟩,⟨(R Z1180 u88 88),Z5499,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2073 100),Z6455,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u42 (R u26 Z2984 26) 42),Z7065,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R u42 Z472 42),Z4809,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u26 Z1407 26),(R Z5857 u56 56),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2300,Z6619,Z2300,Z2300⟩,⟨Z3197,Z7162,Z3197,Z3197⟩⟩,⟨⟨Z671,Z5010,Z671,Z671⟩,⟨Z1617,Z6080,Z1617,Z1617⟩,⟨(R u113 Z2527 113),Z6747,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7400 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7595,(R u65 Z126 65)⟩,⟨Z960,(R Z5254 u84 84),Z960,Z960⟩,⟨(R u102 Z1968 102),Z6346,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u86 Z2792 86),(R Z6932 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,Z7758,(R u79 Z331 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5652,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2135,Z6518,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z7091 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4858,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1445 u84 84),(R Z5974 u88 88),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2352,(R Z6655 u108 108),Z2352,Z2352⟩,⟨Z3226,(R Z7309 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z710,Z5056,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6116 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6800 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3378,Z7470,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3719,(R Z7647 u108 108),(R u100 Z174 100)⟩,⟨Z990,(R Z5301 u84 84),Z990,Z990⟩,⟨Z2007,(R Z6378 u88 88),Z2007,Z2007⟩,⟨(R u127 Z2850 127),Z6970,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z375,(R Z4734 u84 84),Z7839,Z375⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5727,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u42 Z2152 42),Z6548,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3097,Z7112,Z3097,Z3097⟩⟩,⟨⟨Z587,Z4906,Z587,Z587⟩,⟨Z1499,Z6004,Z1499,Z1499⟩,⟨(R u102 Z2389 102),(R Z6688 u108 108),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3253 127),Z7342,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5124 u56 56),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1800 100),Z6139,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2634 113),(R Z6824 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,(R Z7505 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7528 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z5179,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z6248,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2705 49),Z6847,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,Z7695,(R u65 Z239 65)⟩,⟨(R u86 Z1122 86),Z5453,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u102 Z2059 102),Z6420,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2952 113),(R Z7030 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4771 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z5829 u56 56),Z1394,Z1394⟩,⟨(R u42 Z2243 42),Z6595,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3153 127),Z7135,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4963 u56 56),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,Z6058,Z1542,Z1542⟩,⟨(R Z2501 u108 108),Z6732,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3293 127),Z7386,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R Z7560 u88 88) u108 108),(R u65 Z68 65)⟩,⟨(R u79 Z793 79),(R Z5218 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1956 102),Z6308,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6890,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u86 Z287 86),Z3859,Z7739,(R u86 Z287 86)⟩,⟨Z1199,(R Z5506 u56 56),Z1199,Z1199⟩,⟨(R u42 Z2089 42),(R Z6474 u108 108),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z3013 u90 90),Z7071,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z496,Z4827,Z496,Z496⟩,⟨Z1411,Z5864,Z1411,Z1411⟩,⟨Z2326,Z6628,Z2326,Z2326⟩,⟨Z3209,(R Z7166 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z690,Z5032,Z690,Z690⟩,⟨Z1631,Z6088,Z1631,Z1631⟩,⟨(R u113 Z2534 113),Z6769,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7416,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R Z7625 u108 108),(R u65 Z130 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5262 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u102 Z1972 102),(R Z6352 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u86 Z2797 86),Z6943,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4241 u56 56) u84 84),(R Z7762 u108 108),(R u79 Z341 79)⟩,⟨(R Z1287 u81 81),Z5659,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2140 42),Z6528,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3061 127),Z7095,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4889,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5984,Z1470,Z1470⟩,⟨(R u42 Z2360 42),Z6663,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3233 63),(R Z7319 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z718,(R Z5062 u84 84),Z718,Z718⟩,⟨(R (R Z1735 u36 36) u38 38),Z6122,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6804 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3395,(R Z7480 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3729,(R Z7662 u108 108),(R u100 Z185 100)⟩,⟨(R Z1046 u22 22),(R Z5305 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R Z6386 u88 88),Z2016,Z2016⟩,⟨Z2891,Z6979,Z2891,Z2891⟩⟩,⟨⟨Z383,Z4745,(R Z7847 u108 108),Z383⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨(R u42 Z2156 42),Z6556,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3108,Z7116,Z3108,Z3108⟩⟩,⟨⟨Z591,Z4917,Z591,Z591⟩,⟨Z1504,(R Z6012 u108 108),Z1504,Z1504⟩,⟨Z2401,Z6698,Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7351,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5134,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1848 100),Z6147,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6828,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3505,(R Z7509 u88 88),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7514 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z5142,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1857 100),Z6156,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6833,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,Z7677,(R u1 Z200 1)⟩,⟨(R u86 Z1057 86),(R (R Z5310 u56 56) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2027,(R Z6399 u88 88),Z2027,Z2027⟩,⟨(R Z2909 u88 88),Z6991,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z401,Z4750,Z401,Z401⟩,⟨Z1366,Z5746,Z1366,Z1366⟩,⟨Z2203,Z6564,Z2203,Z2203⟩,⟨Z3119,Z7122,Z3119,Z3119⟩⟩,⟨⟨Z603,(R Z4925 u84 84),Z603,Z603⟩,⟨(R u26 Z1513 26),Z6024,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6707,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7357 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7538 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z5187 u56 56),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),Z6280,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),Z6872,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3799,Z7720,(R Z268 u22 22)⟩,⟨Z1154,Z5463,Z1154,Z1154⟩,⟨Z2065,Z6438,Z2065,Z2065⟩,⟨Z2961,Z7056,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4781 u56 56) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5834,Z1400,Z1400⟩,⟨Z2252,Z6604,Z2252,Z2252⟩,⟨(R u127 Z3165 127),Z7151,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4988 u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6064,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6737,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z7391 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,Z7567,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5241 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1961 102),Z6320,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2782 102),Z6900,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3866,Z7751,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨Z2122,Z6495,Z2122,Z2122⟩,⟨Z3018,(R Z7083 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4848,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1427,Z5871,Z1427,Z1427⟩,⟨Z2343,Z6639,Z2343,Z2343⟩,⟨Z3216,Z7172,Z3216,Z3216⟩⟩,⟨⟨Z695,(R Z5044 u56 56),Z695,Z695⟩,⟨(R Z1656 u88 88),Z6099,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2543 49),Z6782,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z7441,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3697,Z7633,Z158⟩,⟨Z977,(R Z5267 u84 84),Z977,Z977⟩,⟨Z1977,(R Z6362 u88 88),Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6953 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,(R Z4543 u56 56),(R Z7789 u108 108),Z353⟩,⟨(R u26 Z1295 26),(R Z5695 u56 56),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u42 Z2145 42),Z6536,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3086,Z7105,Z3086,Z3086⟩⟩,⟨⟨Z565,Z4897,Z565,Z565⟩,⟨Z1482,Z5991,Z1482,Z1482⟩,⟨(R u102 Z2376 102),(R Z6675 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3242 63),Z7333,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z723,Z5090,Z723,Z723⟩,⟨(R Z1787 u36 36),Z6127,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),Z6817,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,(R (R Z7496 u88 88) u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R Z7518 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z5147,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6164,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2684,Z6837,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z7681 u108 108),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),Z5432,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2039,Z6406,Z2039,Z2039⟩,⟨(R u49 Z2920 49),Z7000,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z405 u88 88),Z4756,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1376,(R Z5751 u56 56),Z1376,Z1376⟩,⟨Z2214,Z6575,Z2214,Z2214⟩,⟨(R Z3123 u108 108),Z7126,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4934 u56 56) u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1529,Z6032,Z1529,Z1529⟩,⟨Z2454,Z6713,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z7365 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7549 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R Z5191 u56 56),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1917,(R Z6294 u88 88),Z1917,Z1917⟩,⟨(R u113 Z2743 113),(R Z6876 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3813,(R Z7726 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R Z5496 u56 56),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2070 102),Z6450,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u26 Z2978 26),Z7060,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z459,Z4801,Z459,Z459⟩,⟨Z1404,(R Z5854 u56 56),Z1404,Z1404⟩,⟨Z2261,Z6615,Z2261,Z2261⟩,⟨Z3194,Z7159,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z5000,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6075,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7397,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,Z7585,(R u65 Z116 65)⟩,⟨Z939,(R Z5246 u84 84),Z939,Z939⟩,⟨(R u102 Z1965 102),Z6338,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6929,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3876,Z7755,(R u15 Z309 15)⟩,⟨Z1274,Z5648,Z1274,Z1274⟩,⟨(R Z2131 u106 106),Z6508,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R Z7088 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4855,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5954,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2348,Z6648,Z2348,Z2348⟩,⟨Z3222,Z7304,Z3222,Z3222⟩⟩,⟨⟨Z703,Z5052,Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6110,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6795 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z7448 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3710,Z7642,(R Z165 u36 36)⟩,⟨Z987,(R Z5298 u84 84),Z987,Z987⟩,⟨Z2003,(R Z6370 u88 88),Z2003,Z2003⟩,⟨(R u127 Z2846 127),(R Z6957 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,(R Z4681 u56 56),(R Z7834 u108 108),Z366⟩,⟨(R u26 Z1304 26),(R Z5706 u56 56),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u42 Z2149 42),Z6543,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3094,Z7109,Z3094,Z3094⟩⟩,⟨⟨Z581,(R Z4902 u56 56),Z581,Z581⟩,⟨Z1495,Z5999,Z1495,Z1495⟩,⟨(R u102 Z2383 102),(R Z6683 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R Z7338 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5101,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1797 100),Z6132,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2624 113),Z6821,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z7502 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z7525 u88 88),(R u65 Z21 65)⟩,⟨Z758,(R Z5169 u56 56),Z758,Z758⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z6240 u88 88),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R Z2695 u84 84),(R Z6843 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z7692 u108 108),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5443,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6412,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u113 Z2943 113),Z7021,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4766,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,Z5826,Z1390,Z1390⟩,⟨(R Z2238 u108 108),(R Z6584 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7132 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4955,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1536,Z6052,Z1536,Z1536⟩,⟨Z2477,(R Z6726 u108 108),Z2477,Z2477⟩,⟨(R u63 Z3274 63),Z7380,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R Z7557 u88 88) u108 108),(R u65 Z65 65)⟩,⟨(R u79 Z790 79),(R Z5211 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1953 102),Z6302,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2753,Z6885,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z282 102),Z3830,Z7731,(R u102 Z282 102)⟩,⟨Z1187,(R Z5500 u56 56),Z1187,Z1187⟩,⟨(R u100 Z2074 100),Z6463,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2992,Z7066,Z2992,Z2992⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z4810 u56 56),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u26 Z1408 26),Z5858,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2316,Z6623,Z2316,Z2316⟩,⟨Z3200,(R Z7163 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z679,Z5011,Z679,Z679⟩,⟨Z1627,(R Z6083 u108 108),Z1627,Z1627⟩,⟨(R u113 Z2528 113),Z6766,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,(R Z7401 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7596,(R u65 Z127 65)⟩,⟨Z961,(R (R Z5255 u56 56) u84 84),Z961,Z961⟩,⟨(R u102 Z1969 102),Z6347,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),Z6936,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3883,(R Z7759 u108 108),(R u79 Z334 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5655,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u42 Z2137 42),Z6520,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3051 127),(R Z7092 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4877,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5976 u88 88),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u42 Z2354 42),(R Z6656 u108 108),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3227,(R Z7310 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z714,(R Z5058 u84 84),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6118,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6801 u88 88) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z7471,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3722,Z7649,(R u100 Z176 100)⟩,⟨(R Z994 u18 18),(R Z5302 u84 84),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2009,(R Z6380 u88 88),Z2009,Z2009⟩,⟨(R u127 Z2852 127),Z6971,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,Z4736,Z7841,Z377⟩,⟨(R u26 Z1311 26),Z5728,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u42 Z2153 42),(R Z6551 u108 108),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3099,(R Z7113 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z588,Z4908,Z588,Z588⟩,⟨Z1500,Z6007,Z1500,Z1500⟩,⟨Z2390,Z6691,Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z7343,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5125,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z6140,Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6825,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R Z7506 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7529 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R Z5180 u56 56),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z6255,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6851 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3773,Z7696,Z244⟩,⟨(R (R u86 Z1126 86) u88 88),Z5458,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u102 Z2060 102),Z6423,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2953 113),Z7031,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4772 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1395 26),Z5830,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u42 Z2245 42),Z6596,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3154 127),Z7136,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4964,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1546 86),Z6059,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2502 u108 108),Z6733,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3294 127),Z7387,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3641,(R Z7561 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z794 79),(R (R Z5219 u56 56) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1957 102),Z6309,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6891,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z288 102),Z3860,Z7741,(R u102 Z288 102)⟩,⟨(R Z1203 u22 22),(R Z5507 u56 56),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2095,(R Z6476 u108 108),Z2095,Z2095⟩,⟨(R (R Z3014 u90 90) u106 106),Z7075,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4835 u56 56),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1412,Z5865,Z1412,Z1412⟩,⟨Z2327,Z6631,Z2327,Z2327⟩,⟨Z3210,Z7167,Z3210,Z3210⟩⟩,⟨⟨Z691,(R Z5033 u56 56),Z691,Z691⟩,⟨Z1645,Z6090,Z1645,Z1645⟩,⟨(R u113 Z2537 113),(R Z6774 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z7422,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3690,(R Z7626 u108 108),Z141⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5263 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u102 Z1973 102),(R Z6354 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6947 u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4243 u56 56) u84 84),Z7765,(R u79 Z343 79)⟩,⟨(R u26 Z1289 26),(R Z5660 u56 56),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u42 Z2141 42),Z6530,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3062 127),Z7096,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4890,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5986,Z1471,Z1471⟩,⟨(R u42 Z2361 42),Z6664,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3235 63),Z7320,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,(R Z5069 u84 84),Z719,Z719⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6123,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6805 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3397,(R Z7481 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3733,(R Z7668 u108 108),(R Z188 u84 84)⟩,⟨(R Z1048 u22 22),(R Z5306 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,(R Z6388 u88 88),Z2019,Z2019⟩,⟨Z2902,Z6981,Z2902,Z2902⟩⟩,⟨⟨Z390,Z4746,(R Z7848 u108 108),Z390⟩,⟨Z1343,Z5739,Z1343,Z1343⟩,⟨(R u42 Z2159 42),Z6558,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3110,Z7117,Z3110,Z3110⟩⟩,⟨⟨Z593,(R Z4918 u56 56),Z593,Z593⟩,⟨(R u26 Z1506 26),Z6015,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6699,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z7353,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5135 u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1850 100),Z6148,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2669 u56 56),Z6829,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3506,(R Z7510 u88 88),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R Z7515 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z5143,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1860 100),Z6158,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2678,(R Z6834 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R Z7678 u108 108),(R u1 Z201 1)⟩,⟨(R u86 Z1058 86),(R (R Z5311 u56 56) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2028,(R Z6400 u88 88),Z2028,Z2028⟩,⟨(R Z2910 u88 88),Z6994,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4751 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,(R Z5747 u56 56),Z1369,Z1369⟩,⟨Z2204,Z6566,Z2204,Z2204⟩,⟨(R Z3120 u108 108),(R Z7123 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z605,(R Z4926 u84 84),Z605,Z605⟩,⟨Z1516,Z6027,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6708,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7359,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7541 u88 88) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z5188,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),Z6284,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),Z6873,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3800,Z7722,(R (R Z270 u22 22) u38 38)⟩,⟨Z1167,Z5484,Z1167,Z1167⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6442,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z2965,Z7057,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4782 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R Z5835 u56 56),Z1401,Z1401⟩,⟨(R u42 Z2254 42),Z6608,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3166 127),(R Z7153 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4989,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6067,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z6738,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),Z7393,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z7573 u108 108),(R u1 Z92 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R Z5243 u84 84),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨(R u102 Z1962 102),Z6323,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u86 Z2783 86),Z6920,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3868,Z7752,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1236 26),Z5628,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2125,Z6496,Z2125,Z2125⟩,⟨(R u63 Z3023 63),(R Z7084 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4851,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1430,(R Z5872 u56 56),Z1430,Z1430⟩,⟨Z2344,Z6640,Z2344,Z2344⟩,⟨Z3219,Z7295,Z3219,Z3219⟩⟩,⟨⟨Z696,Z5045,Z696,Z696⟩,⟨(R Z1657 u88 88),Z6100,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2544 49),Z6786,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,Z7443,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z162,Z3703,(R Z7638 u108 108),Z162⟩,⟨Z978,(R Z5288 u84 84),Z978,Z978⟩,⟨Z1978,(R Z6363 u88 88),Z1978,Z1978⟩,⟨(R u127 Z2837 127),(R (R Z6954 u88 88) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z356,Z4636,(R Z7790 u108 108),Z356⟩,⟨(R u26 Z1298 26),Z5698,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u42 Z2146 42),Z6538,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3087,Z7106,Z3087,Z3087⟩⟩,⟨⟨Z574,(R Z4898 u56 56),Z574,Z574⟩,⟨Z1490,Z5992,Z1490,Z1490⟩,⟨Z2377,(R Z6676 u108 108),Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z7334,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),Z5091,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),Z6128,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),Z6818,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R Z7498 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R Z7519 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z5166,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1867 100),Z6166,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2685 100),Z6838,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7685,(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5440 u56 56),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6407,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u49 Z2921 49),Z7016,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z4757,Z406,Z406⟩,⟨Z1381,Z5823,Z1381,Z1381⟩,⟨Z2230,Z6576,Z2230,Z2230⟩,⟨Z3124,Z7127,Z3124,Z3124⟩⟩,⟨⟨(R Z614 u108 108),(R Z4935 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1530,Z6040,Z1530,Z1530⟩,⟨Z2465,(R Z6717 u88 88),Z2465,Z2465⟩,⟨(R u63 Z3268 63),Z7376,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7551 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z787 79),Z5192,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R Z6296 u88 88),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6877 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3816,Z7727,(R u86 Z276 86)⟩,⟨(R Z1177 u88 88),Z5497,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2071 102),Z6452,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z7061,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R u26 Z465 26),Z4802,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1405 26),Z5855,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2267 u36 36),Z6616,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3195,Z7160,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z5008,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6076,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6745,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z7398 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,Z7587,(R u65 Z117 65)⟩,⟨Z940,(R Z5247 u84 84),Z940,Z940⟩,⟨(R u102 Z1966 102),Z6342,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2790,Z6930,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z3878,Z7756,(R u15 Z320 15)⟩,⟨Z1277,(R Z5650 u56 56),Z1277,Z1277⟩,⟨(R Z2133 u106 106),Z6512,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z7089 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4856 u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1443 u90 90),Z5959,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u42 Z2349 42),Z6651,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3224,Z7306,Z3224,Z3224⟩⟩,⟨⟨Z704,(R Z5054 u56 56),Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6112,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R Z6796 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3373,Z7451,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3715,Z7645,(R Z166 u36 36)⟩,⟨Z988,(R Z5299 u84 84),Z988,Z988⟩,⟨Z2004,(R Z6372 u88 88),Z2004,Z2004⟩,⟨(R u127 Z2847 127),(R Z6958 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z369,Z4696,(R Z7835 u108 108),Z369⟩,⟨(R u26 Z1307 26),Z5707,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u42 Z2150 42),Z6544,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3095,Z7110,Z3095,Z3095⟩⟩,⟨⟨Z585,Z4903,Z585,Z585⟩,⟨Z1496,Z6000,Z1496,Z1496⟩,⟨Z2384,(R Z6684 u108 108),Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z7340,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5115,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1798 100),Z6135,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2632 113),Z6822,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z7503 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R (R Z7526 u88 88) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z5170,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨Z2700,Z6845,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7693,(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5451 u56 56),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6415,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u113 Z2946 113),Z7026,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4767,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,Z5827,Z1392,Z1392⟩,⟨(R Z2240 u108 108),Z6587,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z7133,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,Z4960,Z618,Z618⟩,⟨(R u86 Z1540 86),Z6055,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2478,Z6727,Z2478,Z2478⟩,⟨(R u127 Z3291 127),Z7382,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R (R Z7558 u88 88) u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z791 79),(R Z5214 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1954 102),Z6304,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6887 u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3854,Z7732,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1188,(R Z5503 u56 56),Z1188,Z1188⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨Z3002,Z7067,Z3002,Z3002⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4811,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u26 Z1409 26),Z5859,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2318,Z6624,Z2318,Z2318⟩,⟨Z3203,(R Z7164 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z688,Z5030,Z688,Z688⟩,⟨Z1629,(R Z6084 u108 108),Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6767,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,(R Z7403 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7604,(R u65 Z128 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5256 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u102 Z1970 102),Z6348,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u86 Z2794 86),Z6939,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3884,(R Z7760 u108 108),(R u79 Z335 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5657,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2138 42),Z6522,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3056 127),(R Z7093 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4879,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R u42 Z2355 42),Z6659,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3228,(R Z7313 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z715,(R Z5060 u84 84),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6120,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6802 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3392,Z7473,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3725,Z7651,(R u100 Z180 100)⟩,⟨Z1023,(R Z5303 u84 84),Z1023,Z1023⟩,⟨Z2010,(R (R Z6383 u88 88) u108 108),Z2010,Z2010⟩,⟨Z2855,Z6975,Z2855,Z2855⟩⟩,⟨⟨Z378,Z4738,(R Z7843 u108 108),Z378⟩,⟨(R u26 (R Z1313 u18 18) 26),(R Z5729 u56 56),(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨(R u42 Z2154 42),(R Z6552 u108 108),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3101,Z7114,Z3101,Z3101⟩⟩,⟨⟨Z589,Z4910,Z589,Z589⟩,⟨(R u26 Z1501 26),Z6008,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2394 102),Z6695,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),(R Z7348 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5127,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1845 100),Z6143,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2636 113),Z6826,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R (R Z7507 u88 88) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3578,(R Z7530 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z763 15),Z5183,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z6256,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6864 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3793,Z7709,Z247⟩,⟨Z1129,Z5460,Z1129,Z1129⟩,⟨(R u100 Z2061 100),Z6428,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2955 113),Z7036,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4773 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1396 26),Z5831,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u42 Z2246 42),Z6599,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3162 127),(R Z7140 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4965,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1549 u90 90),Z6060,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2503 u108 108),(R Z6734 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3295 127),(R Z7388 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7563 u88 88),(R u65 Z70 65)⟩,⟨Z810,(R Z5220 u84 84),Z810,Z810⟩,⟨(R u102 Z1958 102),Z6310,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6894,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3861,(R Z7743 u108 108),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1204 u22 22) u56 56),Z5596,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2102,Z6488,Z2102,Z2102⟩,⟨(R (R Z3015 u90 90) u106 106),Z7080,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z507 u106 106),Z4838,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1413,(R Z5867 u56 56),Z1413,Z1413⟩,⟨Z2329,Z6632,Z2329,Z2329⟩,⟨Z3213,Z7169,Z3213,Z3213⟩⟩,⟨⟨Z692,Z5034,Z692,Z692⟩,⟨(R Z1653 u88 88),Z6091,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6777,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3327,(R Z7429 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3691,Z7629,Z146⟩,⟨(R Z969 u81 81),(R Z5264 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1974 102),(R Z6356 u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6948 u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4245 u84 84),Z7766,(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),Z5662,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u42 Z2142 42),Z6532,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3063 127),Z7097,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4891 u56 56),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5987,Z1478,Z1478⟩,⟨Z2364,Z6668,Z2364,Z2364⟩,⟨(R u63 Z3237 63),Z7322,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,(R (R Z5070 u56 56) u84 84),Z720,Z720⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6124,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2594,Z6806,Z2594,Z2594⟩,⟨Z3432,(R Z7482 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z7670,Z194⟩,⟨(R u86 Z1051 86),(R (R Z5307 u56 56) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,(R Z6390 u88 88),Z2022,Z2022⟩,⟨Z2906,Z6985,Z2906,Z2906⟩⟩,⟨⟨Z392,Z4747,Z7852,Z392⟩,⟨Z1350,(R Z5740 u56 56),Z1350,Z1350⟩,⟨(R u42 Z2162 42),Z6559,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3112,Z7118,Z3112,Z3112⟩⟩,⟨⟨Z594,Z4919,Z594,Z594⟩,⟨(R u26 Z1507 26),Z6016,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6700,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7354,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5136,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1851 100),(R Z6151 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6830,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3510,(R Z7511 u88 88),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31518 ok31518)
