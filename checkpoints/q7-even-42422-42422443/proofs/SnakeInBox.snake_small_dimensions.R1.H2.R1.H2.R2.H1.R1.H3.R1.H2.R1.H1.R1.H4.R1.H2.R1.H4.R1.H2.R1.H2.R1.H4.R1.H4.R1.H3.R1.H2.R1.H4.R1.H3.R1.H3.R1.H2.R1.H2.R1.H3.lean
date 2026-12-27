import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s22730 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981891933230809140) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 9297996782744185028662) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 1004411581708681284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17181942004) (lf 1044926380263669798) (lf 17181942004) (lf 17181942004))) (node (node (lf 5033385995) (lf 8855220860888101011472) (lf 5033385995) (lf 5033385995)) (node (lf 101717107957911) (lf 131949449314390) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 74769609359368) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 8560172056890246201400) (lf 3473693) (lf 3473693))) (node (node (lf 29139004497941) (lf 864791188308672536) (lf 29139004497941) (lf 29139004497941)) (node (lf 516155) (lf 122609640030220) (lf 516155) (lf 516155)) (node (lf 68727060930661) (lf 81367887151116) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539279) (lf 134154378182748) (lf 3539279) (lf 3539279))) (node (node (lf 87971467575444) (lf 8855355975473992138780) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291179273090748661770) (lf 107758515421226) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724918087124272316468) (lf 7231925398996240449556) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3506559))) (node (node (node (lf 1597579) (lf 112163273048140) (lf 1597579) (lf 1597579)) (node (lf 1974417) (lf 1080966172667281466) (lf 1974417) (lf 1974417)) (node (lf 12618104422856248573974) (lf 1099000917779185732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056383) (lf 107758314094634) (lf 2056383) (lf 2056383))) (node (node (lf 1140973579) (lf 864770299735310352) (lf 1140973579) (lf 1140973579)) (node (lf 4362543159) (lf 122609103093823) (lf 4362543159) (lf 4362543159)) (node (lf 7852597349) (lf 747672308961034248) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 909834881834975292) (lf 3326251) (lf 3326251))) (node (node (lf 5838659591) (lf 1080969471201902616) (lf 5838659591) (lf 5838659591)) (node (lf 17248559289) (lf 860288693830090772) (lf 17248559289) (lf 17248559289)) (node (lf 7449731119) (lf 97862709297164) (lf 7449731119) (lf 7449731119)) (lf 3318163)) (node (node (lf 1269911) (lf 9298239962830412316700) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 1004410480989077554) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986667575) (lf 114359141892116) (lf 7986667575) (lf 7986667575)) (lf 1080943082922598416))) (node (node (node (lf 1543577607) (lf 131954482544752) (lf 1543577607) (lf 1543577607)) (node (lf 102816619585683) (lf 1135012667535835200) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 122609103241290) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050817) (lf 891810587452342322) (lf 17249050817) (lf 17249050817))) (node (node (lf 18143082815497) (lf 1080943082923098128) (lf 18143082815497) (lf 18143082815497)) (node (lf 106115288719541) (lf 882780300131205128) (lf 106115288719541) (lf 106115288719541)) (node (lf 6912794663) (lf 828737102253850632) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 127550328897596) (lf 3506491) (lf 3506491))) (node (node (lf 3959660571) (lf 131948912312344) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 81371108990996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200723052) (lf 909834881834975244) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309933)) (node (node (lf 6509830161) (lf 95663954772014) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 1004410481391730744) (lf 1695823) (lf 1695823)) (node (lf 8255135803) (lf 114359142154260) (lf 8255135803) (lf 8255135803)) (lf 119859854393368))) (node (node (node (lf 13745036271623) (lf 6420169578360718196752) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325255864341) (lf 981896877006602316) (lf 64325255864341) (lf 64325255864341)) (node (lf 778327) (lf 1099000918718709842) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 945853784457363506) (lf 3326221) (lf 3326221))) (node (node (lf 3422773267) (lf 819750793317302296) (lf 3422773267) (lf 3422773267)) (node (lf 137451705688218) (lf 122606686879756) (lf 137451705688218) (lf 137451705688218)) (node (lf 16175145191) (lf 882780301003620360) (lf 16175145191) (lf 16175145191)) (node (lf 3227973) (lf 1044942872669552708) (lf 3227973) (lf 3227973))) (node (node (lf 33537051025429) (lf 819740900531290140) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638077639) (lf 122609506500646) (lf 15638077639) (lf 15638077639)) (node (lf 16577896691) (lf 7248510988) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 127005875298439) (lf 864790092555223092) (lf 127005875298439) (lf 127005875298439)) (node (lf 16174948559) (lf 122608834625596) (lf 16174948559) (lf 16174948559)) (node (lf 70926889558109) (lf 7231952430489609371686) (lf 70926889558109) (lf 70926889558109)) (lf 107212853674012)))) (node (node (node (node (lf 155659) (lf 107214598307894) (lf 155659) (lf 155659)) (node (lf 11142112669538808283150) (lf 918834387595395126) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443400389) (lf 122609506746436) (lf 16443400389) (lf 16443400389)) (node (lf 1007727) (lf 1098976173398310954) (lf 1007727) (lf 1007727))) (node (node (lf 111061010333835) (lf 810727104206766096) (lf 111061010333835) (lf 111061010333835)) (node (lf 100617327796375) (lf 1135026961187078234) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 909801896485683208) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 909828287046959160) (lf 3408159) (lf 3408159))) (node (node (lf 10182836929063844724740) (lf 1080963973643681816) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564859) (lf 127556167467020) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 1098959680723648524) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359063) (lf 1044950569250947154) (lf 3359063) (lf 3359063))) (node (node (lf 270363) (lf 927827291588378652) (lf 270363) (lf 270363)) (node (lf 129207314784459) (lf 122609640030250) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662517) (lf 8560090972305744085012) (lf 16443662517) (lf 16443662517)) (lf 107214463729699))) (node (node (node (lf 872488965) (lf 119859854393430) (lf 872488965) (lf 872488965)) (node (lf 63225878454323) (lf 7600977398250670227520) (lf 63225878454323) (lf 63225878454323)) (node (lf 67626206978123) (lf 108858027245638) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445859000902036996286) (lf 111057922768938) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3154239499) (lf 918813494592765968) (lf 3154239499) (lf 3154239499)) (node (lf 8120639543) (lf 860268901815189512) (lf 8120639543) (lf 8120639543)) (node (lf 7852564549) (lf 828737101985300488) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 107759387836476) (lf 3522863) (lf 3522863))) (node (node (lf 13745439023113) (lf 981896874993221656) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 122605479100436) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 882806686598234124) (lf 16175194319) (lf 16175194319)) (lf 3473761)) (node (node (lf 1237135) (lf 6863008546213539004462) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 122609506598962) (lf 51132458688525) (lf 51132458688525)) (node (lf 70926621122665) (lf 81371108704276) (lf 70926621122665) (lf 70926621122665)) (lf 107212852920344))) (node (node (node (lf 4764852231) (lf 783705503086870544) (lf 4764852231) (lf 4764852231)) (node (lf 1089971177462849682) (lf 105561170116672) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 68725718605853) (lf 122609641062482) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195139) (lf 97863783120946) (lf 3195139) (lf 3195139))) (node (node (lf 1224996691971768328) (lf 1134986279257047056) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416630964) (lf 945860934235734024) (lf 12416630964) (lf 12416630964)) (node (lf 16040911015) (lf 828737105475076104) (lf 16040911015) (lf 16040911015)) (node (lf 3277117) (lf 1099005860212703292) (lf 3277117) (lf 3277117))) (node (node (lf 10537361555) (lf 1135039055815114776) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 105014500868134) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194321) (lf 107759387836428) (lf 16175194321) (lf 16175194321)) (lf 3375473)) (node (node (lf 12953329809) (lf 95665565466670) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339913230) (lf 114362028589112) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980598971) (lf 945837291782946836) (lf 16980598971) (lf 16980598971)) (lf 131954482479128))) (node (node (node (lf 1677795333) (lf 7526974222785304559632) (lf 1677795333) (lf 1677795333)) (node (lf 12148170901) (lf 1135019264605683788) (lf 12148170901) (lf 12148170901)) (node (lf 70925010313249) (lf 7248535644) (lf 70925010313249) (lf 70925010313249)) (node (lf 3490065) (lf 1044932977333436466) (lf 3490065) (lf 3490065))) (node (node (lf 10403094675) (lf 95663283355672) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504349) (lf 122607492284428) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 114358336978952) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 9003056050843736145988) (lf 3162439) (lf 3162439))) (node (node (lf 51129505521685) (lf 837755299040804892) (lf 51129505521685) (lf 51129505521685)) (node (lf 1712325) (lf 1044957720237375526) (lf 1712325) (lf 1712325)) (node (lf 16577880243) (lf 6567788569145960087572) (lf 16577880243) (lf 16577880243)) (lf 3539321)) (node (node (lf 126456052375686) (lf 918833288083767348) (lf 126456052375686) (lf 126456052375686)) (node (lf 16174948497) (lf 122609640030268) (lf 16174948497) (lf 16174948497)) (node (lf 68727329366077) (lf 91265639612454) (lf 68727329366077) (lf 68727329366077)) (lf 107214061355054)))) (node (node (node (node (lf 1106053) (lf 107214866939962) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 7527136375461634375738) (lf 16040452263) (lf 16040452263)) (node (lf 2007189) (lf 1044942878508122180) (lf 2007189) (lf 2007189)) (node (lf 2105595) (lf 1098979471933243434) (lf 2105595) (lf 2105595))) (node (node (lf 42332338626565) (lf 7084387473004291375120) (lf 42332338626565) (lf 42332338626565)) (node (lf 9076653869361651925142) (lf 1135039055815114848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 74774038544392) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 114361558204472) (lf 3522847) (lf 3522847))) (node (node (lf 12147990677) (lf 927843783054671896) (lf 12147990677) (lf 12147990677)) (node (lf 35738222010401) (lf 14966161420) (lf 35738222010401) (lf 35738222010401)) (node (lf 13429788193594314358860) (lf 114360349671436) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359067) (lf 134148204101724) (lf 3359067) (lf 3359067))) (node (node (lf 221199) (lf 981870487116922908) (lf 221199) (lf 221199)) (node (lf 129206509461643) (lf 14966161450) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443547829) (lf 7231952420594004721684) (lf 16443547829) (lf 16443547829)) (lf 878287698908119056))) (node (node (node (lf 4630618117) (lf 138551552344150) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319406406334308386) (lf 8855355995265201438784) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 120410684874907) (lf 1044957722384859206) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067521) (lf 134154378182698) (lf 8658067521) (lf 8658067521))) (node (node (lf 9731956875) (lf 918813496874467344) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 860285394489851912) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876165) (lf 74774038790152) (lf 1876165) (lf 1876165)) (node (lf 3309875) (lf 111057922768956) (lf 3309875) (lf 3309875))) (node (node (lf 31337759285257) (lf 1135019264605519896) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1004413777510744084) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 1044936275599491084) (lf 16040911023) (lf 16040911023)) (lf 3162467)) (node (node (lf 2214830105) (lf 7600923345159537033262) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 1044940128856637490) (lf 59928551661581) (lf 59928551661581)) (node (lf 13872496543863466164280) (lf 882786896999645204) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107214463729688))) (node (node (node (lf 10134560903) (lf 864770297587499024) (lf 10134560903) (lf 10134560903)) (node (lf 33538930286643) (lf 1135012667536113728) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718491165) (lf 13959528543) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293443) (lf 8560172053591711318066) (lf 3293443) (lf 3293443))) (node (node (lf 936836693155233928) (lf 918820090991050776) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33539064487979) (lf 105012488142856) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 945830694041911304) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 909834883042984004) (lf 3408193) (lf 3408193))) (node (node (lf 12550627475) (lf 783712105122873372) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 860288695038050342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153054011731804368) (lf 111057922768908) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3506545)) (node (node (lf 417827) (lf 7084369478396991160372) (lf 417827) (lf 417827)) (node (lf 8781650092566125297862) (lf 122607895281720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250171) (lf 1098959680724369428) (lf 16846250171) (lf 16846250171)) (lf 810733699330375708))) (node (node (node (lf 9731907717) (lf 702640714760290320) (lf 9731907717) (lf 9731907717)) (node (lf 16443187381) (lf 1135020364117229646) (lf 16443187381) (lf 16443187381)) (node (lf 1585337444088922144) (lf 127550597431391) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293461) (lf 114361557811256) (lf 3293461) (lf 3293461))) (node (node (lf 12013756563) (lf 95665565057048) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 14965768204) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449960523) (lf 1098953083654471688) (lf 7449960523) (lf 7449960523)) (node (lf 3162443) (lf 1044949476316086346) (lf 3162443) (lf 3162443))) (node (node (lf 51129237020685) (lf 864776896805077020) (lf 51129237020685) (lf 51129237020685)) (node (lf 1908945) (lf 1099000915765919782) (lf 1908945) (lf 1908945)) (node (lf 2007157) (lf 81367887331348) (lf 2007157) (lf 2007157)) (lf 3391869)) (node (node (lf 7046750217) (lf 981883681256456244) (lf 7046750217) (lf 7046750217)) (node (lf 50033618214931) (lf 7248273468) (lf 50033618214931) (lf 50033618214931)) (node (lf 114852675792889672658288700) (lf 936856485773213734) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 95665565057059)))) (node (node (node (node (lf 1138823) (lf 107215269396544) (lf 1138823) (lf 1138823)) (node (lf 1974447) (lf 918836585008037946) (lf 1974447) (lf 1974447)) (node (lf 47834326425623) (lf 107759388057668) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105535) (lf 127550328635434) (lf 2105535) (lf 2105535))) (node (node (lf 9887797112474236461066) (lf 9297996761853464100880) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35737953558581) (lf 122606687084582) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 936830095480487944) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 1044936275868319800) (lf 3162411) (lf 3162411))) (node (node (lf 1677910023) (lf 918839882200645656) (lf 1677910023) (lf 1677910023)) (node (lf 96718788228421268288241696) (lf 860278798225293332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 6174359564) (lf 7584210991) (lf 7584210991)) (lf 3539291)) (node (node (lf 1319063) (lf 1080949679992864796) (lf 1319063) (lf 1319063)) (node (lf 8634004080183119200394) (lf 1004403883919212594) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 9002839851673342902292) (lf 8121147495) (lf 8121147495)) (lf 927848735286345744))) (node (node (node (lf 1220741) (lf 131948912312355) (lf 1220741) (lf 1220741)) (node (lf 100617462112403) (lf 8855365002464456196160) (lf 100617462112403) (lf 100617462112403)) (node (lf 1126021967331868826) (lf 1098987168514957382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8657969249) (lf 828760191998033970) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892968591) (lf 1134986279256768528) (lf 13892968591) (lf 13892968591)) (node (lf 4362543129) (lf 74771019038728) (lf 4362543129) (lf 4362543129)) (node (lf 7047274567) (lf 936846588155150344) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 13959528508) (lf 3522871) (lf 3522871))) (node (node (lf 10330428896601853558792) (lf 8053768216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613893) (lf 81370034987028) (lf 1613893) (lf 1613893)) (node (lf 62129856946281) (lf 6174507020) (lf 62129856946281) (lf 62129856946281)) (lf 3211625)) (node (node (lf 2214797329) (lf 918829987938271278) (lf 2214797329) (lf 2214797329)) (node (lf 114362968260804) (lf 105015708975160) (lf 114362968260804) (lf 114362968260804)) (node (lf 8389615731) (lf 891794096254402580) (lf 8389615731) (lf 8389615731)) (lf 107215269134360))) (node (node (node (lf 11208417415) (lf 79171279847440) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299827) (lf 112156629188684) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441746460) (lf 122609640112210) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3178765) (lf 114361155420210) (lf 3178765) (lf 3178765))) (node (node (lf 3422724115) (lf 1080949679992307736) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 105013292728332) (lf 138001260109979) (lf 138001260109979)) (node (lf 7584161893) (lf 1098953083654209544) (lf 7584161893) (lf 7584161893)) (node (lf 3522881) (lf 114362363379780) (lf 3522881) (lf 3522881))) (node (node (lf 14698373275) (lf 810733702887145500) (lf 14698373275) (lf 14698373275)) (node (lf 1035941177349128326) (lf 882810541465698342) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986896947) (lf 13959528460) (lf 7986896947) (lf 7986896947)) (lf 3277173)) (node (node (lf 1368103) (lf 837768494790950964) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1099000916973879352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727732084845) (lf 6789203551122010554406) (lf 68727732084845) (lf 68727732084845)) (lf 927848736091652124))) (node (node (node (lf 1812045835) (lf 7600842263873569800208) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 1135020364117508174) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 134148204101727) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 1098979471933276216) (lf 3473689) (lf 3473689))) (node (node (lf 1220629) (lf 918833285130780696) (lf 1220629) (lf 1220629)) (node (lf 11658900734477227950108) (lf 13959421964) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040943819) (lf 747678904554258444) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 1044946171472969802) (lf 3359055) (lf 3359055))) (node (node (lf 85837127663781805736280084) (lf 7600977378459460927516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 122607894986794) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 81371108556820) (lf 68727597867061) (lf 68727597867061)) (lf 3359103)) (node (node (lf 32438747488267) (lf 1080962874669400116) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512451469747699730) (lf 134153237332028) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754468946164) (lf 891803992932794406) (lf 140754468946164) (lf 140754468946164)) (lf 878304193998700596))))) (node (node (node (node (node (lf 155653) (lf 107214464090164) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 864791192066850870) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728709) (lf 909834889686761540) (lf 1728709) (lf 1728709)) (node (lf 1056887) (lf 9003056034351061729318) (lf 1056887) (lf 1056887))) (node (node (lf 5033517067) (lf 783705508053106704) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669491) (lf 1135039055815114838) (lf 135802102669491) (lf 135802102669491)) (node (lf 876579) (lf 828737101985054728) (lf 876579) (lf 876579)) (node (lf 3490077) (lf 882806689282687032) (lf 3490077) (lf 3490077))) (node (node (lf 83417800140907063963435012) (lf 918834384642424856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516151) (lf 12818546700) (lf 516151) (lf 516151)) (node (lf 62129722662989) (lf 882786895388639244) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162451) (lf 127557308350568) (lf 3162451) (lf 3162451))) (node (node (lf 10738704538) (lf 918820093944234012) (lf 10738704538) (lf 10738704538)) (node (lf 99740291233316286277107722) (lf 122608700391466) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13724936101522781798452) (lf 936846588960456724) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539327))) (node (node (node (lf 1597587) (lf 112163273244748) (lf 1597587) (lf 1597587)) (node (lf 131954281660560) (lf 1135009369001033786) (lf 131954281660560) (lf 131954281660560)) (node (lf 1794139) (lf 1004413780866187334) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 1044942872669356074) (lf 2023663) (lf 2023663))) (node (node (lf 1140973575) (lf 8855301925681393827856) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558553) (lf 127558314950719) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258181) (lf 747672311108517896) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 114362363183164) (lf 3359023) (lf 3359023))) (node (node (lf 5838921751) (lf 105561169854488) (lf 5838921751) (lf 5838921751)) (node (lf 17248559265) (lf 1004403881905946644) (lf 17248559265) (lf 17248559265)) (node (lf 110620845065368920025317422) (lf 97863783038988) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375457)) (node (node (lf 1269903) (lf 1134992876326813724) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 891817741525762098) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880247) (lf 945837291111677972) (lf 16577880247) (lf 16577880247)) (lf 1080943082922860560))) (node (node (node (lf 2617319431) (lf 1135039060579942512) (lf 2617319431) (lf 2617319431)) (node (lf 133603213631667) (lf 981890278326222912) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 1044946177043005514) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952513) (lf 114361155158066) (lf 17248952513) (lf 17248952513))) (node (node (lf 10035172900632860393480) (lf 79172891050000) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 105565532897460) (lf 1004410478170505224) (lf 105565532897460) (lf 105565532897460)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 7248511036) (lf 3522875) (lf 3522875))) (node (node (lf 6107144219) (lf 8053850136) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512599404548) (lf 122605479493652) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657395039200723048) (lf 114362363183116) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342701)) (node (node (lf 6510092321) (lf 95665565384750) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 891817741928415288) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980599027) (lf 1044949472692207636) (lf 16980599027) (lf 16980599027)) (lf 13087014936))) (node (node (node (lf 1140924423) (lf 6641530507245635469328) (lf 1140924423) (lf 1140924423)) (node (lf 64325524299797) (lf 9298140910026889052236) (lf 64325524299797) (lf 64325524299797)) (node (lf 778319) (lf 127556167467100) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 945853785531105330) (lf 3375377) (lf 3375377))) (node (node (lf 5570256915) (lf 864786790262095896) (lf 5570256915) (lf 5570256915)) (node (lf 35738222026805) (lf 12818137100) (lf 35738222026805) (lf 35738222026805)) (node (lf 16175145189) (lf 909801898767892488) (lf 16175145189) (lf 16175145189)) (node (lf 3260741) (lf 107759388033092) (lf 3260741) (lf 3260741))) (node (node (lf 51129237069845) (lf 9297978754052024352796) (lf 51129237069845) (lf 51129237069845)) (node (lf 14027382921) (lf 1004418176765280294) (lf 14027382921) (lf 14027382921)) (node (lf 16846332147) (lf 134148203970572) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 100067236438150) (lf 9298023803242437673012) (lf 100067236438150) (lf 100067236438150)) (node (lf 14027448465) (lf 13959159868) (lf 14027448465) (lf 14027448465)) (node (lf 70926889558077) (lf 828753598149492774) (lf 70926889558077) (lf 70926889558077)) (lf 1135014318951071772)))) (node (node (node (node (lf 548875) (lf 107214866661434) (lf 548875) (lf 548875)) (node (lf 11142328850567594852390) (lf 100063611977782) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14161584277) (lf 945863686705791044) (lf 14161584277) (lf 14161584277)) (node (lf 974959) (lf 101159096746026) (lf 974959) (lf 974959))) (node (node (lf 15944059559947) (lf 8855247882485865283600) (lf 15944059559947) (lf 15944059559947)) (node (lf 135801968418983) (lf 9298239996915272777818) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 114358336192520) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 945870283305795640) (lf 3440927) (lf 3440927))) (node (node (lf 10182836931262867980292) (lf 100063611633688) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564855) (lf 127558314950668) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144652) (lf 828753594659684364) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424599) (lf 1044950569519480914) (lf 3424599) (lf 3424599))) (node (node (lf 270359) (lf 927827293198991388) (lf 270359) (lf 270359)) (node (lf 120410282221707) (lf 14966030378) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980549861) (lf 801722104780570644) (lf 16980549861) (lf 16980549861)) (lf 119859854393379))) (node (node (node (lf 1409359877) (lf 13087014998) (lf 1409359877) (lf 1409359877)) (node (lf 63225610002451) (lf 918839882871832640) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825608357357961242) (lf 122608834805830) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 13959397418) (lf 8658067577) (lf 8658067577))) (node (node (lf 5301723147) (lf 8043699229632225706000) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136281) (lf 1004384089891045384) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443580645) (lf 74770817564680) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 1098986069003108412) (lf 3162419) (lf 3162419))) (node (node (lf 31337759301653) (lf 112156629106712) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 882810540257738772) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 909828284765110284) (lf 16040943823) (lf 16040943823)) (lf 3490145)) (node (node (lf 1826967) (lf 7084387489496965791790) (lf 1826967) (lf 1826967)) (node (lf 59928551710733) (lf 945860937054306354) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528306077753) (lf 1098959680723976212) (lf 66528306077753) (lf 66528306077753)) (lf 95660598911000))) (node (node (node (lf 4764917767) (lf 810727101253746704) (lf 4764917767) (lf 4764917767)) (node (lf 1089973376486105234) (lf 1135012667535917120) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 68725987057741) (lf 13959422044) (lf 68725987057741) (lf 68725987057741)) (node (lf 3219847) (lf 1098976173398392882) (lf 3219847) (lf 3219847))) (node (node (lf 9731956873) (lf 783712100156669976) (lf 9731956873) (lf 9731956873)) (node (lf 12886417590) (lf 1004418174752014344) (lf 12886417590) (lf 12886417590)) (node (lf 16577781927) (lf 882780298319200264) (lf 16577781927) (lf 16577781927)) (node (lf 3326269) (lf 134148204101692) (lf 3326269) (lf 3326269))) (node (node (lf 10537361547) (lf 138546787581976) (lf 10537361547) (lf 10537361547)) (node (lf 56630687883271) (lf 122606686912550) (lf 56630687883271) (lf 56630687883271)) (node (lf 17248952553) (lf 1098986069003108364) (lf 17248952553) (lf 17248952553)) (lf 3408241)) (node (node (lf 105563922071696) (lf 1080959576134516782) (lf 105563922071696) (lf 105563922071696)) (node (lf 131405666967755) (lf 122609506648120) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315739) (lf 81371108966420) (lf 16846315739) (lf 16846315739)) (lf 13087211544))) (node (node (node (lf 1677860873) (lf 7600761199080276983824) (lf 1677860873) (lf 1677860873)) (node (lf 16443154611) (lf 9298239989218691383372) (lf 16443154611) (lf 16443154611)) (node (lf 1585337444088922204) (lf 14966161500) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3522833) (lf 9003056040948131495986) (lf 3522833) (lf 3522833))) (node (node (lf 12013707411) (lf 981880382318559256) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 105015708942348) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255283307) (lf 1098992667415445512) (lf 8255283307) (lf 8255283307)) (node (lf 3211591) (lf 1098986069003436100) (lf 3211591) (lf 3211591))) (node (node (lf 33537319477261) (lf 837755300651417628) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638077637) (lf 105014501408806) (lf 15638077637) (lf 15638077637)) (node (lf 16846315731) (lf 747678906030800916) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 1035927981531652230) (lf 9298077846437966217268) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1080978823360118928) (lf 6376095804) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 68727329235005) (lf 1044926379994873894) (lf 68727329235005) (lf 68727329235005)) (lf 981891932828155950)))) (node (node (node (node (lf 1138821) (lf 1135014320964337722) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 864793389479493690) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443285653) (lf 1044942872669577284) (lf 16443285653) (lf 16443285653)) (node (lf 2105591) (lf 107756703416362) (lf 2105591) (lf 2105591))) (node (node (lf 42333143965709) (lf 7527109330774125920272) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 138546787582048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892547) (lf 1098953083653816328) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 1098992670636671032) (lf 3162407) (lf 3162407))) (node (node (lf 810733704834072708) (lf 102261024309272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 70922862567481) (lf 134153237331980) (lf 70922862567481) (lf 70922862567481)) (node (lf 7584211051) (lf 1044926379994693644) (lf 7584211051) (lf 7584211051)) (node (lf 3391835) (lf 1099005860212736104) (lf 3391835) (lf 3391835))) (node (node (lf 188431) (lf 8855419025868775440412) (lf 188431) (lf 188431)) (node (lf 129207314768011) (lf 134153237332010) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135041812513980596) (lf 936849887495389204) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 878297594512916496))) (node (node (node (lf 4630683653) (lf 119859854442586) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 918839885153534016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855771) (lf 108858899685446) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034801) (lf 7248511018) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892722831) (lf 9298077826646756917264) (lf 13892722831) (lf 13892722831)) (node (lf 3825639449) (lf 1004400582565707784) (lf 3825639449) (lf 3825639449)) (node (lf 1892455) (lf 1098953083654062088) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 115462680231996) (lf 3326259) (lf 3326259))) (node (node (lf 84626873552489231146975240) (lf 113257751363608) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630403) (lf 114359142178836) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 101162317971468) (lf 16040714415) (lf 16040714415)) (lf 3260771)) (node (node (lf 2214830097) (lf 8855301942174068244526) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 1044957721042681906) (lf 59929625468941) (lf 59929625468941)) (node (lf 13872528070710259417144) (lf 8560172037099036901396) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107214866432024))) (node (node (node (lf 11208302727) (lf 918813493921251344) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 8043708269816829296716) (lf 31339638579221) (lf 31339638579221)) (node (lf 12839492374438441861196) (lf 14966980716) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3318163) (lf 882803390747803698) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 927827290380009496) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 1098983321566609416) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642343) (lf 74772965195784) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 8560199085085080240196) (lf 3440961) (lf 3440961))) (node (node (lf 14698111123) (lf 6862999529118679597084) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 1004403883113906214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 115462680231948) (lf 1990771) (lf 1990771)) (lf 3539313)) (node (node (lf 1482885) (lf 819754096281436212) (lf 1482885) (lf 1482885)) (node (lf 8191291231262545068174) (lf 105015709368376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846119099) (lf 828753594659717158) (lf 16846119099) (lf 16846119099)) (lf 878300893853155356))) (node (node (node (lf 79174032212100) (lf 9297861653864642740240) (lf 79174032212100) (lf 79174032212100)) (node (lf 16443154581) (lf 981897974907617358) (lf 16443154581) (lf 16443154581)) (node (lf 843877) (lf 127558314983528) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 101161244262456) (lf 3326229) (lf 3326229))) (node (node (lf 14161240211) (lf 1135002771930857496) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 107764957872140) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449960491) (lf 1044909887589253128) (lf 7449960491) (lf 7449960491)) (node (lf 3244363) (lf 114362766164042) (lf 3244363) (lf 3244363))) (node (node (lf 51131384569877) (lf 8855301932278463594524) (lf 51131384569877) (lf 51131384569877)) (node (lf 1712265) (lf 105015306240042) (lf 1712265) (lf 1712265)) (node (lf 68727597867123) (lf 882786895388819476) (lf 68727597867123) (lf 68727597867123)) (lf 3416479)) (node (node (lf 7046897673) (lf 981883682867068980) (lf 7046897673) (lf 7046897673)) (node (lf 63227757748243) (lf 12818677820) (lf 63227757748243) (lf 63227757748243)) (node (lf 114852675792889672121417788) (lf 882796792604295206) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 95665565229102)))) (node (node (node (node (lf 1204359) (lf 1080971125838446656) (lf 1204359) (lf 1204359)) (node (lf 16174669969) (lf 918836586618650682) (lf 16174669969) (lf 16174669969)) (node (lf 65426781003799) (lf 122608700719172) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056439) (lf 7248248874) (lf 2056439) (lf 2056439))) (node (node (lf 9887797112474035109892) (lf 7527136352371890192400) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3825655861) (lf 122607895044152) (lf 3825655861) (lf 3825655861)) (node (lf 1089999768121016514) (lf 666607517815701512) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244331) (lf 9003056044246666379320) (lf 3244331) (lf 3244331))) (node (node (lf 3691192343) (lf 927847081589604376) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601568) (lf 1004393986301149204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960527) (lf 97860561813516) (lf 7449960527) (lf 7449960527)) (lf 3244381)) (node (node (lf 1319055) (lf 85769960816668) (lf 1319055) (lf 1319055)) (node (lf 8634058123378647646346) (lf 122607492366386) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147479) (lf 882786895388966932) (lf 8121147479) (lf 8121147479)) (lf 107212048089104))) (node (node (node (lf 1613957) (lf 131954482479200) (lf 1613957) (lf 1613957)) (node (lf 133602945179827) (lf 927847084408291392) (lf 133602945179827) (lf 133602945179827)) (node (lf 1126021967331803290) (lf 1099000917913403462) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8657969217) (lf 8560118010396182773810) (lf 8657969217) (lf 8657969217))) (node (node (lf 7600842263877932630150) (lf 981863890047156240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120705081) (lf 105012487749640) (lf 8120705081) (lf 8120705081)) (node (lf 7047274535) (lf 801715506637062152) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 134154378182716) (lf 3359035) (lf 3359035))) (node (node (lf 10330428900450345598984) (lf 119853210615832) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1459221259950268482) (lf 122605479362580) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 70926084186217) (lf 127550328635404) (lf 70926084186217) (lf 70926084186217)) (lf 3178861)) (node (node (lf 4362346521) (lf 918829989548884014) (lf 4362346521) (lf 4362346521)) (node (lf 13960323274) (lf 122607895019576) (lf 13960323274) (lf 13960323274)) (node (lf 8389615707) (lf 9002902902068126203924) (lf 8389615707) (lf 8389615707)) (lf 112163272884248))) (node (node (node (lf 13356032135) (lf 1080943082922508304) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 1135019264605601868) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 1044957723190165586) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1044949474705473586) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 85769960259608) (lf 5570207763) (lf 5570207763)) (node (lf 104466155454618) (lf 81370235961356) (lf 104466155454618) (lf 104466155454618)) (node (lf 8121032805) (lf 7453367386077380771848) (lf 8121032805) (lf 8121032805)) (node (lf 3547567) (lf 1044949475913433156) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 9297969746852769595420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14027382981) (lf 1004410480183771174) (lf 14027382981) (lf 14027382981)) (node (lf 8255332435) (lf 134154378182668) (lf 8255332435) (lf 8255332435)) (lf 3309941)) (node (node (lf 3691372583) (lf 9297996781644673400884) (lf 3691372583) (lf 3691372583)) (node (lf 14027448525) (lf 107764957872188) (lf 14027448525) (lf 14027448525)) (node (lf 68727732019293) (lf 801731997163995174) (lf 68727732019293) (lf 68727732019293)) (lf 107212853395484))) (node (node (node (lf 2885787659) (lf 783705505771405328) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 119853210615894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 134155384815724) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 7453367412465659838520) (lf 3490073) (lf 3490073))) (node (node (lf 15944596496403) (lf 98962489376792) (lf 15944596496403) (lf 15944596496403)) (node (lf 11658900736126696718364) (lf 14966980620) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16846250187) (lf 81366679191564) (lf 16846250187) (lf 16846250187)) (node (lf 3440975) (lf 115462680313938) (lf 3440975) (lf 3440975))) (node (node (lf 85837127663781805736280076) (lf 918820091662532636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081294923) (lf 12818284586) (lf 50033081294923) (lf 50033081294923)) (node (lf 13724936103172250681444) (lf 1098959680723828756) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3383707)) (node (node (lf 10994736874783047434250) (lf 1135006070466347060) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512453668770955282) (lf 134155384815676) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754468946164) (lf 945870282097836070) (lf 140754468946164) (lf 140754468946164)) (lf 878307492533633076))))) (node (node (node (node (node (lf 90119) (lf 1135014320561684532) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 9298023804341949300790) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007251) (lf 1004413780731969604) (lf 2007251) (lf 2007251)) (node (lf 1056879) (lf 97860561813546) (lf 1056879) (lf 1056879))) (node (node (lf 13624270987) (lf 9297942718657935556624) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 1080983764853325914) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 74770817318920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 936857586492817464) (lf 3522845) (lf 3522845))) (node (node (lf 10182728842672787832836) (lf 100061329932312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516143) (lf 6376095756) (lf 516143) (lf 516143)) (node (lf 68727060930637) (lf 114359141564428) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227987) (lf 1099005866386817128) (lf 3227987) (lf 3227987))) (node (node (lf 10537353364) (lf 9298077833243826683932) (lf 10537353364) (lf 10537353364)) (node (lf 120410416455883) (lf 122608834625578) (lf 120410416455883) (lf 120410416455883)) (node (lf 13724936103172250566708) (lf 7748434233061047418900) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 13086515224))) (node (node (node (lf 873778601320824964) (lf 113262784675918) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1466419) (lf 1080966173204283450) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 122609506762822) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 107759387836458) (lf 2023647) (lf 2023647))) (node (node (lf 3154255887) (lf 864770301345923088) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 105012487356424) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 747672312182259720) (lf 7852630117) (lf 7852630117)) (node (lf 3408175) (lf 107758314094652) (lf 3408175) (lf 3408175))) (node (node (lf 12282159251) (lf 1135012667535654936) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 81368088805396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194347) (lf 1098976173398310924) (lf 16175194347) (lf 16175194347)) (lf 3408225)) (node (node (lf 1564827) (lf 810743596881182766) (lf 1564827) (lf 1564827)) (node (lf 42336231399437) (lf 1004411580500721714) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 81370034962452) (lf 16577781943) (lf 16577781943)) (lf 1080971122617221136))) (node (node (node (lf 4764803079) (lf 138551552344184) (lf 4764803079) (lf 4764803079)) (node (lf 837769598330101906) (lf 981890279936835648) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 68725718605901) (lf 1099000918181838922) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 97862709379122) (lf 3162371) (lf 3162371))) (node (node (lf 1224996691971784716) (lf 1134986279256850448) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 105565532897460) (lf 1004411577682149384) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577798375) (lf 936849886690082824) (lf 16577798375) (lf 16577798375)) (node (lf 3178813) (lf 134148203970620) (lf 3178813) (lf 3178813))) (node (node (lf 6107127819) (lf 138546787385368) (lf 6107127819) (lf 6107127819)) (node (lf 1679557) (lf 1098983322371915796) (lf 1679557) (lf 1679557)) (node (lf 1657395039200706664) (lf 107758314094604) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3211631)) (node (node (lf 10805813393) (lf 981880384332185646) (lf 10805813393) (lf 10805813393)) (node (lf 43435743043599) (lf 1004411580903374904) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980599019) (lf 114359142285332) (lf 16980599019) (lf 16980599019)) (lf 131948911812632))) (node (node (node (lf 1677795335) (lf 6862891436130552741904) (lf 1677795335) (lf 1677795335)) (node (lf 12416622771) (lf 1080976068271931468) (lf 12416622771) (lf 12416622771)) (node (lf 1827035) (lf 127550328922204) (lf 1827035) (lf 1827035)) (node (lf 3440913) (lf 97863783383090) (lf 3440913) (lf 3440913))) (node (node (lf 5570453523) (lf 918829986595848216) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 14965620748) (lf 35738222026781) (lf 35738222026781)) (node (lf 131957033582820) (lf 114358336847880) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293509) (lf 1098986069003305028) (lf 3293509) (lf 3293509))) (node (node (lf 18143888187405) (lf 7084387479601361141788) (lf 18143888187405) (lf 18143888187405)) (node (lf 1908935) (lf 122606687322150) (lf 1908935) (lf 1908935)) (node (lf 16443662515) (lf 127550597431308) (lf 16443662515) (lf 16443662515)) (lf 3473785)) (node (node (lf 126456052433063) (lf 8043699249423435006004) (lf 126456052433063) (lf 126456052433063)) (node (lf 16174948557) (lf 13960208444) (lf 16174948557) (lf 16174948557)) (node (lf 70926889492573) (lf 9002839861568947552294) (lf 70926889492573) (lf 70926889492573)) (lf 878300895061114926)))) (node (node (node (node (lf 286739) (lf 981891933633462330) (lf 286739) (lf 286739)) (node (lf 11142328850567594819598) (lf 1080963974181027894) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007237) (lf 1004418178778546244) (lf 2007237) (lf 2007237)) (node (lf 909375) (lf 114361557778474) (lf 909375) (lf 909375))) (node (node (lf 42332338626571) (lf 810727105817378832) (lf 42332338626571) (lf 42332338626571)) (node (lf 7010591510958326464662) (lf 1135026961187274842) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 74772964802568) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 114361558073400) (lf 3473695) (lf 3473695))) (node (node (lf 10182836931263069331460) (lf 1135007169977434136) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564847) (lf 12818677772) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408012) (lf 91263491948556) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490135) (lf 1098993765584830546) (lf 3490135) (lf 3490135))) (node (node (lf 270351) (lf 9298086840443081441308) (lf 270351) (lf 270351)) (node (lf 129206375243915) (lf 127556167467050) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104664461493) (lf 9002812830075578630164) (lf 139104664461493) (lf 139104664461493)) (lf 13087014947))) (node (node (node (lf 4630585349) (lf 131954482479190) (lf 4630585349) (lf 4630585349)) (node (lf 63225878437907) (lf 8043699256020504772672) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357895706) (lf 1044943978019749958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 127557308317738) (lf 8658067569) (lf 8658067569))) (node (node (lf 5301723143) (lf 918813495263854608) (lf 5301723143) (lf 5301723143)) (node (lf 4362543157) (lf 1004393985495842824) (lf 4362543157) (lf 4362543157)) (node (lf 1908965) (lf 882780298319052808) (lf 1908965) (lf 1908965)) (node (lf 3227955) (lf 114362497417276) (lf 3227955) (lf 3227955))) (node (node (lf 18143619751945) (lf 1080976068271767576) (lf 18143619751945) (lf 18143619751945)) (node (lf 614467) (lf 1004410478975811604) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 114361557778444) (lf 16040943791) (lf 16040943791)) (lf 3514795)) (node (node (lf 1564815) (lf 9297996778346138517550) (lf 1564815) (lf 1564815)) (node (lf 59929625468997) (lf 1004418177570586674) (lf 59929625468997) (lf 59929625468997)) (node (lf 13872528070710259515496) (lf 7305793440084505690132) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 95662008287256))) (node (node (node (lf 4765048839) (lf 819734300642705424) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322962) (lf 1080969471739166784) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555702301) (lf 14966980700) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260675) (lf 936856486578520114) (lf 3260675) (lf 3260675))) (node (node (lf 10805715081) (lf 837755296490422296) (lf 10805715081) (lf 10805715081)) (node (lf 12886417588) (lf 122604674056200) (lf 12886417588) (lf 12886417588)) (node (lf 15503777959) (lf 909801896486076424) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 891820485607211076) (lf 3350935) (lf 3350935))) (node (node (lf 12550643867) (lf 6862972507520915324956) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 860285396503117862) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145169) (lf 114362765885452) (lf 16175145169) (lf 16175145169)) (lf 3457393)) (node (node (lf 319523) (lf 1135002771931463726) (lf 319523) (lf 319523)) (node (lf 114912858300559) (lf 945860937456959544) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315707) (lf 1098959680724238356) (lf 16846315707) (lf 16846315707)) (lf 138551552344088))) (node (node (node (lf 9739988966106397196292) (lf 8043483056850111528976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 134702322573461) (lf 1135019264605880396) (lf 134702322573461) (lf 134702322573461)) (node (lf 12987084341976450695200) (lf 134155384815708) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 1098976173398786098) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 95663954444312) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 122607894986764) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 1044909887320719368) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 1098987168514932806) (lf 3293511) (lf 3293511))) (node (node (lf 51129505521677) (lf 9297996768450533867548) (lf 51129505521677) (lf 51129505521677)) (node (lf 1908933) (lf 122606687453222) (lf 1908933) (lf 1908933)) (node (lf 16846315699) (lf 747678909252026388) (lf 16846315699) (lf 16846315699)) (lf 3219847)) (node (node (lf 3825524745) (lf 927840485727911988) (lf 3825524745) (lf 3825524745)) (node (lf 1728595) (lf 127556167467068) (lf 1728595) (lf 1728595)) (node (lf 68726792364093) (lf 91266713354278) (lf 68726792364093) (lf 68726792364093)) (lf 107214061436974)))) (node (node (node (node (lf 1204357) (lf 918841539252813888) (lf 1204357) (lf 1204357)) (node (lf 1581231) (lf 864793391090106426) (lf 1581231) (lf 1581231)) (node (lf 134154513055892) (lf 1044957722250641476) (lf 134154513055892) (lf 134154513055892)) (node (lf 2105583) (lf 13959135274) (lf 2105583) (lf 2105583))) (node (node (lf 81000833945388945089052676) (lf 7600896307069098344464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 1135039055815180400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 6567707497755597504520) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 101162318266424) (lf 3457321) (lf 3457321))) (node (node (lf 1237015) (lf 102262634922008) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779568160) (lf 134148203995148) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584211047) (lf 107756703268876) (lf 7584211047) (lf 7584211047)) (lf 3440987)) (node (node (lf 86441664369572614215221262) (lf 981870488727535644) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478226456770) (lf 134155384815658) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2023543) (lf 828743701471100948) (lf 2023543) (lf 2023543)) (lf 878300893047848976))) (node (node (node (lf 10000343173) (lf 119859854639194) (lf 10000343173) (lf 10000343173)) (node (lf 92487031319405306755432466) (lf 9298077853035035983936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1126021967331868874) (lf 122608834936902) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658034785) (lf 134148203970602) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892706443) (lf 79171280355344) (lf 13892706443) (lf 13892706443)) (node (lf 8120639541) (lf 860288693024784392) (lf 8120639541) (lf 8120639541)) (node (lf 7449944167) (lf 801715504489578504) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 13959397436) (lf 3424567) (lf 3424567))) (node (node (lf 10330320810210796666888) (lf 1135020364117164056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1663171) (lf 122609506353172) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 107756703416332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923)) (node (node (lf 4362346525) (lf 864786794020339758) (lf 4362346525) (lf 4362346525)) (node (lf 114912724082885) (lf 122607492759602) (lf 114912724082885) (lf 114912724082885)) (node (lf 13872528070710125199416) (lf 882786898073387028) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 105557411520536))) (node (node (node (lf 13355786375) (lf 79170608758800) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 927853679867445324) (lf 64325255864371) (lf 64325255864371)) (node (lf 12839366271999406604316) (lf 134154378797172) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3326211) (lf 9002893911361545863218) (lf 3326211) (lf 3326211))) (node (node (lf 1543675923) (lf 981870486713761816) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 1098953083654496264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584161895) (lf 1044909887320457224) (lf 7584161895) (lf 7584161895)) (node (lf 3473729) (lf 909834884116725828) (lf 3473729) (lf 3473729))) (node (node (lf 12550627467) (lf 7084360458003596869660) (lf 12550627467) (lf 12550627467)) (node (lf 15503843527) (lf 105014501015590) (lf 15503843527) (lf 15503843527)) (node (lf 7852679251) (lf 13959397388) (lf 7852679251) (lf 7852679251)) (lf 3178869)) (node (node (lf 1876149) (lf 7084387492795500675124) (lf 1876149) (lf 1876149)) (node (lf 8781650092566125297806) (lf 122607895412792) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298289549712696230074) (lf 91263491981350) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878301993364799516))) (node (node (node (lf 1138699) (lf 6641611572038928285712) (lf 1138699) (lf 1138699)) (node (lf 1098979476296319124) (lf 1080977167783559246) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 876645) (lf 1099005865245966440) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 1044936275599523896) (lf 3375385) (lf 3375385))) (node (node (lf 14161436819) (lf 819754091852234776) (lf 14161436819) (lf 14161436819)) (node (lf 68723570810909) (lf 107758515421196) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255266891) (lf 9003056017858387312648) (lf 8255266891) (lf 8255266891)) (node (lf 3260747) (lf 1044946171204436042) (lf 3260747) (lf 3260747))) (node (node (lf 51131384569869) (lf 864776898415689756) (lf 51131384569869) (lf 51131384569869)) (node (lf 1908873) (lf 122607492284458) (lf 1908873) (lf 1908873)) (node (lf 68727329415221) (lf 114359141744660) (lf 68727329415221) (lf 68727329415221)) (lf 3506557)) (node (node (lf 162731479318536) (lf 1080962874132398132) (lf 162731479318536) (lf 162731479318536)) (node (lf 12470512453668972421186) (lf 7248535612) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 114852675792886373586534460) (lf 882796793678037030) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 107214061633582)))) (node (node (node (node (lf 1597575) (lf 107215269593152) (lf 1597575) (lf 1597575)) (node (lf 1581201) (lf 9298077849736501100602) (lf 1581201) (lf 1581201)) (node (lf 12618104422856248672326) (lf 1098986074036666436) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056431) (lf 134148203708458) (lf 2056431) (lf 2056431))) (node (node (lf 9887797112474236461060) (lf 7600923328666862616592) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339772813337) (lf 107764958093380) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876069) (lf 666607518889443336) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 1098979471933669432) (lf 3260715) (lf 3260715))) (node (node (lf 5838675991) (lf 105558888153112) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568800) (lf 122605478952980) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960495) (lf 882803388063301644) (lf 7449960495) (lf 7449960495)) (lf 3277149)) (node (node (lf 1564833) (lf 1134992876326617116) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 882810542271004722) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 891794094777925652) (lf 8121147447) (lf 8121147447)) (lf 981891930814890000))) (node (node (node (lf 1105927) (lf 13087211616) (lf 1105927) (lf 1105927)) (node (lf 102816485367955) (lf 105559559422016) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 122609506795594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 9002839868166017318962) (lf 8657838145) (lf 8657838145))) (node (node (lf 1187857) (lf 981863891657768976) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 122604673794056) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449927751) (lf 801715507710803976) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 115454895603772) (lf 3391803) (lf 3391803))) (node (node (lf 10330428900450345582600) (lf 119854821228568) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1459208065340948484) (lf 1044940126843371540) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 13577380161132323242088) (lf 7248248844) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244397)) (node (node (lf 6509830169) (lf 927837187193028654) (lf 6509830169) (lf 6509830169)) (node (lf 13758972100) (lf 882810542673657912) (lf 13758972100) (lf 13758972100)) (node (lf 8389615675) (lf 909808494763917332) (lf 8389615675) (lf 8389615675)) (lf 113262784528408))) (node (node (node (lf 7305658333200028598407) (lf 79172890460176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286613) (lf 981896875395989580) (lf 33538930286613) (lf 33538930286613)) (node (lf 794719) (lf 122609640243282) (lf 794719) (lf 794719)) (node (lf 3260685) (lf 114361155551282) (lf 3260685) (lf 3260685))) (node (node (lf 3422740499) (lf 1134992876326060056) (lf 3422740499) (lf 3422740499)) (node (lf 137451705688242) (lf 122605478772748) (lf 137451705688242) (lf 137451705688242)) (node (lf 8121098345) (lf 936856483759947784) (lf 8121098345) (lf 8121098345)) (node (lf 3178821) (lf 114362363510852) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 6863008536317934354460) (lf 1286173) (lf 1286173)) (node (lf 1630405) (lf 1004411579695415334) (lf 1630405) (lf 1630405)) (node (lf 8255332403) (lf 1044950569250865164) (lf 8255332403) (lf 8255332403)) (lf 3342709)) (node (node (lf 6912598055) (lf 7527136372163099492404) (lf 6912598055) (lf 6912598055)) (node (lf 132505178595533) (lf 107758515421244) (lf 132505178595533) (lf 132505178595533)) (node (lf 68727732019261) (lf 936846590168416294) (lf 68727732019261) (lf 68727732019261)) (lf 981891931620196380))) (node (node (node (lf 5033271307) (lf 8043564121643404345360) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 131948912312406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843843) (lf 666607512983797768) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 936856486981173304) (lf 3375389) (lf 3375389))) (node (node (lf 29138736029715) (lf 1080962874132037656) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564735) (lf 115461539381260) (lf 1564735) (lf 1564735)) (node (lf 137454927306954) (lf 801722100888010764) (lf 137454927306954) (lf 137454927306954)) (node (lf 3457359) (lf 127557308317788) (lf 3457359) (lf 3457359))) (node (node (lf 87971467575444) (lf 8043699236229295472668) (lf 87971467575444) (lf 87971467575444)) (node (lf 58829979639883) (lf 14965768234) (lf 58829979639883) (lf 58829979639883)) (node (lf 112434676557187077582389300) (lf 6789203541226405904404) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3408255)) (node (node (lf 10994736881380117200906) (lf 7084387493895012302902) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309248211) (lf 891820491177246788) (lf 16309248211) (lf 16309248211)) (node (lf 17181942010) (lf 114360350244902) (lf 17181942010) (lf 17181942010)) (lf 927848737702264884))))) (node (node (node (node (node (lf 155655) (lf 981891933365026870) (lf 155655) (lf 155655)) (node (lf 61026049777679) (lf 918834385984782390) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728661) (lf 114362363404356) (lf 1728661) (lf 1728661)) (node (lf 1007735) (lf 114361155076138) (lf 1007735) (lf 1007735))) (node (node (lf 13624369291) (lf 7084360451406527102992) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 119854821277786) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 882780298318807048) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 909828285973217336) (lf 3359007) (lf 3359007))) (node (node (lf 10182836931263069331474) (lf 100062001020952) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1581247) (lf 14966030348) (lf 1581247) (lf 1581247)) (node (lf 110016824881924623630630988) (lf 81371108376588) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277139) (lf 134154378182764) (lf 3277139) (lf 3277139))) (node (node (lf 10738704532) (lf 927827290917290012) (lf 10738704532) (lf 10738704532)) (node (lf 113813212455051) (lf 122609103093802) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104664576181) (lf 801722103706828820) (lf 139104664576181) (lf 139104664576181)) (lf 107214061027363))) (node (node (node (lf 1089541) (lf 113262784872526) (lf 1089541) (lf 1089541)) (node (lf 32439284441139) (lf 1135009369001230394) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398278171) (lf 1004418178912763974) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958079) (lf 1098986069003108394) (lf 1958079) (lf 1958079))) (node (node (lf 5301739535) (lf 9298023783451228373008) (lf 5301739535) (lf 5301739535)) (node (lf 3825655833) (lf 122604673400840) (lf 3825655833) (lf 3825655833)) (node (lf 7315693637) (lf 9002758780282980319240) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 1044942872669356092) (lf 3506479) (lf 3506479))) (node (node (lf 12282159239) (lf 112155958018072) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 81370236289044) (lf 1597507) (lf 1597507)) (node (lf 16175194343) (lf 101159096745996) (lf 16175194343) (lf 16175194343)) (lf 3440993)) (node (node (lf 1826971) (lf 810743598491795502) (lf 1826971) (lf 1826971)) (node (lf 59929625469003) (lf 909832140035276850) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528440393833) (lf 1044916484390223892) (lf 66528440393833) (lf 66528440393833)) (lf 107212048367632))) (node (node (node (lf 2617368583) (lf 702640708586242064) (lf 2617368583) (lf 2617368583)) (node (lf 1089973376620331187) (lf 1080969471202164800) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51133398229021) (lf 115462680338514) (lf 51133398229021) (lf 51133398229021)) (node (lf 3187075) (lf 1044932977064640562) (lf 3187075) (lf 3187075))) (node (node (lf 1224996691971784712) (lf 1080943083460100112) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 105565532897460) (lf 1004413776705437704) (lf 105565532897460) (lf 105565532897460)) (node (lf 15638257831) (lf 8560117987306438590472) (lf 15638257831) (lf 15638257831)) (node (lf 3244349) (lf 127550597431356) (lf 3244349) (lf 3244349))) (node (node (lf 6107389979) (lf 131949449314328) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1099000914557960212) (lf 1630279) (lf 1630279)) (node (lf 16175194345) (lf 1044942872669356044) (lf 16175194345) (lf 16175194345)) (lf 3285391)) (node (node (lf 12953329821) (lf 1080959575597514798) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339945998) (lf 909832140437930040) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599003) (lf 1098992668220751892) (lf 16980599003) (lf 16980599003)) (lf 131948912074776))) (node (node (node (lf 1140924421) (lf 7084252365015470014480) (lf 1140924421) (lf 1140924421)) (node (lf 134702591025331) (lf 112158239883340) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827023) (lf 127558314950748) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 1098976173398655026) (lf 3457297) (lf 3457297))) (node (node (lf 10134659219) (lf 927837185984806936) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 105015306240012) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 1044949471886901256) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 1044942872938086468) (lf 3342661) (lf 3342661))) (node (node (lf 33537319477269) (lf 7527109337371195686940) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630345) (lf 1044940128051331110) (lf 1630345) (lf 1630345)) (node (lf 16577880275) (lf 134148204101644) (lf 16577880275) (lf 16577880275)) (lf 3506553)) (node (node (lf 126455515504774) (lf 918833286473154612) (lf 126455515504774) (lf 126455515504774)) (node (lf 14027432081) (lf 13959422012) (lf 14027432081) (lf 14027432081)) (node (lf 68727329366109) (lf 882796790993616934) (lf 68727329366109) (lf 68727329366109)) (lf 878304193596047406)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866743354) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419407) (lf 1135007169977974838) (lf 11745419407) (lf 11745419407)) (node (lf 1613973) (lf 122608700588100) (lf 1613973) (lf 1613973)) (node (lf 115457138689183988937637950) (lf 1044936275599491114) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944059559941) (lf 819734305072136208) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 131949449314400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 1044909887320064008) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1044949475108126776) (lf 3490079) (lf 3490079))) (node (node (lf 10537312389) (lf 864793387331960856) (lf 10537312389) (lf 10537312389)) (node (lf 1581121) (lf 7248535564) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590604) (lf 882796790993436684) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3539287) (lf 127550597431388) (lf 3539287) (lf 3539287))) (node (node (lf 778273) (lf 85768350122012) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 127558314950698) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980549813) (lf 828743699323617300) (lf 16980549813) (lf 16980549813)) (lf 107212047581200))) (node (node (node (lf 1409392645) (lf 13087211606) (lf 1409392645) (lf 1409392645)) (node (lf 92484965266054652776169490) (lf 918839883542921280) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003407855819) (lf 1044943972181205062) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 13959528490) (lf 8658067553) (lf 8658067553))) (node (node (lf 5301985295) (lf 8855355968876922372112) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542169) (lf 105012487602184) (lf 35737953542169) (lf 35737953542169)) (node (lf 2007269) (lf 114358336438280) (lf 2007269) (lf 2007269)) (node (lf 3277107) (lf 111056849027132) (lf 3277107) (lf 3277107))) (node (node (lf 31338296188949) (lf 112158239719448) (lf 31338296188949) (lf 31338296188949)) (node (lf 680003) (lf 1004411578487455764) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 101161244229644) (lf 16040911055) (lf 16040911055)) (lf 3539297)) (node (node (lf 8191210140627507527822) (lf 7527136368864564609070) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 122607492628530) (lf 51132458639373) (lf 51132458639373)) (node (lf 13872528070710259515448) (lf 936856484565254164) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107214061027352))) (node (node (node (lf 9597689991) (lf 837748699420622864) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 9298239982621621616704) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 127558315802728) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 882803389674061874) (lf 3285391) (lf 3285391))) (node (node (lf 14026940553) (lf 864776894657298456) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 1044940126038065160) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 114358336585736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 936859786321412164) (lf 3375425) (lf 3375425))) (node (node (lf 14698127515) (lf 7527055294175667142684) (lf 14698127515) (lf 14698127515)) (node (lf 12027664488512300269574) (lf 1004400584578973734) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17248952529) (lf 111056849027084) (lf 17248952529) (lf 17248952529)) (lf 3482023)) (node (node (lf 352291) (lf 6863008549512073887796) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 1004418177973239864) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250203) (lf 9003056024455457079316) (lf 16846250203) (lf 16846250203)) (lf 878297595318222876))) (node (node (node (lf 9731907719) (lf 702640713149677584) (lf 9731907719) (lf 9731907719)) (node (lf 12416622741) (lf 113256140816462) (lf 12416622741) (lf 12416622741)) (node (lf 12987084341976450695200) (lf 127556167499880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227925) (lf 882806686598266936) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 1080959575597105176) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977629) (lf 12818284556) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315742763) (lf 74774039199752) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 1098987168515063878) (lf 3342663) (lf 3342663))) (node (node (lf 33537050976269) (lf 7527136358968959959068) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613961) (lf 1098983323579875366) (lf 1613961) (lf 1613961)) (node (lf 16309182643) (lf 828743699055067156) (lf 16309182643) (lf 16309182643)) (lf 3375485)) (node (node (lf 7046897703) (lf 927840487338524724) (lf 7046897703) (lf 7046897703)) (node (lf 63228026216531) (lf 127558314950716) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672658419804) (lf 1098969576328626214) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1080971124630487086)))) (node (node (node (node (lf 1597573) (lf 927848738507571264) (lf 1597573) (lf 1597573)) (node (lf 1433745) (lf 9298023806540972556346) (lf 1433745) (lf 1433745)) (node (lf 65426781003847) (lf 107764958199876) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105567) (lf 6174507050) (lf 2105567) (lf 2105567))) (node (node (lf 9887797105876965343236) (lf 837748703581650960) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 122605479125012) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 666607515668217864) (lf 1925315) (lf 1925315)) (node (lf 3522857) (lf 1098979471933538360) (lf 3522857) (lf 3522857))) (node (node (lf 1677910035) (lf 1135009369000722456) (lf 1677910035) (lf 1677910035)) (node (lf 11806492703664705601592) (lf 134155384815628) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584211023) (lf 13958987788) (lf 7584211023) (lf 7584211023)) (lf 3490139)) (node (node (lf 1319067) (lf 9298140883638609985564) (lf 1319067) (lf 1319067)) (node (lf 8043708269824413548682) (lf 860288695843356722) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147507) (lf 828743702544842772) (lf 8121147507) (lf 8121147507)) (lf 878307490117713936))) (node (node (node (lf 1122437) (lf 1135026965952036954) (lf 1122437) (lf 1122437)) (node (lf 102816619602099) (lf 927847082797678656) (lf 102816619602099) (lf 102816619602099)) (node (lf 999919527894007962) (lf 1098987173548294214) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658034753) (lf 134148204101674) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892706439) (lf 1080943082923016208) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119897) (lf 1004403881100640264) (lf 66524279119897) (lf 66524279119897)) (node (lf 7986815079) (lf 7231925392399170682888) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 127557308317756) (lf 3506487) (lf 3506487))) (node (node (lf 10330428900450345598996) (lf 131948912230424) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1728707) (lf 1004418175557320724) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 13959135244) (lf 1974385) (lf 1974385)) (lf 3342691)) (node (node (lf 6509830173) (lf 9298023799943902789678) (lf 6509830173) (lf 6509830173)) (node (lf 114362968260804) (lf 1099000916571226162) (lf 114362968260804) (lf 114362968260804)) (node (lf 2056315) (lf 9002893894868871446548) (lf 2056315) (lf 2056315)) (lf 105557613084696))) (node (node (node (lf 11208351879) (lf 981863889643962384) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834773) (lf 981896874993303628) (lf 33538661834773) (lf 33538661834773)) (node (lf 12839492372788972978204) (lf 134154378182751) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3211529) (lf 945870282903142450) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 85768349646872) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 1099000913752653832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121032807) (lf 74774038937608) (lf 8121032807) (lf 8121032807)) (node (lf 3506497) (lf 945870284111102020) (lf 3506497) (lf 3506497))) (node (node (lf 14698111115) (lf 7527082315773431414812) (lf 14698111115) (lf 14698111115)) (node (lf 13893165191) (lf 122606687060006) (lf 13893165191) (lf 13893165191)) (node (lf 7852679219) (lf 127557308317708) (lf 7852679219) (lf 7852679219)) (lf 3228021)) (node (node (lf 15302295684) (lf 7527109350565335220276) (lf 15302295684) (lf 15302295684)) (node (lf 8781650092566125265038) (lf 1098983324787834936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072701) (lf 114360349704230) (lf 2072701) (lf 2072701)) (lf 878304192388087836))) (node (node (node (lf 1006739467) (lf 7527055287578597376016) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 1135020364117311566) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 1099005867393450088) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 101162318004280) (lf 3424537) (lf 3424537))) (node (node (lf 7748434236364146507923) (lf 864790088797028376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11658630518499585720348) (lf 122608700391436) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7181262891) (lf 1098953083654602760) (lf 7181262891) (lf 7181262891)) (node (lf 3293515) (lf 111057922916426) (lf 3293515) (lf 3293515))) (node (node (lf 85837127537679366701088780) (lf 9298023790048298139676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1044949476048404616) (lf 105015708942378) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 68727597867109) (lf 81370034814996) (lf 68727597867109) (lf 68727597867109)) (lf 3539325)) (node (node (lf 162734700691494) (lf 98964100350004) (lf 162734700691494) (lf 162734700691494)) (node (lf 12470404365078690807826) (lf 14966161468) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754468946164) (lf 936857585284857894) (lf 140754468946164) (lf 140754468946164)) (lf 1135014320159031342)))) (node (node (node (node (lf 1204363) (lf 112163272966220) (lf 1204363) (lf 1204363)) (node (lf 1974465) (lf 9298140900131284402234) (lf 1974465) (lf 1974465)) (node (lf 12618104422856248672278) (lf 1098986069003329604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056415) (lf 114362363183146) (lf 2056415) (lf 2056415))) (node (node (lf 1171471) (lf 864770299064221712) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 122608834625599) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315726437) (lf 9002677715489687502856) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 891820483057057852) (lf 3309867) (lf 3309867))) (node (node (lf 5838659603) (lf 105559559241752) (lf 5838659603) (lf 5838659603)) (node (lf 12953526433) (lf 1004400583371014164) (lf 12953526433) (lf 12953526433)) (node (lf 7449927727) (lf 114361155076108) (lf 7449927727) (lf 7449927727)) (lf 3293533)) (node (node (lf 1826977) (lf 1080949680529866780) (lf 1826977) (lf 1826977)) (node (lf 1679437) (lf 882803389875388466) (lf 1679437) (lf 1679437)) (node (lf 7986896983) (lf 909808493555843092) (lf 7986896983) (lf 7986896983)) (lf 107212048171024))) (node (node (node (lf 1006706695) (lf 138551552344160) (lf 1006706695) (lf 1006706695)) (node (lf 133603213615283) (lf 105561170034752) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555817037) (lf 1004418179181199434) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249050865) (lf 882803388063383602) (lf 17249050865) (lf 17249050865))) (node (node (lf 9346855575561) (lf 9298140877041540218896) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 882810539452432392) (lf 8120639513) (lf 8120639513)) (node (lf 7986798663) (lf 9002812823478508863496) (lf 7986798663) (lf 7986798663)) (node (lf 3440955) (lf 1044950569250865212) (lf 3440955) (lf 3440955))) (node (node (lf 1269787) (lf 1135026961187029016) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 1044957719029415956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657386792662171752) (lf 134148203708428) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3260781)) (node (node (lf 4362346513) (lf 927837188803641390) (lf 4362346513) (lf 4362346513)) (node (lf 13960323268) (lf 882806688410271800) (lf 13960323268) (lf 13960323268)) (node (lf 8255266907) (lf 909808495837659156) (lf 8255266907) (lf 8255266907)) (lf 13086933016))) (node (node (node (lf 1122313) (lf 1134986279256260624) (lf 1122313) (lf 1122313)) (node (lf 64325524332597) (lf 8855419052257054507084) (lf 64325524332597) (lf 64325524332597)) (node (lf 778331) (lf 1098993770618060882) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 1098992670234017842) (lf 3293453) (lf 3293453))) (node (node (lf 5570224147) (lf 810743593928343576) (lf 5570224147) (lf 5570224147)) (node (lf 1126004372998078618) (lf 105014500835340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196226605860044900) (lf 882780299929878536) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 1098992671441977412) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 7527091322972686172188) (lf 15944730714125) (lf 15944730714125)) (node (lf 1712327) (lf 1004413778718703654) (lf 1712327) (lf 1712327)) (node (lf 7718199347) (lf 127550328897548) (lf 7718199347) (lf 7718199347)) (lf 3252619)) (node (node (lf 88859811120685952352403462) (lf 864790090944610356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912858316945) (lf 122608700391484) (lf 114912858316945) (lf 114912858316945)) (node (lf 70926889558125) (lf 828753594928267302) (lf 70926889558125) (lf 70926889558125)) (lf 107212853477404))) (node (node (node (lf 2885804043) (lf 783705506442493968) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 138546787385430) (lf 101717107957927) (lf 101717107957927)) (node (lf 843811) (lf 747672307484426248) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 882806688208945208) (lf 3391773) (lf 3391773))) (node (node (lf 15944596496389) (lf 98964099989528) (lf 15944596496389) (lf 15944596496389)) (node (lf 532543) (lf 115455096930316) (lf 532543) (lf 532543)) (node (lf 62129722712141) (lf 828743699054886924) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490127) (lf 13959528540) (lf 3490127) (lf 3490127))) (node (node (lf 87971467575444) (lf 918820092333621276) (lf 87971467575444) (lf 87971467575444)) (node (lf 99739700883462732043010058) (lf 107764957872170) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13724936103172250681396) (lf 801722101559345172) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3441023)) (node (node (lf 90068884532267569981440010) (lf 7527109351664846848054) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 891820484734795844) (lf 14698569875) (lf 14698569875)) (node (lf 16980590836) (lf 1044926379995136038) (lf 16980590836) (lf 16980590836)) (lf 107214464008244))))))
set_option maxRecDepth 524288 in
private def p22730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1936326800e8c93192400746458c8a003a237c1b708ba11bc39287730cfe05040bc87710b7a17c4391877b0d76096c16ac30105a90b5e18082d68857117c215441d88c2107220fc461083d108623084208793118c1e4437f865a0dfa1c1c32d07050fee19783fa88db1174236446b88ba11aa7f1c1c31fc5149e1848526864b0c1c1924fbd86123ef2800c1c11f313dbe31e8f6e8dcb13dc3724f89866a3e2219fc56f067d3d1e1948f469edb0c047b644c186561302074c30901d1084e186821287b3119c1ec443588ca10d21cec33507390e5e19a8396872b0cd41ca43d388ce0f4a1e8c46707a10f5e23383d6851f0c2c147429386160a4a14ac30b05290b7618482dc85b70c2416d4401866e1002146c30b05190a46185829086b30ccc1ac4399866a0e621cdc335073510f6232843c8873119421c443788ca10da21dc46508753c7e19a8f1e9fcb0ccc7f24f97895e3e5a7e0c0351f82044a7ffc4ab0b253ff609b8ffb8e4e19de3b186768d131a240ca4ff980660d027fbc10b1feb3e8c1a04ff38922164a386c72d0e191ad63b186b49fe3078c0f28011090e075a7f7c5811fdb0d047f5c4b10eb53fa606c8fc49fcf19c43ad4fe580b613341ac434186520d027f1c45d0c7a11b278cc1551e313f862e385fa9fbf06d41728fdd828205e2058c157016206ba342c6db0d093f6e0e18fca8a4f172416e447188ba11c2292c5270a4a126a7ecc7270ec31d8c3b04901857e0aa415d89009fab0afc15d87b898fb3f547ec817302ea31f27eccc9b02de32327ebc4c709c93f5664b8c8502e2334a7e9c03500e53f46309861b0bed3f16194803302123e8c1a04a0394063f127e4cfc90fc13f3e3e5806b0f4d3f3640e82b90f953f2e22e863d08da3dc414f4fc9903a0b9440848c3928601ac46142df86120b7a7e3c03700a601ca350c6cd0d41280e15c82a714053f1648582a112453f0e00b801d00e53f0600d80729f7f014c0f4423383a208ca7dec5c905bd0c9632083249e67131c0f246a39e661a8a7ddc0a504190b8618482e09f730c242e482e09aa305340c145318c5615e42f8452d8a6214b424d4d41839e01ec0fe42a3854635046a283a31ac135061518d41074235226a7c4a3068135061d382a293a70e6c1ce83cb077d0a8e6a88d4f075a350214ec29d1f720a8c4e882bd13a50a8e15182ab13c13ee614e88ff11ea0a9447b4fb78072044a7daca5f14d611045324fb38c5a17c2796c32d09ee3cb43724fb187520e947714faf80620d0a7d6c3090ac6159416e46e5839e020c0fe4343894e0d0a323c3b1094e13bc19481cf00f600c432344b18e421b9201dc4b10076075a7d5c4af0b2519c639086709f53152c2a386289f4f0afc2c04fa586520ebc0b88f471ed63e8e37386738d9a19ca7d0c3ad075e32427cfc48f092217527cec6410bf93e6e31883189f33117431c846e9f2f09cc7c74f5d894a3d727cac6ab0cd93e4e199846706b11aae3b586aa9f2309bc7c7c03903ad195e32b8edd09523c1a32bc4a5094e3b7a19fc0f5080109ee181827a80db00b419f806d0cae1b7a7b7c2ff1edd3e36016833e9f17073c0e88e069f13053c0a583969f0f1b3c0d6c77b0d4503460ce81ad01a13e1622e846f02ee3dee3928ef38ee619fa2e2c5431e661be22e1c5c50b86126a767cef31dba3dec7674ef39de60e941d18d589de73bcc1d88d4c9f0713ec1ca85cb09353e0618383249eff171c2fe4f7d828610b27bdc3ab0746350a7bcc5190a850f5623380b907a93dde66e8ce90762322a7bacf751dba0ebc6ac4f75875a0ecc6a14ed99aaa3bfc1d88ed89ee711740e18f6f08de3dc636b872b8e5a1caa7b7c1c306393db62e0814705a9061e18485d10a4a18a20c2c185032e061a7adc4851eb6143a7b5c25b1ed3036408544c1898201341a946578eda195a7b3c6dd06813d962e486289ec718fc2fb4f618e121dec33a4f5f8bce0ecc287433b86520cea7aec5e90a1d3d6e39d876b0e613d662f385829eaf13b42854f5586520d0a7a9c4ef0a153d462f4850c9e9f0cfc2878f4d8dc21cf63af873c9e9717a42c146999e961a62327c64f0eb2160a323c1fd0d32191c36e83428de31bc47a5c76b0db93d260b8809a9e8f12a401983429e8b15b42e9824a9e87036c0854f41836e065423686870ef61c8a79fc32f0aaa036c1fd4f3d82e20ecc04e4f3b823a166c09d85b30a2319ec39687668a1b144423a850c9e7313b41d3850e81d3174416e40e781d2039c0d743d58a660f52300c4670a660f622ffc5ff0c22180279bc46707a91bb639086ec8def1bdc34c4f358c1e150c3bc8f338ef61d22798c76b0de11ba632386e89e5f1dac34c47078c9e1c1a39cc4b906a1192e32587388d5f193c35746eb8c961baa796c3810ca61a7a37bc76b0e75194e32986f68d271dac3494f2b8d5a1a6e3af869a9e5306f422e806b08de03260648f278e52199e3a786669e4b049c09280249e47171c0a7843886371aec3bd876e853f0bfc18d429d9e460a7415b829f12010a767918a03053a248a791c2b105320abc4854f21833206840c14f1f8296053c1cd4f1d8c2e1854199833507b139ee78e8e89076239ea78ec3ab074a3a0a78dc19b0346060a69ccd391a7a0ebc7614d3987620eb469c4f198c3218441704f17855e0ac43e5433d86520cf278ac1c30631) (q (ReplayFast.packedGroup 6 0x18f47b9844d210227e23bfc77f13f6046481850738c7e17f2818d0230bfd3f2e08c8d371f9605c42ff83bf082636823bfc9a713c222344ac81b3208a1b5c395877e934f256410f821513f2269c81889fb0c8227dc44681b30c7241dc8399000a063223410a89a7043e27e44ac81b30c5a41dc3bfcf4f13ed1936384872308e1046681882210efd045e08c811704661abc326506f828241ba3bfc9f720621dfc0e189ef843a27823bfd0a313d227e44fb8639206242944f090a712b207147d2846d0efe1c8c39481ad0e9a27bc81841498292052c01250a7a14a278431c9031089a11b43bf87230e5206b43a689ef842e269c28c8f7903de08341f180af13dd429610e90309f4b10fc7d2506f85da41ba851c3e7206142460a781828d17199c345504d829a3ee2818d031111a27dc0e0821f043227844d3863d014a428c4f4909108da1dfc3918729035a199c06381ed0ed60f8482650a387ca40c2850d0370639427e309861b0bf9427628790978cc21d0a818d09713f640c484dc18521333e5c2ff509793ee27e431c888d038240c484a821513c227660c2903905ce27640a682db01d60b8447f8f45057227cc220877ea12b27e444689a7044618e40e081c7210e424e83b9000a123112c21f89fb13e618fc7bf508f86f6423629083c68ad315a4314508b838e3542844c0310135421e2208fa59f4a060a842c5c91f39420e0a082e502f541161799044a06322344ac903113d2024c0d989f7089a3dcc4fc821f13c218f4840c46d0e5208648404f73889a024c0d98639200203243948667018a06445018f7313c21dfc09888fe9ee706cc049844d20021ca433380c5014a3dca840c9a720f7199c828c0a5018940c64ac83e5111a27dc82889fb13f218e483d89e120620b944ec8fb902b227cc221907f8efe0ae447f507d8c46084a83dc9f9111a41444fd864120e618e40d9846d20ee3dca828c1b30c5e3d3c1f289f920a241dc7b989e0a0f318bc23650778e521d343338723035a029428c90759ef21dac0f880c6a0a30bcc8285073888617f42e389f2a06322344fc89f70c7a06cc81b9030a0e30504837c5bd05ad41b614f85f320d71d1c36850438b8e410a834c6ff0e69419e2e3903b829e40ea832d0170a81418e2388ffb02754186087817e8ccb19dc332505f844a0b5282ec1ad0cc5416e18c9059a02a04ea82bcf25052541460da9050a0ab174c21e50298a2e40a2829c677026d1a2677986888d0b17cc3428776a0a3113c7e5504f828e10b2826c52113dd412e02981e6a093131c0f35047823a04ea822c631053d410e0a7843aa083145c1e3503f8286112481ec5bb085940ee1c2843aa0730a7c81bc6d7206b1cac2384605870a15160ac85d3087514fe2a286050a7d40ce0da90318c760a7a817c345077d40b633486d6a05700dc0eb5029814e0f1a813d019018d409633380c6a04710341df50218e9a150a80fc17b203b3dec23647538db21d4a80dc0371f5d4066333872908e1405e8078470a02b19ec36b50138a2e150a808c46d201f1cac3a8500d8a420832805c4c71f7d4026063866b0a85401e2dd842aa00b11b42f990038e8e1c927ead0011e4e031a7e6c4b10d193eee350868e9f6300e47d7c4ad03ad3e960a789f29f3719543914f8d809e01440d74f858ca21a32064c0c920013e0e0ca87348cd719ac3a94f7d803201ca7b9c215134d3dae2548fee890b1d142424f678a5215427afc5bb0e713d6605380c69e9f18bc227846c9e831b0c3974f3d81ea15bc1254f2d8be212942f94f1589523d9a4e9c33513a53b6622e8f409a9f0ca47a74a03836e3e12036c32900d924060178f3c8f0712947ac4781894a3d7a3bfc2ff1ee51df67ba8ed881631194058477b87563ec23bcc3b11f5d1dce0168d4e8ee3020c796476d9faa3f323b5c3051f751d8e4808a028ebf0bfc7cd434386520d0a3acc3291f191d3e0198fa48e73117c7be472d86561ce2390c3351f051c5e0198f6a845f0744117431d85fe0c720fec1cf03f907fe0e781fe83f7073c0fd434d86560d321a9c32b06a509f6181827c83bf07340ef420d860a0832104c30504110e06196838084170c14105423583a208d2118c1d104611b6e17f8f1486330bfc18c431785fe0c5a18ac2ff06290fe619783f8869f0cac1a7435186560d421fac32f07e90fde19783f6885b117c21643c788c60f1a343c6db0d0d1b6636d86d88d871b6c36146b98db61ae2354c6db0d511a5e36d86968cd71b6c33541958e5a0652341c72d0d051bfe39686fe8d9b1cb438b46698e5a19a233dc72d0cf5003e366800e8d971b3436546618d9a1982359c6cd0d65194639086508e3f1c8438f465f8e42197a3a6c74f0e991bf63a786fc8d2b1d3c34a470b8ec61c2a3a3c7730ee11c4e3b987128d7b1dcc35e47318ef61cc232ac77b0ca91c463bd87108e131dec38446f98ef61be235dc77b0d751d163a387588e3b1d1c38e46c98e8e1b2238dc75f0e351bce3af86f28d8f1d7c363465b8ebe196a291c76d0a451a463b586908c8b1dac32247038ed61c0a307c7830c1d1cde3be860e8e6b1e0430747338efe183a398c7790c1d148e3a28522890b1ccc24246918e621212347c73709091a3639a8484832b1a3c0ca468b8d1a0652343c691032919fe34581948cab1a1c0ca400f8caa003a328c651001d) (ReplayFast.packedGroup 6 0x2d145e1843b17992d16186830b03ca123c0f180190966124400d803d03d643f461b8c5f08772e8c31081a506a20f041cc843a89ef0744194830d0616079424781e300323fc412784b3007a07ac1a086dd0dd21aac34884f721fa2d145c98bf901b22d6227bcbc316ee0d4427b83c107322f1a376c6ed0d192e9e396830b060e0b2c2b882748e5b0744194826f1f2e2f0c5bb8bd71772155c16883f3178e0e641e0872d17471ba45b9c6dd06810fce27b8fbb0dc9020e01681eb06520c3418581e5091e078c00c84b30922006c01e90f321f618840d28ba316e6073c1a086dd0dd20d441a983c107322e9c27b80830d2219141f98bab087710ec2004aa5845643ec86f8c1121e62a940f98ab0954b07cc5578aa500622b4455d83b121ce1a647aa4c118456437c0f98abe845731bc87d8c11171a07ac61690df159e0114016830b061a078c0f290f30032123c2598bb10456310c1cc83c106a21ba436e8f5518c70eb463150fba1f630442538c6ea1fb0c2c18682711fe143ee24f84a3182d43e60b9810aa1ef047485990dd8a2204da351d0dd0d461daa87ac4950b2527fe37689ff073143ce184830b061a078c00d824d092207924ffc3c106a108b603d8096845713bc19481d106120c2c1d180831eaa1b743488645045a08ac4ff50f189de1a42876cfa7058540d685c90350d6d43ae1b48bc986160c1c3b182cb17911bae23180af03291926375864883d70c2c18684cd00b607aa7d3c30b061a3cca5b7c5d70b052dae25c834c96ab01f404d4b5182de042a5a6c309061603d607a856f04992d263a4854296331aa43074adf8aae036456f82330d621aac33887551f4e042256fc2a7055225760848fe70b010b0e8758b1915be0b0c31083090c3206740d28b6b16aa05f45a4816f21da25745a8827104ca2dbc2fc8b4d0bd20b444b650ed96aa2dac161862106121864183896505a22d341358b6f0bf217a44bb495d85422d54161862106121864185895d05a20b9c5a6896304d617e2875c2c30c420c2430c830b060e09cc137826916de2d445a68b5516d617e45a485e905a228041508a1693b70b944ed50e980f6026a873c2d116cf13bc6a04b5985a208d2163c30b060e0b1a4aac95512a60b9c4ad49d1897201141a940a9815208324e7c7450b010b0e1618309061643845a689d121d2273c5aa82d1169127468708b4d00762d6487882c306160c1c5b78b67163243b401990eb13a2155c11986b10d5619c43aa81090b020af487350eba1c2096c5a64b6796de0c24185830721262d9c8758b4ca1e300ec5ac84a716d543be2ab8580a1db0c2418580d301b209145a642c386160c1c16190ed060e2d4415082a711ed2d9e5b7830b060e00e40eb84ad16ce046416285ab16a143b68708b4d06160c1c8748b6f21d7095487350e9a1c22d3418583071f2e2c6412990e7858a2d42872c03721c712bc0eb50e186120c2c1238245091600540eb50df86160c3402981e2a1bb14642a050db85e21d7a86cc3010b7a1cc22b6c6d90c1d15a62b68568a1af16f42f950d5815e4232869c72b0d9a11b40c4842ca147070405390a308e1434608e8635219f06f4866c1370cee1c9c23850038c5e400a816d02d0639432e0a085bd05a943262d28294a18f0d1420a50c5838211c2861c44f02f5430608e859b083d42fe228868585da1a1285ecf25004a08e414850bb836e050c221901e9def0aac77b50b98556046c2ce827ca027137480950b788822372802c5bb200942d60de813aa167166c2d74ef7823642ba768c2a30ef63b441d88ef681df03cc07781ae932f112c226843f132d42c6858844b089e2342858c931089a23727fdc11102f904ce7fd8132a15f18d4831c1bd20c542b60dd82f10c620abc18c488d816e14a444650ab8a6602e41eb50a99fd615ea827c5c1209d0ede1a28385076d41d628c80a50cfa1a040d686670e9a41d2793cf2701891a2e34580c4a04f07048134f9b88ba04747cd84709e9f06dc7a750a78b7617ca852c1250519428e1e386fd8dfa1ca284ac1d9044a0a5235cc1230d71424e0758244a00711b480185f08d73118418085a1044e09ec35c860e937f029c05289bea10f100420a50058c5e401283fc337066a10da829c01b02251bee08e90530df51c063438700a0b3054c0d74685828216f4342817aa06319dc33f46898d1205e2237c44f08dd3f2e0d1843a9f4b19c434f4f2380623d544fdc09713ef198437349f388823f8a4f7d059063927a67c6807293c3400c23649598cee1dfe369831c838b0d5c1e941198efe25640e28119043a27844f789f721463e940c2909313d127be4fd89f70efe08744f08959038a421c851495992b21dfc10e89e113de27a44fb844d214527be4ac877f13de27dc0db8119043a27847e590a302ea05cc1df85ff082634124f7c9fb12b21dfc08c89f7089e3ad417989ee91ff1c2c393488d86ae0f5a3bfc1190efe223484a89e9206227844fb863d030a41fc08c89f713c23e9421f819f13e623fc1668f230572102c69683af1cf9428e31e907ea12b0614849c5ff08260efa4ecc7130e4922364fd89f720622784318888d037e27643bf50818c72424a818c77f2062426c4fd5031843e08543bf909513ed3dce0dc89f980d6031a4d3c29f02f61a0c36b477f8efe27a44fb888d12b2024c4d389e10366))) (q (ReplayFast.packedGroup 6 0x29c81345e189ee137c0068481075e00c400384a31eaa1b74381842507ea0fec08f807d0dc61d1437386610ca63fbc2bd85e108ca2a1c49e844f0566418c03580948ca7001c2d58481084a0fec06989f7033e069c32981831f6d194e134826f173100362038007180a308460684a10aaa2ecc00684ed18350036212832d0d621bd432987070d1a00341fd4bb388ce12ec25c8b8f96b63f946004b6988ce2dc47f28c3a8c9703ac12544df89be101c62c44df89ee31040038c6d16d2103c60783a509423d5437187450dbe192c2aa84df09ba43ec63544df800e2cfc25084670b02093c26f8537171e2b340f881f316ca2f447f282cd043a0ef41f58376971f0dcc6264b698062103c6074b3f88ce12ec25c8b0b96ca3f946154aa388ce3f945b2836300862b3227bc41116762cc427b8b4293ef10945eb44f780fa0ea4003849f09da27dc59b8409165a00c47aa86dd0dce1b84798866109ed27de276832d0d623cc436e8779081a2cb2349c56501d609b4125443b80fa10ea313c1750135001e3498c1516160ca4003877918e5001e0038c67167e1b9c3308627171d001e20880068e2b1b9c330809a8c4f1c545858693182a00c4313493ba1d227dc1a147198ec21cca38ac693221a3052361c555127e3d0a003c693182a44340038c150d270da46274007800e00c458540078d86001c07c83ed067210520efc1bd0c6a11b4024cfd90b65001e63b86c30aaa12a47aa86e30e8a001c38a8582800f1c6463b86c30aaa2fbc2548f550dc61c7436e87030d261ba419491251546187c30b845b056e15e46338427171e001c22c81b1009217dc53f4049839e04742cd83f1026e19d43848655084201fc0248644800f449486891250c6a06f4551845b08ce0fe400380df026e19d433d86550ece16cc2cc859d06a630c47f28b690406077a38ccc770d8615542548f550dc61d142bd87159276319a361cbef18ee12a47aa86e30e8a1b7435586e7224a2a8c22d846518b60cdc19f8bb3224e011e2ab867309520ca412d871701b2160c2c081b1028643cc11a8233089210ac176811b0e2a1c6435a86c30d0e42e4023907097df31dc2548f550dc61d1437386730dba1aac1949125154611945f78c5b066e0cfc5d981d10aae319c2038b3f04b61c5c06c85810362058c1198123089e160a091c45b08ca119c53d8a7302464304056867f8e1619fa5f7cbef18cd3ff608e81bd0c5e3ff42364bef97de31da894c2bf1e752fbe2548f550aaa1b8c3a28bef1276160a5f7c4a91eaa1b74381855507f6036c89283f50dc62fbc49d871d0e8a12a422990d10af51bce1d184ed0e0a1c1c37986e3070600041a1405580aa3e4a327c64f0dc52fbe12f8beea24f101c59f5111892a1002621cc430dcd10662b2824a882f00bc06d832f22221de21e1c419082e0f141e18f82815b02ac0568644a24b319c891cfe708ca23540cf81a7030544862329100a23f00641ce511d895e3e4288dc3af1ea93f9e30f86170bf924fe7f38582927717ac5f748d591aa446c49d844f127d446e22184491289295e2328a570882296a88cc61f0c2e445e2c785faa22b0a4c1235113a20e11b2888cfa30209443e06d85551f09443658583b118e5442e31e90a183864282810c63b0a2e06fc810831ca21318e48009107a01e150a882c63b062d408681086d4a20703ac7db4c038aae03641a086dd0dce1b8c35586731805440619b833ea1ff087416645f58c5e17d22e9c5d302b20b8287ec2f305da243a836c6310b7641b287dc4ed1563129c55850f38aba16f411a50b787c20f5a46ac8d5216e235a7b2c63f1ec93e567ca82348d6301f41d486b09e5708d47958b66a1db188c2a850eb87f2001c1a950df8b8e10d2849c07d0756025a1c0c07d09da0e027d3c4b9008a0d427a5c263154a05bc3ad86711e853ce613f81e887030eac1c04c5f84fe0922621c673021130de1d88f548b1b16342fc4c2d810e0b82608c15505b5300e3a28bfd846a1c5c176858297f3287c2d749a7836a269a5ebc0e50abe0fea5e6c6eb0e692f1e1d184ed0a1d2f0e0048234943f1b643b446b3943e288c221896c8d1f08d4359868e8d8b1aac3624bb983760c725acc63706392d361d68342808f073403f8047001d2d1606c803302123e541194b038c8a19b257ec7550af92b668708b45161a2e8c5ac8b4d15e62b641278afd00662bbc552875b0ce23d0c0b98b02975704c47e24abf86120c2c55f4ba784ca43825d1c309061609a48494b59968a12a45794b4586120c2c5898abf8aca09ac1234ab19eaa3d342854aa58aaa3d2a4ffc5ab0b0113de39e84f68e5b13bc3c046b1884a0e0a313c17121d113de1c1843b8136112479c43f389de2e32161d0e70d3e197c8744083a1da020c313861905860f942a842c38586437c041830d060e088c1f380d084570c2c18382ca83d70b445bf408385863e9c87582c3154a08ac87d90df03d60c2c18681e303ca3fc4879803d0032121c24784b301062afc55a8ab11f2243f45548ad300662e9a041c30d0616079424781e300323fc412784b3090e00f48798aa521f607ac0418bfd177a2e745bf832b1f2243f40e88b2b183a2f6c06c855705a20fcc11a8c0313fe1ac2041c30d0616079424781e3003212cc248801b007a43cc7f88aa5045643ec0f5802d01061cb45d384f70abe) (q (ReplayFast.packedGroup 6 0x99c124801b03d109f601983410dba1c0c35580d91f8a08cc094827d0d6e1014386812f08420fe2378c27704fe2e9406c82328b7f179401985be8d6700cc1a086dd0d56036411990b91f891a4e2338a9f1fca2a622dfc47308f616fa2f2c4d1085116fe26b8fee8b532f847f28b568b2f2e947f28b4e825f119c5b18fe5184d04ae25d84b909ee04ac0f985a6825712ec25c84f708e611ec2cb843b0b7e04ac5b485ab06de3fbc5d9412b8b5212e42cb843b097613dc2068bb3224212e41b38c270b7e036c54f84b708e611ec23e847f08b60d047e286dd0dce04bc09587030ce60fec1fc810b0842050c3878687015a09ac2f0c46713da110c59f45db895e09ac81545bf80660dbc5d945a9897612e427b84b3035618941488597087616a45ae85bf00563efc56245bf897612e427b8597087616a45ae81ab0c4a0a442598fbf0b2e10ec25c84bb09ee16a45d280d90b4e04c425c84bb08e611ec5d58109176619c4206875b13fe2da22d4c4bb08e6119c7f28367169e2ab41ae80d902623f145d945a788ce2b147f28aac8b2f13442c0c0f9085113de2338bc51fca2d4a064c1c1019113c60e7849f21e110a630f86170bfa00342148b07162217b4578446998f631b42f68bfa885309cc00680390c3e067c0d38465160e0b84572818315e21acc1688ae901d703ac134824b0916075a1bec2af026e405418c432d865a2682139c00d15b90396072855f0d1d00360068b1d06fa001c59d83b309de10ec24f8273168e103459680311a9e17b45944273876613bc0e784d30bce2cb42018b37065e10a2006c37d001a103c003849f04e611a45c58b830652101c5c487790dc61d1427b855509e113de7cb8b9489eb2e147f28b4a89e3179c2bd4469881e001c203846909e2104461044f1800e103c203846909ea127c2788553082231842af8647176e0b3c0758269049513d600384bb097210445b444f1865213bc0e784de88d313bc0e7849f08d20ca42698b3f18b2155426fcfcd0ef111a627781cf093e30345d98469181d09ce2078007093e101c2088273170630345d98c0f1842073c2778469865e0ecc2f384298aaa3d6a139c49f06f200c41d88f550dce1b84330873d04e62e2c5ca85ab16f209bc23284670f02139c1ce8075003e026c0ae8fb684e70ec401884df04e613bc03d83b10062127c22d846508ce353c2148f550bca176c2cb86dd0dce1b8479786610e7a2d9c0fd90e9045a142c1808449089e029429c8a7320d24232139cc6d04e611a226fc3b10062101c2698c590aaa10a2269c3290e5a3d343bc446989de127c6a784290bae154c7d5442989de073c24f83291eaa1b7437086910e7a134c28543b985a21aca1bec00716860df425184a108d2306a1bec007001a2d0c2038c5d17220ee4232846708520e5427384df183600c45b981cf06f910a65a18429006213c2214c39f000e00345a184291eaa13c660d84df98d62e4430f8617033e069c2328f97007631ec2fb826905c22fdc0c18bb509070b442f586b288d3104c63d44298dc61d145a1840718ba11a42148f9718f615542c04429882231ec21485ab04de2f52234cb43049e10a47cb8c7a88531b741cf840718ba0cbc5c881cf0772119423385550d22139c1ce801f0dce198401c90e902ba044a1e2c24f03ad0ee623384bb097202521bfc01f02250df61978f2f0d2235042af8555059e2ed43498c7a86931b9c330822c865b2a2c2218a90831b1c547aa416d85a23caa04acc351fca2db2025c1c30c7a0c747b88fe2801b001c23384f7001a2cc404a804b165e3f941b38b1b03e22aaa025cb4716762cb4250803122361b7479883a900fa067c0d3817f00960e0c27a84f1090612041bf843b0dd20cb41e28b35031a05b41a9804506e62aaa0b6c4a10062446c36e834902da19120c6c3ed082905b608f84a10062446c371871d0e8a2a5c22d8465166e0cdc19f8b1f01c205b42cd818c82db107c387870b0d0e1ccc0b6846908a9012e21d84a10062446c37187450dba1ba41968a9708b611942128429166e0cdc19f8b1f03a2155c1dc85a70b521a44278837d0e6a1c3426f841d083e012c1a844df88ce29bc22189868877119c25d84b916363f9459743b98aae06362bd80e38bd62ca204ac3691669003620784df09ee001c203800d0652128c01883af012a038c61f8c450aaa3d5436e818d0d22073c5c3418d88ce12ec25c8b5f1fca308a071c3af0062001c2518329080e01f40c680e30ee61b7437386e11e62198439e8383087631720c6c3af00621ac43788f5481c7101c5658373189102562038095187e13b462e40df8cea04ea04ac48109be13dc00683af0062001c251845b1eaa1b7437386e90e0619842f08aa1188a1bd4563818d07f6002406f80e30772146c04a85bf017e025a2dfc701078d02561d7803102da030404a43b988ca119c5298fa7077106361d7803109463d5436e86e908ce06347d38c231fca07c45af418d8b7e2a841d7803109463d5436e87030dd2120c194845b031a1c1c1f880ad17a11c1e3838a590773308c1af83b897a3146c550845b077a299c2d385a917a21cd20c6c51b0b7e0ebc01884a31eaa1b8c3a28481088215ec2d385a90e621cd43918bd1031a11c237ac5e10de92f4637f83c68e0f120423c90ea8deb0dcc61e45e189ee13b42f08c7a8ca7) (ReplayFast.packedGroup 6 0x27de0e189f694a7039c08949ff9fc63dc42cb49f78c7a40dc2cb49ed81de1002024c04908e102762ce85b281330274000809893a73f642384987874a34f2446cb0302151efe08e90628ef3155c06c82348ee703640b6424d8036093238ac3291e29039619780e48e1f098456f470d837a3e6a383c4f913a51c062538d4e862b06fc18a462780f6189a37ac26315491bc62528f4a8dd7110480246a38a321a8a36dc1b7218511be175846e88ff06dc23f46c389463fe235bc3091ec91a4e018911a8cff129c5e3464d860a1baa2f2c0af211d0b1e13782c68bc314a485b45db85da432a2dfc1b5208916a619487788b4f0ca43b945978c7a1b6a2bdc3e1111915be25c84bb1bed156e251875883f701ec27781fa89ef130c262862884f7167413d4439829e10e20bfc1a1033205fa18ac3151f0e1daa27ac569049512de0dd813688ff110c236447d8f7e126a23dc71b0e0911ce23983ad07463aba239cea5074e3a8221dc52b09350f2605385170791109e2329058874310fc800435d838e3e0219fc517221109fe0db817884fb06d484142338c6a42ca0f4c72f0db23dba0b6c557046504be31a81bd0c9a4302096c4411261048e06d80d9175902562b28592801b003420280810c3e067c0d384d108523e5c2068c0d01b604b456181f3178209c4097817d15ee2e8416f8bdf02de095c5c182d112a500360918095001905a67d1810a812b07cc25184d1085200cc06d83410dba1b9c3558673012a05a487285db049e2e6c5a88ae882d32af4553825d16a1025606d855f04a63f141538232801b1344006841104e600cc04a84a306821b9c33086730dba048c040832b025e1aac02a816917362fdc5be855f09e105a606d803302d2157c12b823502160b440b78ae482d300cc5748bb516ea05bc1d890e8801b048c251861f034e1344576800d005e036c1a086e70ce612bc5dd816f0216093c12b81d7173200542b282e10495048e251840501021344580800d005e0d0436e8f2f02d22f3c202827102462eb462e8be921ce2e220b4c4d1001a00bc25183410dce19cc0f98acb21ca176c1278be9175a05bc7b44145895e09c40eb412f84ce048e30f81a70aca09fc170824681031344040800d15c102065b2809502d22d6c268812f09460d0437386610dba1c0c798812316c6051454c846508ce05b40408b5f072e01d45b68ae107663d22040c45b08ca119c21283a107ee29741fd8a530902156c1c1892914c202040de8635078505b60b48b5b09a204bc25183410dce19841cf8ae102e243a45a5416986d22d82091c12308062d6a091c09506561344251812f06821b8c3a286e70ce61b743558465066e0cfc5a781d107da051454c845b080a2d945b8825b0aae048a0a2c46501b603645b19101169d04be0198428825b176c8728bdf1742093c2af8b8315ee05b460d40fd9f021d8a04ac0fd093e025207ec1450b4e1344214802b08ce03f40968b69080604bc0b48fe516ca058c13e416998562f840b1c26303d104b620680fd88ce03f47f2835f16c103f61ae8329028a169c3b986e30e8a1b9c36e84d1085200ac21d8c2b16d219cc355835d065204b407c869308b6119420a833707da0cfc07e842703a2096c091c7171fde3f142c1823302c605a4023844f024510ee5ae835d065205142d387730dce19cc36e84d1085200ac02a84af080a04bc615843b026213dc13881d7002611cc164827f084d11ce381846508ce07442af89f70d22308c273839c887704b4082817304f90256233809486bb119c5c7412d81b60364096812f0ade109a13ec4670b5105161b38373184904b623280d301b6100409740fd88ca15542ab812f067e109a055c27121c9015626884b3097612e407e85a700aa10a425d84b901fa169c055824f096640ac872848b16d2098412d84f7084e2d74095c27f0492006c79c40fd89a210a425c84bb04fa2da40958bb3005a02ac239847b04b60d0436e86e70dc61c0c3398745084e448409780fd01b604141fd84d70af6112459f40fd897612e413e8b690156096c2139121025e04ac5d9802d08e60d0436e870308f603f41fd812d097212ec0958bb304fa2da4055826301fa0d74349812908b612dc23d802d08e60d0436e870304b6109c890812f07f21084387868708fa11fc0a280650c89109e233859686bb00b423983410dba11f423f803f0c8a01fc5be427d897212ec0958bb3005a1a4c25b847308f611f423f845b08ce104421d840506822cfc09786dd01b61c0c1fc83fb084e09f4096812908421c3c343803f0c8a01fc27a427d897612e4202812f167e11ec208843b01b604ac5d9802d08e60d0436e870307f61b9c33981050886135c4a1412b89a209f41ae84b9097604ac2068b68825702ac25c826317c102ae25c84bb09a202ac5d9836f0b4e04ac13ec40f04e504ae01584b9097602ac5d98403025e12ec25c80ab17660d745f0812b16d211cc59f81e982e617ac361412b815610345d940ab8bca00cc25c84bb02560a5c34984b708e611ec23e847f0966116c23385bf16d20d0436e86e70e0619cc0f48fe51f260d9c01e85a704fa2d3c8908267025e036c1fd83f91f8a042c3228143023a108409685e1015619fa0f4c5e5006611cc09584b9097616fc5b483410dba1aac14b84b708f612cc5ae86f11f7e169c13e8ba50aca)))) (q (q (ReplayFast.packedGroup 6 0x1c02a84a306520d0455186dd009a00346368c59171613c4635404d873e0da4607846508ce013403a839718820e945834aa3989a2c2c1b98acc809b0da46078371085200cc5d78329039a1914551804d18552c2e6268369181e0dc400384a3085200cc7aa86dd175e0ca45858b8b160e3fb60e7807b0c893f7e127803a93f727ec3ac4b0b88ce010c0228b0a975f036c06c8bae98b3155c2aa8baf975e448462c4fcb8aaa0fea7dfc1c703013e6e22781b720053dc67a58f7118611a2e052868a9f0f055c7c34b758be241ac5ba4f93852e3e027c3c153004910f62e3843c9f0b0f441e9861d1f95173e0ac90548b97172c2e7849a8d2712a43494b6b842e016a38ac8ff0dd21c5223dcaff080e2b6a1fac45f08c21554229847b07e9114e22f845d0bce114a47fc46308c22daa22ac17108a90fde22f846101b60fda34bc6e913a115ae57088ff084114262f484a50a110436057810c813b076c04e81f70d2e1da22b3c1b900d644a22b1c56b0ace18a22b0c5630ac218a27b5c0af201909fe179827e9ed318f418e495992b204da7b0c1bf1ec13d960df806b1ec340b40634ae9823a2ba27a5c63921893d2631990c50e4e1ca43b0874d0b5a1ae6305854285330a6435c44579e8e380422b4f4189521c5c2ab893e92770ec449d4f15a0fa0a52086c52121aa04341064b1988c60c142908b1904193bde26e9020943f0aec50f4ed589c2138c2e14b738b1e17fa37fc637214110b607c8fde821b1bfc353400d801a001a083c10d0006041a1e3c37b0a2e18b428284450b7614f43a886cd0dfe10b40c883c69447288c5b94ed18c7218bc5274eb1950a2a4422489988deb129437a46f1805e1bc25c3c635170d1596135856496c718cc5b144cd84d2440a13dc2ab04f50ff62e583fc80b7133402d43c388c60f0a347c1d10d1d0ede1ed83b6822f046c08b4c3b98762b8273dceb11cf628ca758c2bb057e2462750ce911a5a0ec473e4e979e9a0cea1a4c3491ea939ee15c892e9c7b1a5433c4e3988a6380638d86e09bf3021c218815a82ab05541704df7895200cc7f685849bbf0aec4a14d4f899207922a0c63920221502679c16f05851d4e3a98c30991f08dc2934c7f991e07bc63f4ca59a9e33cc0f78ca49a9f07cc0f68e00898712b42614d419982309e6ef81f11ce91d4e3a98c26839307241924c778e8a1a72639c4c903cd319e264821103cd31862aa8f6a98bb15542c14a1f89ba287a62dc6392225313e02280431bf131160198f6a987f129c7e24c0d89de01ec84e809696bb30345ae4c3b8c72441a61ac6fd21a92d765b08b5c943f18dc50f831c84ff050c221827e986318ec18e4c278c761502612d00f0a7d308e31c9064982b070c31e9038883b166c20e4c0d96c206ec0da88d69447288c17382f312d1288e51182e5133930162dd8143089210aa600cf4f1e8241ba5fcc2e3144d2fbe5f782e705e625aa5f7c9a305ca289a5f4c63513a608ca453c865114d2f560e08bd48ef7114445642a385463b443bd83b3075e3b525f0c2eb14212f56049844d203d287e50f85b097a3287c54b470d82861c32288c11d0a2242ca448c1110309219e230859b1f052196432886705da22425e3c44f1db12f1628290d686370c6c8374bb385d20bac4bb4bad85e20bac50a4b878c6e2e1a5d5c0a7014a26f25d2c2f51445219617382f310c9161e0e184708a4b1d1c2f7413d8c3a161c09e8524809318d42cd8048971f2e3c5d288a5056e21425d2c2af056221725c7c119110e0af44254b4b846e2d2c16f4b8980f613bc7c24b878c56292a5c2c2e91429278622789e096fb08dc6084b799d3234c41d88e80844f089c5034b758c6e0c625b9c97114260bb45254b6d96da26145b8c2e712cd2db658182e51439185630e8615222d2da658189488dd714143754b6581660f4a5b1c6350c6e291a54cc63715312d860e181b7037a233a5afc2571c79207673c8d8f04b638e22c3c5871ec51fee3fd8f1702320af43d847fb8ff6207415b87b896870b8c17782f112d91d7e5a1875e96bb247c0d8897096af187430a85fc96a711442248a5c96a313e41cc45658aca3eaa5a7c011002602ea5a5c1a105210c6e18d90d693cb112c22089e4968b110c0a18ed88db7113c80e86da96871bfc36b49878922125429a464d82821932362c6c505f1180e148828f024e079a2dac2bd215a15e45fc452f8c5614ba298c0f902ed14be0db82f5089e15e4298846c8987130c272443b8a5e10ea21cceb1130e3aa21fec3fd087116c62da86030b612cfe2cd85b28a631c9c39287610e8e16bc303853096773d8485a4a9f823a2a7a4f0c9e121ad2cde86e85ae8ccb199409c4b318cd21b02597c63508e117d60d8862b089e27842fa4b2980d63bda58ecd570b56356a38cc5bb0e312c6e7b0813a9607113c17989fe960303e420a4aed846e3ef213dc11b04f52b9631a8ae495d3166c2104ae5837a40d2570c63908e12b7e2ce82ab0b652b2e81881368a23144409d4ac79cf634cc69483a31a552b162f685e91d2d2ab677c8d65074a3b9a389c1b50b1b0bcc3af418b8e261b4209ec61d0c2a163209cc13d031604e2237c62f08dd2a9e31b8a9e954b155c5a24aa1857e248254fc1bb20b5016e02d81e6953306ec18c8a1f0b652a5e31585790b5d2a2e2ce811b1f0529ce31a81bd08e1) (q (ReplayFast.packedGroup 6 0xfec3f0883505e6407a1fdc3fb0f52361c15e85ae87f70bcc2c6901f057a1f020b0c57107f60cdc19a84350c5e17d40de846d0e4e1d846d18337066a10d42b883fb0bea18bc0b0821d1f8636e40de846d0e4e19dc29487f50f260afc035813a8a530c140de846d0e4e1d842b88fc31b723b6404f80a5015e1e9c3cc82bf0b6214a426e87a49b7303e40948c7c8beb18bc3e087a90f5e11fc0db816f043a1ca483d878e818718bc2b885b70bea41fc3f184bd01861f043d487af08fe06dc179816f0e522054333821d20a21e3a061c5710b6e12f431781bd08da1c9c39487610cce368c179816f102a36e43fa821d1f9e1e9c05280c29b730afc1388d2e9b471f846c382bf0b5d361e2cd87da8beb18742db862f08ba0ccc19a813f03460f646c3844f0f521f843e787db0fb206f4182811d0b3617d26c3c1970c2216dc2b884bd1b0e20547f182f30e4e1ea43f087db0ec20af41194d8784e23e025e6c2db05ba065c379c6111f0117d62908bcc87f70cc419a8337097a16dc2dd85b9086a20d43ee87c10bea03ec7528eaf1d7a1bcc1fd4d779036039259cc14d1f7d206e07c818481cb22440724525a1ee20a225fc5250e49039620880e4897b3e6c80181bd0f5103963178333066a0cdc0728d9f1b3a2c946d18da5089e206c3d4907f086a06f409f81a30b6e18741ec87db07861f62072c62f0ae211741988333066a0cdc7c987e31b9236c46de8db91aee0b3c25e87a90fba06f42dd846d0e461c943a380e50bdd12f61998db9066a36f41988db1066e3724317857108ba06dc23687270e461c943b0874701ca17bc30385bb106a16bc15f87c081cb2ce412785dd09da129c1358d8703a2039425e84bf0e6135de19887e31b6218bc2b890450f661f5c40681bd028611fc3928ef30e8e35dc0bb8647206941163f18d7705a215946c34f938c5e0cd419b85cf20fe10d40cb86111f260bb417387a90fc21f6c40a811d037a166c7c08297166d3e4e31788110f661f5c405859b023a06f41798b371f26205281cc21d1029269e17989a6816702cc1ec503789ba3cd281ac5ef206716f42dd880ca0630bfc18287970fd940b628b85192043209461587ec8f7701ac3dd437b86f63d7a80fc5bb0c6217c280ec2ff060a1e5c3f24b43834e18a24edc21f10291ff65a189da8f2b0294057879518d61ff280ac4ed0746142a54ec237051e0a3430d8a9c93df06ec31b89ee8d2f1a5c36e501198561fd2807c4a70a163d343ac443d887a20ca806c3e706620efa635c333066a31aa21ec335066e10f2804c1c101893c9e3ba872b08d53076199833518392d960e08f2708d90f7e1ef8b64a00b0cc419a82a298d70f8c5b247e3903631ac3f14797842e1e5a7fac331066a0ef240ac331066a0ef415188149fdf18cc053851709ba40227c1c11d10551e6e39a859b0f353cae0cb8f809e273c4c41e863910813c4e3198635107531b60e383248f2f08543cb4c6b907e110c41b4c638c6613742b3481b90361124227883290371f7c22087dc9033024c4ec479784321e5a40bc11108291ee617690d68f2f1e5c3dc881b1856205c053881918b3070406386670e523d2a626c335066e437a620c093019130ae2998333066a02e41ec4c2587ca0dda3dcc79700d61ee2294c333066a14a41ec495981f2256260ec52907a1305e0a7907e84db3ef42e4826d0bf5180605c8600981f14142a04b4385e625524edc9551686276a605c2bf0576249218dc2ed06352f6e6318c6e978b0b9c86b442f885e10525e1c11b055642d25dec48921e90e4605a8390942f0bd450b42fd85fa355a5d7c16f01312e9e0198f54974700dc0394b9d8402016a5c5c2d1178607f21c8c3911e6d2dfe01983af02d305a47aa4b1b823a2c6c5744b3b857e047459d8ae892cb050c4b24b2f83822cba083cff5020d2cae2568f90960f0ec458383b31c9d2c2e04283cd072d2c1e1b483b31cb12bce17290328def143c37b86e493b30504176817a92cb06dc2218f9913b210aa4aac95516862ecc4b2495d85a2191a1e2c4ad07890ffe2aa80db12b9054e0a983ff086d1ae631986d30daa1d843a686b90b651a1e181811b0d0d2a862bb85010bdd2a760d082de934f18c40a18449134d27f61af83d8935707b40f885b2935318b45e24953984a40024a6c2bb1edd1eee0ed80a50a321dac82e80c68d5f146434ec639220e3d2a188c3111ab50ace15982bf02310c4e3dd802486233b7c1d88f0685fb3b6c1d88f02858f129c25184a91e2508c615d8aa0845f251c15c8a4c840b0ae44a541eb891e1224272419d84720a320bec14902f903d607a8b9d129a2a74041830905fa0c2c183819d177a09e457981eb17b6305c5bf89fd04a2439c1888313040a080c34e86af045e08c407080dd0aba15647c1419d81ea2e741638b2b01b206741278271183a155c07a8b9d03d6305c5bf8f2b15e506761638b2b01ea2e74184819d034a07ac5ed817d15e6095c0b78952929b26a44a68ba7173925364d48bdb058e2cac184819d034a0c340f5894d15e526a64d480f5173a07ae0f58bda81eb2b6460b80f517b526a65de830906160c3418389a9054226aa566c02f02de026a07ac309061603d455f8ba3181630743788b2a95470bb4508494d82fa05bc4a64075837606fc42c405589de143a026cc4d06d2303c1b884290066) (ReplayFast.packedGroup 6 0x305c20a80f90a4a43dc220846d1dda3b9439386770ec204e42d886970b4d063e0118331002e0cdc0fc408f80c21264246859300460cc400b833703f207a4193821b04fe20541a5862b00c2045c1828c1707ba14641bd818f011e20cc38c8a9687bb087c41d437b84fe20540f4821b069615e43158061022e1264246859306620cdc20a80f9011e3e0c59b434b8fc2071c10f8841107a06f41a582eb1aa220421a5cc17106a0cc419a86eb077a208a13fc21b00c207a408b8499091a164c178827f06f61f8213fd0ad0da61d843188579216609fa10dc331093212340308593066e005c011821a864f07a41938f170f2e1ebc15b87f4864f07a424c848d00c2164c19387cb0fea0d2c3cb437b982e20d441e844113fd0c9e0f48499091a01842c9862b0af20c9c178837b0b3642cc2da87690db2165c3e1437b8932123424b849308fa09fe17885790c560cc419a83370b6a09fc0dd86071b0e2dd460b841501f2149422283bd103d0c9e2bc862b06620cdc3cb87af0fda1fa40de8b0121ed07a603087b103d21e5c3f281170f620dec08c862b0f12407440181bd0ffe04743ca83dd100211045a2846d0e4e1cac33b870b0ec20c9a1eed01d066a0cdc2e78c170ff21f4c0a08bc686f70cd419b85bd0b761fe42e7880083d3018408c82bd100607a41bd432788ba18ac193859b023a08cc7fe90c1167e1cd485a85770ae6146a1bdcfe308822c0c4008c170fa50d2e85686d70e5609fc3f08c17107a27cc41a427f80460cc400b8337043705740fcc113082905ee24c848d092e124c2cd847c822f0acc3e582b50f61030e19b841480c3030c030883d022e20ec4ed87c304421f7c0bd883f0c561e7c0458f6482f70a5c15e88150c860d7208bc53700c2030c3ef8111107640b441f883d0c5640c43e18331066e305c20a88330ae220ac08b85bb0b361ccc30787610d5216bc14b82bd05561e5c40a88090fda3efc1ae81a10346184c78e8293104a07647b541218f4e209c0529010822f118422f88288187018441f8061200a1f0c41e882102421e7c08b87ed02f620940578521018505ee199833507bd045e090879f0c5606c47c1878d064e0cd419b8c2b0f2e209417982bd022e118c36986d70d9e1b4433b86830d9a1d1c25b80fb01fe086c41d902d01860644056865902f620cc2e7880f011e43620bdc4491ebe429c849817a82433e0c19883330116030c305902d1076048441285210fda1e5c17982bd15322a9c268805f184904861ee8c1c822f0af438940c38c5606c47c19031066a0cdc061883320fe10d409f85b710ce20aa061c62b03623e0c818845f0b76050c0ca8735011f166c415408b814e0294810406181160fec2c680c300c2023c3cb8815089e18bc0db846d0e461aec0ae845d049e0c9c09088350f161fac182827f01f203fc1a59033101a0bb42ed906f028212f42ab81f9022e195410e80a50f390d2e227862f036e11b439387610d6a19dc1a5880721722f0c0f88ade86970b0411b827484ff113c15f8ffd105105de1768fdc8243113c31781b708da1c947798331066a0cdc2e7841520fe10d407c813f032e18440bc82ed10163e0414b8ffc811f113c31781b708da1c947798331066a0cdc58182bd106a173c408842d0829018619883371602113c31781b708da1c94779827f0f2e205403087f5043a1e9c83b821f10810186317844f028606dc23687251de609fc3cb85bb102a04840bb808f0e461c447af807d08561d1c393870b0cee0c9c10f834b023a2ba41f783f1026a018405f8ed9060a18343c387ef221215043288aa1097213b4346434b905a41dc3f441218242087410f87a4824318bc236872b08ba08743c983050a321e6a045c3fb0b1a113c31781b708da1c9477987230e22030c12787cb06f60d2c3e085bb02863d7c045842b0f1e048413f903882431f2c09082f32071048631781b70db600bc03e812086970cc419a83370b9e1ecc20a82ed028203e40bc408b889e18bc0db846d0e4a3bcc3918711049e16ec0a18f5f085614c4047808b024209fc3cb88150f5e41dc10f87c882431e14227862f036e11b4392874702ba0c9c06d816f021212f42f98f2d0cda19bc2b984ed0e061a44322873d07f21664090834b0ad63d5a298c44f0c5e06dc23687251de6050c211815d217605dc17987970bea20521bdc44f0c5e06dc23687251de60cc419a833706f61e3c40c80930f66173c3e081430a6210521bdc37b18d61ef21bdc44f0c5e06dc23687250e8e3bcc39187110df20cd419b837b0f82173c3d982ed13b21ee44d483ab0f92435410d87ae8b1b030c19883370b1a205c3d4458d81860cc419b858d102e1f822c6c58d0fb719dc3938a728b1b030c1988337057e205c2c6451b805612d406d8f430cda1ba4381869107f2146c7d38ae88b1b06f419883370fb60474294cb01026d0fee3e680e5108a06f40618331066e105407c8a730e4e19dc0b0c2bf026d039608e88308187030c42287cd0ae205843b382bf01c905863958a7281cb08cc41840c38ae218bc6bb80c30f2e03940b087a91b0e0af42d787670e56161a0b0c335066e0bcc581844f097a0af42db85bb086a1f02072c335066e1f84179844f097a16dc2dd84351069030e0728d770c5e15c419a8337018610d43f18161102a2d847f187270e4a1cbc3b087470db2))) (q (ReplayFast.packedGroup 6 0x299410c89b88b6f187c0d382de854b15dc53381ab0c4a0a5c1528291140d16d60cf81a722323fec2cb4227852a089a2d8c8b3088222aa2d7ca2d088228d22ccc11d219d04b609689288b2f15dc232858d14d22974224897e8b1b161c4c2844112f9161e221844f14c514962bb84650a4a27aa2bbc5770b0e0ecc1b48afa8b0f15dc1b48c528aef15dc60d83b315ed15de1d683af1621048687e88cd05ce233a047c2c102422d2c1488611011d14c60098f7c8a5f155c25285e909de160c3aa8f2f0d562e2a1ffc26102620ffa296c4a9075a179c32783428a5312ac04a452593ca279c22289f08a3718e42a1449b8892126a283c44b1f3112f63209116896f02dc012449b8286401c0c58712893307047ea4497812a0fe483944938dda0d42246c44b181d11f61588bd121b5005e00b85ca88d7005c7c3417d802e05f20a4c017029110f600b90568877005c76a413d802e04f2216c017087510ae00b90bc87f7005c29643f9802e170a1f8c0171e49009600b802487df005c24d43df8bce14321eec4810f010c5629083148787137435c406d894e01b21c8c0d90aae1a3a0d2c1a516850c9e0db832686fb18c45e2437b861e1ff21a5c1c31ee10cde31e858680eb070c03a419d824a067219ac63d1da10cce2958390808f117c023433186062a2a193c62f13c10c4e1718bb2856f129c283427f960e347213dc4430e7109b60e082338c7241dc7a5421b838e42420fcc4dd0a8507a61a283bc832f05045ea418f8352084a0bdc44d1fb50586147828d0c26023a0a3c6371ec104fe0d885db089e1b0439590788243186c3098f2b05bd045e1788984822717a427780fb805a1c02072c2ed13c5030e69b8eb502e23682059c4a90681023e0cc8f80811741743b5406185e63f6a011c1bb1861005e00b883d00463c4c04589da8047005c3e580230f4e06e4238801700461e9c03087290cce3fd4411808f0126426c3f0408f802e008c3d3808b0f2e1fd405287cb03720312045c01700461e9c3e58061189a20d417f80b3011620f431e80c3104e029c826808e8187005c41e863d0f96008c3d381b918561fd4238801700461e9c41e863d00c202cc04585c9061e1f2c0dc872f20ee1b644208f6f1ec6163c3fd40b3802e20f401180170186048405940c3802e008c3d380a7107a02ce17f830f002e1f2c0308c4d106a18f44fb87fb0226023e417870d0fc1008e00b80231079022e187801700c220447e482e302260462011c21d102a18f42c3872f0db21db47b7402185761bfa00bc0171fea401440f401d89461b0c25c8fcc802f01846268023003a008400b8333066a03940bd808b0f621f043d480c30df21f0c0478615201a0c4c07d80b30f7903ee2f282170f5d023e3d4878f011e008c00e80210662005c19a8093077a0c4a047c78f189a1f043d4808f0e5e1b643948667036e25343cb90510f5d030e0308c4d0f821c8c3e1808f8c6a11fa045c17b00c231341988337023a045c2c7808b0fba06c40478675082a03e40b0408f80c231340bd808b0fba039438490c1189a20cc2eb82bf0c6a06c408e90cd17d2012407d8fcb09421c0c3aa8c5c8117018408b817b0186051c09f808f0b1e04741988337011619d458081348117023c08e84610fbe40c43cf81430116195209fc14700c204fc81c811d13dd051e0618061028e19dc369818f027e40e431b8bb8828f030c0a3818f80d61e7a0a3c061022e163c08e8331066e04fc81c8b01096d030e03081170b1e04741988337037a030c3ed8529027f0a5c15e81c91029030e08b817b00c206f431a858f023a11841998335018603e4539812f219a1c9c391813f052e0af433b870b0e22050c2218a030f2e205409a8ae90c820c940cb819b0bf609b42db861d0e720f640a38b45078602fc3cc414786020c143f340c38b1e0cc4061413f8e4e1ad43918791031e04fc32a80a7014a1f6461587ce827f04fc0a387d71f7a2bb4112827b0fa9063e17f83050f2e1f3a08bc0e51006045c0c7417b81ca018408987b102f601840898803031f047419883370c6a06f45f490cd0ae22c02089c331066e163c40b40e59fea0184127811302f603943e18635189a1f04011801d0042005c189843f08d61c9c3b082330ae217fa0bdc29718da1fea089c0e500c2093c0118331002e0cdc08987a9082a15c43e18c4d0f82093c31a847f0e4e1d8408b823281cb047415b859b01ca205431b81bb02f61dfc15b86770ec204dc13185ae82f706ec31b82b706620cdc18c837d0da603e43b0817b0b5d0396072818521320182072c061043a039408087910fbe18d408e82b700d6418a072c21d011e093c00b80230226047415b846106620cdc09b867b0ece0394119817b8ae21052072c21d011e1f7c818879f01162b2c09f81430879023e0d881b90f21018624c848d00c2164c047884502f620143e6830f0f2e008c1988017066e105407c8113038e087c60b8837056e03940c78675026e06f441f418f8fee210c28c863308be063c18287310b823544409418f8b3620c20bdc08f00c2201442287cd056e039424c848d0b260cc419b88150c6e06ec4ac8414811f07a40308117011e1f2c3e1817b152e1d9c395862b0a5e1ea460b87c1088211aa047c06103d2045c24c848d0b260cc41998337043609fc40a834b0c5615e404781bd031e) (q (ReplayFast.packedGroup 6 0xcb6196844f0882264a0c3c3090302061c1f444fd8c3613f42954387870e3cda2bbc2731f5515b602b81e28ad30a1c0c043e98b9a0fba0e5c3e90395158e0de88508ac334cc69583a71a5d14ae2d285a307dd14962ce890489ef13ec0c044f581de105225ec93f0215125e58e8d2c803b155c00e443587b20faa0b1c02b02c5005e00b8434890717b42f58f0688cf093c12444658d921972214c1a704910e760e681cf1bad0d762078274867b13bc37b431988d60e2c0444317871610da092c151004903de61a8f4e811f049407b4059846e023a02bc05900ae04b216fc1a31f123c7c29583d6857b12a47fc42b184b61dca155c7171f4602ca003c00713d10a960038a52853b001c27a4279800e158a139c0070ac1089e00384f6835f001c7d441ab800e1ada0d3c0070ad103be00380ee833f001c7c64187800e061a073c00701cd06060038628825b001c0d74097800e158c4f640038012000c04b4123932e1632083c2bd221503f624584e481c712a40914081a09208647eb404d8bd21c02006c00d03ad011e0089052801b00440f34007809a001c0718580800f003489180e304e6011c0988007006607bc083400da246038c0068483080609cc023813101fa2b0a006c0e3008e001c0f7800c808f04b425e8597224604b41cf80e304e6001c0c084bd17820d7437187450dba1aac3738033153611942338ab703e201ac040800d1fca120c5ec837707da44841f38b99008e096c3b988bd15ca22ea091c25b1fd1041e07184290b020ce40c0812d001a431c07e8107156d03f61b9856c81c712f40718123030203f45e041238246038c07ec1810356185c0cf86251f6209a414880fc8247048c1278fb101c5048e071841103022f642548407179e04b41cf8375156e1d64371874518ba17ac5dd40e386ea089c0c08123082a4484096839f034e09e45918b47163e12a42ab82551eaa1b8c3a280e30b0509e60c0810706e22f2a083d121020e09841298bb6820f4484096839f08ca09e406980d908022acc5db8553026212a47a381070dc605743a28b6f11a909e6096839f053a0a94355827915ae31ec0988c3e854b04b41cf866d0dba04247a3813115ad0a76096839f15662edc09882b084f3155c3b984a91e8e0ac437182ab139d089e0d581810c4a048c20a912105222f045968c211742098406c8557044e09e45618131021219c43ad829c84f3155c06c8181178209848058b5b04f205b43558755053b1e0c60d4227834e09d480d41238246089c596802f15ed089e018803315b9069e0d38033005a2aaa0d3cb2d00562b0a091c12306e23022091c12d073e089c19e86e70ce6069c13583710dce19cc14e8b35080a048c084810b026205cc1ba8abc853b06045e541a78c2e067c0c08f81080a069c14e8319164614945dd42278302185c0cf824f1f02069c14e831916462eec12b8b98834f12ac0c081ab0c4a0a4414984c7092e3f5a0c0c181044e07640068271054906060968345077e15dc1b88273025a089c8639121068a0e7c30f8617033e069c2fd8181077a0b7c2da839d062e079c10a82cd049e16dc5d08b830a5e2f7a2dbc5e7006614b42408700877305c45bf439d88ca119c247849107720e722dac46508ce006400d9111073915de2bb83710b0115de1138577025a0d142338fe516560dda2d7c3450b2f0dcc1df457786e604b41a2856d877e04b22b2c033020d149609190f88a4300cc0858fa3067912f61a2812c8907431c096447d8aae14b2234c58309023d7222dc25b1e810b7e30b861f0bee0b7c63d43b9803e100219bc87310da110443743198c3e185c19b42278c3e06ac30b8625044e0c6413882c5052a0cde2fe8564863318940d583370b020c64232910104ca00ec20a435d89462e9a19bc62503560a941328319852a089c16542df8c3e069c16f846517ee2ed42418b90862f187c0d382df08ca2edc5fd846907722e52158cf470066310a113c12d044e0abe1a28298854b04b401d829986e20efa113c61f035618942328581044e0b0414a803b22023e742b28414844f160430f81a708ca0b2425e8fbf04e2099446a812d068a10a4096839f043a089c6108bb717f631ec58b8b95006605cc1614227844e2f7c578874f1735089e2f58173133a21cc4d18b2912c504de0e1859b08f904b67f382270aee067c0d384650b1a295c0c080f9025a06f408e8299026e19dc3938ae11f6a087c19b85ae853311942bb82270b1a04b42da85250c2e0a5c157835d0b5d089e2bb819f034e089c50c82990306165a14cc1a71f71089e2bb85b513ce119c52a8299115a299c11389b9042a08645178a65056a3bda113c57714b216d44f38299115a299c2cd846514ba1704180846714aa116c2908227043e28bc17181bf056218dc2b683188533119452e85c108ce295452c81ab0c4a088410b821d14ca26e45178517015e0b8c31d82ad0532441450386cf035a1aec10690951ed9089e05e82cf054a15dc2da89e708ca29742338a55035618941f58c49084a30f40868395072e076424a801f0496089c5d442a58aee119452e8a5908b644842db8a190b820a941808a2f042a087c4dc8a650a32299c17fc59b0c6640da152c577224216dc50c85b513ce296417f82a505c6299c2cd86370b861b3c18b45c388ca29742e0846714aa116c39885170a42) (ReplayFast.packedGroup 6 0x3c412442c1858200723b6c2bb11b50c5651789b9115a0c5452a45d18ba21db238bc71714760afc3e447eb9f4233841d98c868fd307bc0f98ca28fcf18d44e986350b5909563f38ab084a7094c13082551afd094e6d582531c951f9e019802d192d0ffe2d584a107fd0ade2f382b68fcb08ec3d247e3829e3e7a076c01b017603b23f0cac51d3a17ac74a47d799ea07bc65346178352074c30b47cf98aa17a45f247b395762b4c2f48ad08c3f0ec466f43438762187a15bc2b706851bae3758c828c3f00c455844fb89de2ac211ec0850735045e1108117043e187c2fd81d50f161f3c2a4835f047a39ec3d984fb0e72024c3eb423d8b1e3d8c11e87ca8faf1f5c2fd88910b9e04823e7c77d1cf51e2e1f283be8c3f045c30f85370f9e1adc3d3878b0fbf129c0188f530c7f3d347aa413d8c7e04f23eec1a90c2d1f363e687dd075e0ec474a47dd9a660eb469742b5856623e415a892e8fb734e43eccd351d520ecc75246538c6a194a3ebc763153a17ea303c25904c635f211ec61b099d045e11e811709c63e3c0c2423d9122045e10f81170fae39ec2a6877c82ab161c70a411782aa1f5c10f854b0a9a14dc11e8ea1022e181a0aac7d7043e0d9427184e10a96151c2a68537047a074c75086070d72061c30d81548faf15341df47d58366216214dc1c1036e211a123c29b048d0ade7a682b688771124543423d887617f20aac15505ba08f417080250342068c02e47d38432016a3e7ccc91bc607c474c47cd9d0639fc1d98d288f970fe47b147398f960ae439c47cb90a20aec42e47c98e2e246a399c04f057e04822dace911d1a0ecc6964121824216d449282e5122d181e3998e6e809f2fbc02742a18542181a3e1c2a91205187e5bc86b70c3e1bac1d881f11bc51f0629582928f7b14cc05c82128d6f1adc3d9cc7f03e607b468947b1854e28223d7c06b11591ea62a68ece8f4f187c74047a58a560a3a3cdc4a3094e3a623c5ce0f195207c46e946b79a62320c0f88d0a8b0b01ac0dc8fee8aff0aa448344778b0a11dc2bf45758aea1a422eac44911751546076824a85370acc15a829a89eb0ba417a8a26893710b41e8401d8f4a007218ecc31063a2d8c54743359d46385475c84ab1a6d02c65f08a3480a30b8c1788a1c803b0dbc00e404f8f3628541768a50803b02ac2ff8037009e0334166826f00de09941658367019602ac14b84f5019e0334065806f02fa0dd41108b7d066a0c640588115003a288c35c86b700a1007600e8eb8866b017c1df877d082a1ae41f685510936048c760405180be288c19a804b20c61e2a027c0371f8e01cc028804f05960b342ea82651e2a088c1ba83730be91e9618582ca8f3f287451a82e513091c365178a1905ce29a22a8ca67170e1c3209ec13d0aa11e76088817c829305240c14117822e27744ab82f313d504ce0de81331f31045e08b8a3505ea25ba08bc2ef022d1e663cc8d4502e6340a3cdcbef12e91e660ba816f1b6113f631184fc8f2f121c7f94247848e04623cac24b130e0a7237bc0331fed03b607686f68bef0a9c5074247857e1e52078c0f101da17dc12344f789ee0e6a14dc29b1215190e320864284e7261c13944f789f213da0c0cb5103011e5615488f48f272bac1d88bd28f233ad46aa816f1b810a8615c82a1121906063908180845f08c4117478f92860a9c5054205840a29423c6c8d916d2248224dc49b0f0d03f624880fc8f1704844924789885a0f5a17bc6cb05ed1e1e4c084dd130510f6295843c89371e1c26e8a6d1466126c530478794d628c424d8a5e8f0b1374458477f8e062f5a3b6c23705b914be12c852e8b0f0ec43b642ab80660aaa294c44d0b0d12ae018893a81d700e4075423f8b9a08fa18bc6330955055e0ab831684cf099c2944773805a27ea04ec2a901391db6277900e8ecf18cc80945d5859614c401b8fc70baa17ca39cc2bf11491cd605d812c8e67382c73b84ef085d1cbe51a844f12dd1cae1ca8397091e00640f3471985760ae4478471785760ae449945cb8b960ae415f8a488e1b29645178a9f12551c2631a8a508def03c409646b98d72288a11fc23f05b91bb684990971ead1bae66183b119911b6e1d58e868d732db435c46078c0e2492364cb850231039607289d486270c4c50b44f589ea0092361c1bd12310e961d28c89074632421d2c3b1074a338a35cca1112de0bb451a46b7a2161a5e225844d12ed12fe31784bf08d90c9e17683268d1f015c0f3467b89c60fba32ec5e919d506d60da831c8c87171c0c0450b9d7234dc1d88ea289f713ec66a81ed1bd513ee0f981ef1941007600e8eac885f129c74b850a84f3060413c842f09f51846308861d0aa118de7538629999607c46f346258012148230fcde103e2330a235c183030a00d40a4443788d610da30bc1a101120fc2306c62b0b3602be0578b188c0f0a9c50245fb856617ec15682b5124517ee08c82bf057623da2fbc309025917d630990ec8be70a4c14a8265059917960f88dd4803b0cac7518e151d6e368475d8f8b003a390a2eac3f105950076277801c87ff00ac1ff45cf857e0ae44ba44fb89f617522e5cddf123d17267658ea91b52038c72445c39bda335c0f88ec68b6f39dc69383b11cdd16d609088dc8b2f06e4437458d8a560a422c0c6330b6512ae31a862b15210fa625582730b25))))) (q (q (q (ReplayFast.packedGroup 6 0x1fee04d8e088fdb09bc6c68e4b1a4a05bc736824f094e2c1c6c686258c4a063232dce6d06ea39ac24f8e4b0cb639547048d25160e00c43f4c09b0dc216a232dc3751cd6127c725803b04de36346928e09160e00bc0b781a50bda399a04dc07b0d36196c39e8b6701360bb402a445b9a46116c68346078c0e2d7c6cc47d996e631b42fd456d894e0632062c0c5201207da02bc0570ad91f567008f54834b43a484b805481e30694078412b8916121c0954121844204823c5c4dd1e911e263948193204912f62ab80d909791de60c990268e4318e480b87668e1b0c1c18587628d8713bc0fe418d8062063235cc21d00391a5e34b8a2f037624aa34bc1c30d851a562c78fe08c9f096c3bc41878762061a314c40f0779186e20783768c1b0bd43f645f580fa01ec71443a5874a20722f9cfd90b01179627785248bc33c246ae83b31e1515ee67481f31e0515a63f48ced03da37fa2b1c2110ad1152612d8ec88a570b1c2958ee9094a3b9a295c49f09423baa1d1c52b1b6908fe074823e867b0e8c19e452b84c63baa292c4a50a1e3d347a3438b87160ef2271cf051c5a3c0c72d852f1d6d11ce7608cd303e237a2223c4a70ff510e62398438886b1794655442f8952193a1a1c3431a8e35941d68d5e86870d0c77383af1e1d0d0e1d983b11dc10cee533876714a908fe11f83ee862b0ecc4c242cb82e2116203ac0750ac507de03a81f703722282058c1b10fa9014602880b08243048414ac21f05990956277834283ef01d42b1891e839703cc20a41af8b3614920c3c8051a7506066ac8dc502de3ae209ece2500f63522090c12106e20efc132812109c62cac27087cb0a8e152c1b28371043e10d416582190a6e0a5c09e8181030e186c29582dd09ce1df412a88910d71061e27184e1061615ec39081ae830313f414a413d89c6138426882cb06160a5c0ec828703ce07dc2bd818700321a540c086d51d9e183418a80751ed104863c5826503aa3e4410f82cb04ee10d429b8297024217d43088377027a0b743e985f302fe072c35c85c3067618a42f0433b858e0cec21786dd09de1aac70e8e05056235c20e5c61105ba0b2c13b831105fa072c41381f10e1a379a0e5c1cb057a1b7435582b10f11048644881208397072c0f88822839735b41d88cf882432dcc14b821f07c204840e585490a9e09940ea8f9105960c2c21a8219049e1f642f08415088e1a5c35c81f119951f6614b82cb061614dc163833b0dc61b843a2873d082a111c34b86b903b2170c2178f53090238743c18e168d2f111c306910b0629178640f8ea6824309940ea8f91043e10d45b9821f039615242a782cb06160a5c090841507da111c3ec8a230e1a1a5c4138cf0824315242a7821f05960c2c14b84151a72111c090880d0e1a024c410882484ab3a8c12a8eb88af715ec2f080b9035241242f948039d6a3c0477f8e590a5e38aa34bd10b0896200a090c04f0242288c4068b8722161a5c794482799c232dc665852f1959209667b83ad19e1208641082ab104732741d68c9a904332f41d68cba903f3ba47288e230a5e3b9a40ecce119b60eac643480394a2290409789248ac707042b14429900610a240ccd6b04b6376a40bc25904c635a2402cc8503e234321abc01100360d5a306ca35145628a45088a33135e16f4306479188ba11842318a6e8bdf113c22688b2888b21bc434844b10e5078631585ee838b07842154123838a048c4bf899d088a2642092c2db182204923c4cddd197207c472d45b18b6222ec3c888ac8b631e242d84791888a2312397cda50e5e3b123c4c44b087e22fa386c12100d62032294c06b11f5111e2e982db0346025a18ac70d06290d561aa8788838b14a422340b7816e0712321c3070c850bfe23082fe89270cac249439184b60e4221dc3db06ae0e1a1fdc43b1336268c2208994831f08ec295829307f6063a1abc35710090dfe301817502e633fa0c1c01306fd052e0a58182887710ec22784431519030e06187908c07363c73981711a4d0a6e0de829a8b4712442d18602902b27ac4ee82e713ad204e8858a3290231c644da480f889a3102129c253103914f6319853c888f2d4c223480d914e219444c82e510e510d616082ca8113052c044437b87aa016c1bd40c39002030a1adc35b0869202e00a880998be124479c48078ba60e6a402c0b507ad200e1848244870f009405a8386888f29a42238a8880bb3c6c790805c900305cc0ba8d048a8318242a047c980d62cea16cc2d91b423aec12d8e4289eb13d44d182eb12d51cd63e482e9174910ee21d8a9285eb0bd4400472f84b639121e9c01303ad0f4634b872e86f70f4c1e880b718e5015e02b82850e690c4e03588ec85b30b646c182631cbd0b6612b82591b8d0a062e98c1107350696140828305b2069409640e581ca25541bd831281cb0dec07289549003261417589668c2f252c22788da879f0f3c1bb42f585ea0ba450e42958c2e0a5225bc3170c5e18e454a40b5816a12da3ffc9dd12de0ba450847f7861a1fda3ddc1b90f751fde18387f68ffb02cc25490a88ff701ec3b947f99246252c17988da8fef0344111432f86520cbc76b42d9825a0b642a847f582de357a3f7c4dd1ef1192e0c28d510c9503ce0798df88d170c1434547ed93d6255c17689d683b726b40ed8a008f932674175896881e3) (q (ReplayFast.packedGroup 6 0x3712001c27104de02bc12780030bd208d4169832f094a160c7f585a8865f09bc19742d384de0b4c197c271015e000c1328cfd0a5e33ea169c2d306d208d4138826f015e000c2f484a5049e0a5c2c1875b0eba1d5c32f871f0d961cf42f48dc101860ecc1ef809908b20d2c17d42d384de36bc13782d31b6609946c0823504e202bc00184a506be36b419584b91ae607442778fbb21cd0b4e13783711b5d08d6138826f015e000c2f484a504ca12042ab855519fa2c1c6c2850f0e8212c42d484031b0103862f484a509de015439d80dd9e5e1aac2ab8b8a8007000c1b9826f1b41000e1378003017f366c1b48da0800709bc6808d71192e00a413880af04ca35fc2ab824f0a5a000c169807b094a0ec43b980c100f612941d884ef00521d64380818d15621b742ef81791e5e41d40fd400384de340464b802904e202bc1328d7f0aae2c94593824f076214b42d486dd0dce1aac33082350012037400180e1211202fc0608688865b160c7f585a6863b016c824837683f3146410641658c6607e20afc3f90bf9010603d84a7065213bc0b2815f00521c0455887590ee618b436e80bf1e5e07ec28c85430ea2065406a80411fd90c661d98efc862f0da46ab42ff85fe0e9c1d58d5e85ff0bfc76983ad1de90bfe1b48ef085df129c80a41498c460522173c2970fb107de03a81f6816306dc05842819ede0c72074c0e905010ade1d682b680a3014440a419b8336418405a429f965e1e24857429186fe180c697816f1b290a36063866b0a3503160e09019018902be6e3828d1b6e374405783ad1b9902be1b98c9f051a36dc6e884a706520dc41af87591b9e36ec36e86e10972011479786e90e7a0d4c1a881f11a1235ec2c384f103f614ec2cf80af0b720152147c3ab0dd90a361b48dc684f734b40b88d9284a3412408b4205865a3ac20cec44f0ba9049e093828c831306242fb894a83130afc154890c82f739242f38e4482d3094412f835c81e31f8473c8e730bce39da077cb87043e0c5a073c173019b00cc0b440cb86d2105204ec5550925023e25485828113036c32440258d720092043c98113061e1c4a7895f0c660272038c1a701e100961b78025019e34b4067802506ea3a8405e808700e239f2043c07b1c1901c63cd8f2280df3a446968e711d26364c3788e8a804b087406680cb00de01c42fd808903b2023c01280e7057e021c38b8217136a3dac3538a3f023a03bc3ce897481df06c432640e7819e088411780251246032c04481d90bf61d8c14b82170476238c825848706aa1c5c7b581ad0e921d9a012c07100de03342fd82bb057200943ce88da810f032c0378089019e319c5b583d6804b0aec15c807100de032c06682970e1a1d8c110822f0bf60224047893908c218ec18080cf15e61b3c043802507e210ac21385950b4a24f482585c10e62145c49983672155021e110822f00e201bc06580cd0112023c57986d70d9a1b3c17282bb057224e431d80cf010e24f418c8e7b02f6172a043c6bb08c20c043b185c11eda089404387dd06f209ec2e540878ec61c3414b812d0522021c2ca837b0e62145c38b408f8bf61d8c386817d046e062401280e701de054404741898bf62df43b140898bf61d8c14b806f00e206740128b7d011205f60be82b9057e28520bec9150576243a044c2ef044208bc1808089057e0aec605891d0b7a0bfc15d82bf0a2e146438b87bd11c502261778205042e1d8c2fd8071052e0674037802516fa0bbc06680890f3a013a044c221045e06244da8519052e1d8c2de862d0bf601c40ce806f004a2df406680cf01960b9c0448749053e39ec0be828f0b2a188c1c38717015e07bc2a1417d92460894197897501d605f2197c13f0b950a7e4d48451053d0226110822f0a320a5c3b18a3f08c218b42fd819d004a1aec37c90d90b2a0a3c11285db1eda25d45228089071e0de486a871685cf0a5c3b18a3f08c20884117862d019a1dbc35d90d90b2a0a3c11285db053f11ac4ba41898b7a0884117862d052e1d8c15c871905ce24e428c8461065e1dbc3bb86bb21b21b642ca829f051e062482f432f85720bbc066806f065e11ac30b85ca865f088411782e7135239ec067902e85df17ec3b1829705de125424587e485df17ec14b861500e21d8c0ce806f004a033c1ba81d505260bbc2c78fd085df17ec0ea82970bae1d8c127828f04d60bbc1f784e706660e341c983591cf644041ce836f05fa0c4432b832f0ade16ac23b87550d2215540f78dfa85df0d9c267423b8476168a141c20103cd052630982830851043e0e3810f02910b8e27e87ff05de259c171895685df0b9417789d689fb13f45b9879e89fb13f45b8896e89fb0bcc55142938fba13f41494699849e3cf232dc4ad1fad127634c81fa86bb3494725865b197e0d7401d902b1cda395424e8b0700621fb47aa465b8cb62c1c736465b9c1200a47258e6d0cb6395425387e88cb700ec1aec7fb1caa196c1ae47fb9a4a203465f80291cda2c1c25387590dc21fec725480d86e6397a3f6c7fb0dc1196e3f6881d1cda20345958e6b093e196c65f802d103e1d643708e4b0ff6349240fc3ad1ccd20364068e4a903b00ec72a480d9b1a39b46928b0702de203472a84a7031a01ec704480d80761fb613787ed1caa36347258d2502de39b45838e67030a17fc2f683451309) (ReplayFast.packedGroup 6 0x128479f85e081cf00fc043800301c600dc015824f01b20fe4085866d0d56193c1688e3281c700fc00180370056021c06c807f04e2093c0718d6702de04a409d80e7080617fc7888f0d0216048c33684230efd039e6b3816f01ce3baa09dc27101c60dc4783412984de0612073c52b0ded038e03f80e7007e000c01b802b010e09c4137824f02520dc429580e2825309c40738311007e000c01b802b010e04a40b782c2825309c46ad40e784e217fc1b4803f000600dc015808701b209bc127829706660614085866f0d8e3c042f682fa81c703642ff8333030a039c2f680e3130a0ecc6a540e79dca358c1d883d681c70eb4073403f807e09c469f8271007e038c7558ecb094e000c04380d9049e0ee476240e384e200fc1b48eba807f093c0018087006e04a409d803f01c6058c75340e3849e000c043803701c604a409d803f0aae03640e88ea306b200ac0bd835f1d3d05ee195804509722e24709416386e23a8a09dc12901c6021c0018ea90e9e3b0a094c12906d23ae2094c369094a000c01b802b010e09bc12780c3071a3ad2071cd3d1a6e0da40438003006e093c69a803f8aae00ac2968beb094a155c01582d3057a31142ef85d90dba00fc36f40cd894e0cf201bc037019a335c1388cf7000633bc0b985eb006e335c1388cf7010e000c12780e3196103360438037000609c4137824f019a33642528cd30bce321463e802f0979033604380370006093c06685e9094a14bc0568c80823700cc16940e385a210aa066c00300fe00dc138826f192605bc64985ff19e206142f68314815b00bc0b784bc810f021c132827106ba01fc13785ff015a39240bd8e4506d238fc1d680cc815b0994138835d015a17ac2f48e64815b021c132800304e20d74056826f06d2038c7328e5302e60ebc22d40e386d2038c1d6827e81c72c1c69040ad84e217fc132835d00fe09bc0568e650bd20332056c26504e20d742ff807f000609bc2f581730159033606583ed14da29a4498812f14b5021e1328e4304e20994001824f06ba39740438e4d0806033473086f11a410336132827106ba000c01b8e5d094a32e40b18e56815b06144c240879c86129472c83ad010d01fe1278003073e0abc066839304e20b1c094807f010f2e9c37187450dc21cf4197407f852e093c0018037055e03341c98271058e04a403f803304ca391c04384811c8a179c15b84dd1bed021e1328297049e000c01b82af019a0e4c13882c7025201fc1cf8e47174e1b74721832906be390425c84f11c0901fe1cf8ba70dc61d1437386730dba1aac36f80330aae021c2968beb0aae023c2ec90ef0c561aac158859d01c6046c15581b10c9e05040438329007e3354056813b05ae19d41ce84f0807f0aac07181b10d56193c0a082b10aae03640e88033065202b416b84ef0d2200fc1bd84b5066100fe01f807f0c8902b62ce8303023603640e8803306521afc36086bd0d6a1d840ca87370d662b7c05684b50a7213a410385228253093c1388265000600dc1c98339019a0e9c72482ab065200cc1cf82af058e2e9c36e8bf517e2335c06c86ab0c9e09bc2e481b102521b8c3a28557011e43bc315838f0282435c342831b0eea3fb401f8194874f0e7c157827107260b1c0018ba70dc61d1437386730dba1aac066803704ca093c0438e69197a0e9c0b98e64874f0e7c5d386e30e8a1b9c33986dd0d56021c0198f431cc6399429080d30bd608d422b8553084610021c9c0cd055e00dc001826504e2093c1c983a7068a14ac7548ce11ca617ac0b98426874f0d1406683930bce129400182af006e0994138826f049e0e3c1bf84bd1ca20e9c71f43938726000c132842f08b205bc23283691a3e000c0b780cd073e093c0708d1688cb09bc3cc4459868a3a92217c3f900050e4e1a2839288571b14327439387263b8a1f8c6ab0c9d0e4e001803706fe09941f88e4e819b0e7c001826504e20d74215802b068a03347558eeb1a9605bc1c943a78bda17fc1df83bd030a0f9c1f283db06f221cc4d0899d131a14e429d90a2819b09c415783450a56000c132835d01b20e7c01b824f074e0e3c06643a7800610ac015826504e20d741cf8d631e220e9c1eb8ec48587356c1618e30885709c401b8cf719b209941ae839f0006324c017816f058632ca214c5e71d69109e01584bc87f30fe40b9816f1ac10fe669e81711d850fc6752839f1a8a0b0c71043d7858638d21d3c3331d890e7625a90d887270b0c713438f82e205cc1bf8d351a7e34f423e8d1a871b179c25e4387870e05cc0b88d3a870f1fd4760437f805e0dfa17dc99d22160bea1bfc02b0066321a109c21304450dee343876915bd0d6625284a91d5100de2d780368697350c0b78ea2866705cc0b78d62865f17a42528468858305bc01780d90aae0b447ca810a83970364017816f21ce3e940854087895203642ab8bfc806f0b0401b826504e209bc1b98367003a0c1c10a821f043a0c7c1b7800703963b3c0c280c3010d072e16f80e903950cb63c288ae80e7009403942f981b21bda169c42f016508d625082d283cb08040f2400384de08d40018c9d1a0e00a46d482651b1609c4057824f1af20b441968dcb0bd605d4313846505f10cb61cf8da91b1635e41688d07015e372c2ff81850bd605d41d4896d01d236fa169c5eb065908d6001826f06e6))) (q (ReplayFast.packedGroup 6 0x129c61b4173842a3fc202bc0571be1059e0b382bf0f85059e3d8892e82c717b42b4415f912217ea0a6c2ff155905261d683de827b182c2c040f38c5a42fa05bd09f099e057a02fc14105a9007e003836f0f9a0dbc00f837305fa07bc02bcd11076237f200fc36f003e07bc1a1401f9bea343c1d98df2800f007410e8373003a0dbc00f8367000e0c7c0c280571f0a174c0558ba3082a03cc02f405786e6015c05b8ba280af0dbc1b985310e0e0d5c5d1404d809a015a038c04d00e104ee0268562825b0134347412b809a1542094c04d04e504860268278823701342bb4097809a025a085c04d0549040e026822681eb01340d3405f809a067a01ac04d0259007e003837306de017c0c283bf0efa030c434898312f2194c4bf4007809a0074190831f06e60dd41b380350006040c0ae821d000e3f4c1b784110242053481785ff0efa0b7c05b801f066a138c401832d090603d452d8a6d18c624c200fc215003d040e0128fc081eb00947e0814f1eea40bc7da40ed9f5e00ec008825081cf08942b880f900fd034622781b71e9e3dec4ec401f809a1e5400f80ec8183132c0e240bf84ae0964057408998ee43ba043c3db077d000600081fc8107000c09581d680ff000c13a407d800640aa02ac0bf1b4201541b98c9680ab36a42538d0107621d64370873d0dce198436e8f310dd200b45928b2700aa367c276807d0702424c177867f070606340538517018218b422481430b7605e433e86810df21c4432a87310e9a0f24803841b13a2150a02acda9094e34041d887590dc21cf437386610dba1ba4797802d06f201fc6b58d7103f63d4c11680550402029428c810d0c5a016c1068d9d035a3e9c5a4407f9b4236a42538d0107621d64370873d0dba1ba47978329164a2c9c0e681f11b4e35c427781fb1ea62d9c02a836103ba14642de862d1b3a1a4479a859f098101365e48369010e03d4026807f17da31bc55f8b09171a25745d8407f8106021c1858307011201fc16240898216039c55a4083809a021c07a8f97157e02ac041879302162f6a041c083171a2c245f68c6f167a2ec40188cf28107040c018808901062fcc06880cf17c9020e041811b03de2e5a08dc10b17a633cc590410b83de020a081c08303de2baa044c08303de2dda026c04d15b2186431085f901060c24185830d15de2b9c5868b1315c617a416881da809b021c07a82c70c3218842fc8083009a040c637808903de2f4a081c3b100620c34183810316f62e4c2f4810b044614dc31f850c82170c2c18386b905422dda081c3b10062034405e80cf0f9e3032068c4ef076200c41868307044614dc558404d81ea021c16383290106073406883b1009a2b3c5578ad30f6612ec27785e51eb62aa42aa8407159101361d8803101ce0fcc63a804d17d9039e0f8808281a3020c63781f115a1021e1b8822b010607641868307010e088c1ba811681130c1c00e408786ea0342040c63b0369014e0298043804a3f4a01fc003007500de0018145002a1062003c01d063e001a005c0030076021c0058b2b030a00dc7718ea91dd617fc1d185eb12b500de001803b010e389459581851d52352480d8ce1006e002c7d78027002212b404090ff007e37d4729804301b2095c3e888631fda01ac3368102810f002c0018faf004e005480d8087192232c466b8cef00f60ebc313818d0cb211d42548f2f03fa33dc16782d1083232f2043c36500063ebc0088015010e2024627814921c20ca401b800b004e004c01d84ad007e0dc487f80e3061e087c10a8321063e139407e84c3053a12cc03882cf0ba610045a783c1093613dc1cf80e70216359c7778e371e1a0d440e7807b0111042e7a3826305ee1b9a073cecb1a7a0d6470d807b0319038e00182cc810f000c87f8371001600ec80d84d1015a1fdc26182cd0642021c2b883e921360efc3be897f10d2260c7a48980810f02b401b800b010e17fc25684e500060dc480d87f71f5e004404081eb059a0c8411380fd0016004c01d8b2b01c60b2486481a103520b6c1aa83bf07323b3c2fa8957031a0bd42548eba81c73efc59c87e2815b000c14a40879a460aac6b3403f80063ebc00a81490832099c87f8b57210a3ee40d581a3042500de59583711b89002e59583710301000e03f836d007e000c0568464800702b4005807f0006042c071400380fe0db401b8045065602b400580030056021c06c81d1049e04f444640e386ca3b32056c0e3007e000c01b802b010e093c2548c028017021c0718557007e000c12785e90216046c043803f0006038c03f84ad015a14dc00583711c3d002e25282d109de193c356869b0d86002c27284b3072102b6071803f010e093c05684ef01ba039a056c24f0006021c071803f0bd2155c085811b0159042e1b6807e815b093c0018087007e038c25280ad1a2901fe04380e3007e000c01b8271049e01fc295810b025204ec1608e24827704a40b782f88253155c01580d91aca352411a86f70682046c0b386dd0bc61a141f8410b807e038c2f4827100fe14ac04385570006093c056811b0a5e3452056c5e90159039e39d850880ff038c01f8003006e00ac043824f00fe12942f4852f097a02b40b98d1880ff01fc071803f000600dc015808701b209c4137824f080617fc1fc8185021619b438180e70bd6048c25e89850846) (q (ReplayFast.packedGroup 6 0xaf61a28122805f00bc20781ca855f33a432e8cce805f072c206802e84e334b40f98c8a834b0694706402f86da09c401f836f005e3c0a138c03f06de13440178e9103e633a207ac3ef01ea09c20d2ce2d03e632ba017c02f057a127c0f98e71040e38347498d2d055e00ac2f485b503490af66e18eb71c5a3c1418b802b02de12942f48319034900be6738c99199e32bc6758c8b093e00bc0b785e9034a0ecc67241cb9a863b747518e1f057a36bc017834b03963b7c32b85e90efa06920e5c1cb1c9a062c1358edb21ca3374160808303e237c2160c1cb1c9a09ac8728cdd03163b6c0f98e7c83970af46d78d431c3e3a8c0e58edc857b3e5c76f8edd1c3e13bc7518d430a5e393407582cf16ce3cbc39d877d1eb9037606e8afc856f40a437e9000808301547518eb90a162f8c6678e151a6e010419a42b19ce234b47488e931d1639f401885e90aaa0b4a039c5050896254a00cc019002601ca112c519014a0892106c20d055f34b40b78e708397095c0e542ab814e145c2e2904083170dc40c542a5814e03120c5d023031507763e681dc8317062c1b683710ef9062e1b8818a854314643198542832b087c73d418b9f2e09ca06fc14106020afc035862b0366166c08e90470ace2c6c28880df0cea135c26d85730146029c35d8195092613cc8374179889a2d920a1c0a513f103fe2dd86310376050c17984490316269c15080ff02f10a860c58c05084a41b214ec0b10536165a14ac76d119d01c618f8070851f029c28b8224835706ac01140ff81fe3cb4147428d9662031a140c5170c72428a13fc8d712260bb44a24253974e1b9c330816f159a002437b408f8aae09642f4808e8107000c04180111015060e0c1825281e706cc04980f2831716fc0c5903e84db1fac136427b82322eb408c8bf914a108ae1158eba84db323430f8cee815f09b4057805504b23622136c26d1c8e098c1ae426d84ae15220e1c1c303822292070c25901c1072631987ee83070974303412982520fba0a5c14b030506de1878280825706640d4812a80c324ac0db826d2162072448c893100c2008a136c1c9123224ac60a81b71262072448c82f1112223e20e4c21d1256214c13d892d042a09b447241b7836e246413d892d125e17fc2b88697143d06de13d892d036e137449741b7925e249c2cd827b125a08544728633036e1d943a687ee836f09ec49681b7052e16020dbc27b125a06dc49784dd0ae224ac0e48f4910a506de13d81c910a619046368023125606dc49686391fc224a423f9077042a239213dc21f125624644978e7b0dfd0946400825080df0da4206840f0806087c73d806e84e7061413940f38a0a03ca13cc4e10cf5040e256810309c909ce061802284e301fc166426f804a3f1a133c18518fa008a12ec25f04ba02ba132c2ff1e1d096e6e08e8d1df6339477e83ff1e0109460c28022846b00bc0158c84845710a475c422780063eba0d7c1af1216168449c422583820a32106cea11a5a38347488e7d00f615b2103c2071b22365c2538cff006208320b8c6a902e1083667f8d950766363c14885ed034a35ba103c3691b25037e0bd80de83fb155c12d8c4483bb0a4401141db9dfe17a478041d78c7a18bc38441d19122087c2fd4023930625ec0ed8023044221a4468806b0372411c33b86d316b20742011c983130225ec011886918c62342011c98103b6260c4bd859b0f0e16043b486d903ae076c01188d083b7234415f898283af08744b741d1843e25ba0e6c1c10366235a0e2cb870b65067619b819d117e110c46241b5888a17bc3bd88c4802f0e2400b41b18c6a01ac15f8779215d06ae13d8e8c808b02940624041808a01020d3c0450d15067e0228330832b011486c417b808a19520b8c0450c1d034e398804581a605ec0d5804502e2069a0bdc1ab08ba067c0b8897e81a7034c0ca83b102f6118422e8a5882f7034c0ca83b1067206c41de417182f6034c5a0817118d106c622f846108ba1e4452c838514f5067e0ca80d307620ebc6344045808a05ec5994045808a067c2028c46833f06541fb87050e360ce4069845f08ba067c22a8c4a832b0654069846108ba06ac4c7879107b60f8c52c8093116906ae0bd8184834f118c22e83db13110656022840d180d05ee7cb804481a70114069841115b5034e02280d30dba1c0c1fb840515fd034e0698af500662c145a68b0e81a71034022c04506d205ea022c1ab02f6034c0ca8045161e2c141d683f5034e00cc23d41ab808a2bd401681a7832a12a40228b0f160a0eb43ea845282f72be4022c045032a31440bd8c471896179c0d58c07034e06c41318be68363179c1d9845d05961c7439f871f0eb60f743c1417b98960ecc1fa4045808a0da460c8371036231c2022c36906e206542318461008a304c018835f02f630bc36e86e10dd21cf41a684790f023192022c1b1008a034e1b98ac0808b00a40ca84a508c60d7c5ff832b11fe12e40f980450dde2efc350800317ba2e0487381cf09de01ec5b38b9f0926003c167855301a6092a0d8c35f032a00c40d88715186506c601883b102f61b7437186e90e3a23fc2298c288357117c22e8693075e38e20d3c40b1665067e57c8c4b075e301a0cacc7918ae0d7c61c819515aa0dcc62b4195962a118c2308045069e1ba436e8c57005205ec1b48c1e82f7) (ReplayFast.packedGroup 6 0x16a4370873d1c321cb4760402b805a00ac06d855504c204c408486710eb61e0c760402d807e39d2013c373001500760ed822a801714dc000800b003a009c016836f039603dc1d885a90dc21cf47a9826f1c5a38340f78dd6805b0004013801d001614dc01782550349009e00e800b1d2215ec00e800b1d223c0c13781ef1bf9007610f801d0002009c0058e2f00f63ae4308802d1ec6087c781803f039603dc0018ce9006606340f8815d1bfa039404182dc806700fc3be402d804e00fc0e580f700023e5c0c08e2f00f61df40c64027801600fc0e580010062086429b83b1004e0514055801109f638b465781f1063a375a013c001007e072c1d880f7006214dc12a8e311c2a3d547a68f5080171344256818b0a6e0004270802d001600fc59582270396009c1d88ab109ce151c2a5821f01e900b610c837501da0db40c584ad09c208641ba87cb005a045c799823b04f2087c0c385d103a21ccc020402d86ea1384256818b00023ec4134824f043e1f2c11f836d080e072c01882b103a200b43998ebb18c23aca016c53703a2302c39982af02aa3ae2012c5cf052900060128d591a2e13bc69b8d2d005a00bc0198d051f2e356c24b852f0bd2097c23b8d1f0eaa1d6c0758f2f09620b3c00080b2806734dc07c802f067235543be83bf04a100960168d571a2e34dc01282cf006e353481780e90066020c2448d1100fa07c464540379ab200b46ab802f019a1b942f4869f1ab612c405585a7191500ce2e98005000603a404180ff073608f43de8f19185a3d9c30e807104450096017802d1aae128c01280331ab63e5c01b8d051a3e036412b8fc48067356427781cf000600bc0168d5709460ca42978d1f01063cf40758d111aa6341425d8555090a1bd2016c02f067200b40018b2b044e062c0058d05002600546ad80331a6e345c29785e909de347c2928249048a0e7c7678495100d00ce016818b1ab62cac682806d04ee00bc0168b2b1a0a062c6ad8227002a000c0128aa51a3e00cc240855304960b3c017802d165634140c58d5b000a089c01383390cae000c012884b01663f142b286dd0012035c06a81b31e5e069c0ff8d16806700bc016818b1ab6089c0138033001500b60c58d5b1a5a00b46828261005e12a401280c30ac900ce2968d54805b062c6ad802f06ea322c0168fb11a6e09a468f80330eb612c40594033805e023c6ac4025804a00bc19c80770066000c88e8b2b1ab2356c6ab82cd000a35543be83bf0bce087c2ff832d036229a2019c033004901de0178d5506721df41df82511a6d00ce15f8d2c804b00941ba8025000e355c0128d2d04de07bc6884025805e322c01680331ab600946ac80771aae01e468284071aa615543fe85e71aa901e601781fd1a3e07c40418d1080ef009400180331ab62cac682811900db098c69b40258066322c69681311a0a00940178d5b09523ec412782691a6e347c2ab8d591a2e17a427780dc8067322c0198d2d026210446824033805e062c6ab83391916000c0a282cd002208540f8831d1a2100961388d56800b02040178081067200cc3be8081004a03dc05e81bb1f2e00140be8d371ab2322c0898d5a800b020401280f7017a38547178d17195e38c42d480310ee617a436e86e70dc61b84002800900ee01e438086ab0cc21d1439e806d090213a427580991ea205740b584cd1c0e09640b6857d0c66067a019c033067202043be4033810203dc10e80e3006503de19c8657094e128c0c58f028067020401780bd174e1b9c33080331c2a2ebc68b4033810200bc5d386e10e7a1b9c3308033004a02f407b822d1ab209c42778d571eba062c6ad41bb804a020405e8dc51a0a35d42238c98830f0834103417d80620d2207bc033174e1b9c330822d1a6d033e0c3863681030874040836921fe17ec3e68081043a17ec1b890ff07ce0da40678221017a03dc0be84dd1026299a0becd311d02331c3cd877300f6383a0b2c541097d04fe24884c7222903fe1ca839709120f4a07bca65221628c2040cb73042e020444880f701fe0874885863916ba04fc23687270e521d843a6817d02ca26d428c848d07ce28ca0b2c4dd038a182c0b2417d94a207244db40ff8102224410e81bb01fe04fe1f383d081ff224404080f7043a06ec5ae863906d2033c23687290e9a07e42e782bf1022294407f813f02f907e647181c9124506ee15d82b90ff2185c7ed413f8a321234167863908da316c39181ef035a1c440fc8f6b041606443b885d3207a0f9c51640ff9e9e1c943a38ef3089e0bb419385bd027e05dc7d9850106fe1c3a07bc3e3010208844488369043a08bc07f81bb04fa26cc4b98a3901ee0de400183e7158e28c213ecb03020e267a0ddca4f020e2a5207fc2210f19020610e80ff1122020431681bb12e2292426e83e307ce28dc5178517078e14142288a430a7a1d2c3a387b90ba6284a0ddc89101fe02042e58b5d18621b543a681bb0ea614141f183e7067506ee5ae85cb186214640dd8217139106ee2e583c28103172c4ce8a4b15260f0c04040ff8442291c11089410572088405e89411122266454887130dae1b3436887470d0603fc54283e307ce29940dd85d3144106ee22887130da21d1c36b868305e609f41be83ab042e08840258941138e29d454881bb0ebe4352160c0610202008a0edc48303b5)))) (q (q (ReplayFast.packedGroup 6 0x6140d5403d9d22018420880431d2600f40a485e706a6318c536405382ce0ad402c82710086014c075812685bf01ac0d342d78402088a03bc06100d6023a002c00500ed01b6002806c80e300140384129800a04a2081c00502050b56002865a84270014109424b800a092a102c00504090916002824485a7001425b41b7800a06da07ec00501f908c6002823083d700140f542d1800a130a167c00516c50b2e002853484470014111422d800a08b2163c00514490b1600288ee858700144a342b1800a29f2157c00513310a960028940836700140d941a7800a069a0d2c0050349061e0028186853b001447e429b800a293213bc00513e909b60028a4684cb001449b4261800a242212ac00511b1087e00289ca81db001407640e9800a03a210cc0051501075e0028a2083a300144e341bf800a1f120cac0051071053600287c6828f00145474117800a2832072c00501c9037600280dc818b001449040c3800a267a05dc005018502de0028948815b0014541406f800a2a42028c58b0c8202da020c5ff16e6438a013c00504c2249200cc24f0b25001613b80048017074c0ea80c107dd0016002800b053a0a8a005c21f00c2002c14b80b3017602cc00582972216095400c400b843e002c73d800b0166442c013800b0166095414d81d914aa067c53381bf16b21b3c0d682191ed626e2005c00500160a940208e948017001400580510f520532005c00b06d60014132805183e6002c002802706d20e9200cca55033e299c05382bb0189001612a8004801b123c244800c800b02b400283970032001410c872b053a045a002c29d000900ae1368342800b009c08b87d30056087c10c805103a20ddc2a781950bf608f401280930d2a0012028c5d3043e075c037814705c6426c4488050828f051c737429d86d2002a0ebc7cd06d216d20a3c5371c16349c73b85b70fbd03165338147033d011605180c6800b08f42e581d7018a0014022829d136102ee885824c810b021405d42a5808215841d48e88853b029c05289bf1756041c473409b8136330c1b48cc48137332419c8ca91906330c01884a70dd616a4370809b006d09b613681f30f99099617f831704ca0ea477c429b80de045a059ca2f016601840d88a32852b0de4140428d86f207a209ac13504fb443c20f427989ba09e2115c119045623dc0d889de84f31a74570860b0be509de1f2800a84e70f6c81742718efa09ca133c31303f1068e0058222802f122400b418f831e1e9200bc48f002d066e0d1819a84c31414490425f87960f3a12bca0303222d9212ac3e1001502de5ab80b6800b00141524251800a0a720e1c00503850676002819c849b00143d74045800a0112109c0050425092e002832c818b0014062404d800a01320fbc00503ed01d600280748163001405841b5800a06d2124c0050b610916002835a847f001414d423d800a1ce211ac005171d08be00288c28177001405d4223800a088a116c00510b508ae0028886845300144444227800a212a110c005112d0876002884e842f001443e420b800a2182101c00510e907fe002888483fb001443b41f9800a21fa0f7c0051129076e0028878838b001444e41bb800a217a0d9c005116d069e00288c0834b0014451419f800a22b20c6c0051161061e002888a83030014454417d800a21ea0b6c005109105ae002888282bb001442c4155800a21520a2c005109904c6002885c822700144644109800a211a082c00510e103fe002886e81eb001444740ed800a231a074c0051101039600287a281bb00143d040d9800a214206bc005113d035600288a081a7001445240cd800a21aa061c00507d502f600288928167001444d40ab800a231204cc0051171023e00288b28103001442b407d94f20afc49a4079801207cc01b4077895a1392036c1eb00d901c60ea806d8cb61f02020c56107661b6a01bccd7006e332c64280410012333c24f8cd3076601b41da8ccd09da01c403b8cd90bce143c39d840b1e621ac46684077806e332c209807180aa08d463e8ccf006e332c03683b5199a13b46428cd307662d5432c86611e621d0c358878119a2102466c406d990a334c1d980371996103c1334037990a00c4020800919ae32ac1d8803709f501061b88cce806f127c27781cf09aa333c01b804106d2332a01bc53b0a72127c2778ab9006e155c2af85590aba336466880d30ede3e5c02a823501b201b40388409199501c61d88701077217c2036c24f045200ec3238cca806f32d424f84d100f613bc01b803f0106332c65080cf006216a4380818d02fa1b742dc81b31e5e07ec5b38203051a017a01bcccf093e01ec2778cc103de0da466583b1006200dc2d48701031a1a9436e86bd1e5e176c5b340418652137a01bc3b1093e14e42d4817d0ed61272019c24d03c500b6035829e8057153400540099d8200ac7538ec71a76002476484d31c3100260048055005a447473a40099d8e34ec0158ea7076200c42538eb7070e16a437386730cc206344808009020a01ac020402d806e00ac7538ec7094e00b402a8d3b070e1894763802b1d4e00b402a83871a760984764806d082e00ca036c02d00aa3adc098804186e6335201bcec700563a9c1d68ec08067101475f402b9d8e0dbc66a802d00aa10342018ec900563afa016cd3b1d8e3e5c2078ea71d92) (q (ReplayFast.packedGroup 6 0x14fc25288e90ad6027420f40b980ea02cc31984dd00960afc79d817c808702cc26e804300ea02e40d8872103b502e6025828f11cd010e47681f90b0a26f201ec03d057e0aa402140b381d20b140e881c1057e0a7a056c7d703e607b470140ab81d201ac162408f83fe01ac4794085841601ac4654075838206f4025405d937207f403081b11375011e05285190d4e06b433487491ee60a8428d894280831314095813e806300c415f82a904c100e604d8c27007207c474d8e991c76038470740399bc637646e980e11bc9007601c835f081e1df420783bf00c2104401c83470bfe00745368a5b011e1f24534403b82460f6c06c40399f1e12247cb803b1f6200e400080f906ee010402e80bb0c520de4055809901e2038c18f821500ea011c042810a81573e3c2448487052e17ec123821500ea011c7db84cd03ce429203ac10f0436447a02ec039008200047d8803b06ee3e3c2448f9700420f6c02e83cd015a01dc2fd82b500ea02aa03bc09b01e21f3403b40ad8072038c18f814b0216086c1cd405d80023ec401d837707b600e40208f8f0916121c2038f97004203e405c82a30446018415a80c501120c7c069805d016607640f3812d015a053c02340d38c961332062c24d05a616640358180816700dc65d825919e102b6124806b027238f40fa405d80ba043c21b81230159017602e8046815b043c092860d08e5029e030819f049a19947b94099813203bc1698a92813302b404c80a681571f6c0b487cc813302640558a7f128a06e437d902881330a040258599013102b605b806f0b3202b2053c93514ee16645384075899a422c075404f81ea2712016c10512a21abc4cd400380060082013c02d009e13741678027014e0314025891b067e0aac03a837903d202ca062c02d009e009c05381f703621c840e240a781aa247c2c28a36804f013c016802701aa247c6318a3c804f013c0fb802d004e137415f81b10092035a013c2730166013c01684dd009601d4013895280eb113422588cf21362492013c2730166009c01684ff0a061edc3da804b009e0b3c26e81f7123a3d2c61d80751e92166c39387290a2a0b9c012870b0cce113407b880f012601140c980a100ce09f412b404f83ee00b4069892300d6013c05980c5014e28ea062c0d31eb2198c37c828d2051029e01681f701a6248c035804f04e602ca027c04f148a292431c80d3074210fc407872320ee12644ba8711136a027c0c880a7147603141bc903d209e29448268a14818b14cc1cf83d50c0209141b183a4805b0a6c13681a5038208c401680c480eb01d413c8922817314cc05c89fd1e6d04260008ca480ff060c03f410782220082080c01f057e012a073c8d3057e262a03fc07f0041017e27c84c900bd0366102819d11aa0fec2c281b118c629ba058c6f305c1020602c80208097041c08480b1010208b40ae8f990e521d3402580d902620724080404b82ba0c3c06c8081047a012a040c0e70102041c084844302b9039e0ae8119037608b40838109047e039c2e9821c81cf3d3c39287471de61c8c35d844f0b7a0bb423785db02ee3ecc0738020823305742e38f9d01b22dcc11a910a822f2dcc0104107845a057431c8891004204c484d81bb0af2041c03085050896045c04085bb1e4e078208bc15d213606ec0838061089608b42828891004204c42bc83fd1e223ffc26e8f0e820f041c08b821b0101045e84d81bb02ba08b431c85bb0882045c3ba81e906f2434a08bc15d213606ec22085bb112200840988107038e15e41168fb305d6354410e410791220084098909b0376057406c813702a9040610a816c81e70f6c01740d189ba30ea010c119004203441138101042a046401080f301a2080c1138a730e521d340e44101820e08aa010c02101a2040408c81b111bd040606881c1046603ca010c21502320084115404580c60112079c0d10232061c079829c81ef024c0bc40f58b8e3e72010c02101a103ce0e082b30059034647d82b304ee08a406888fb042a03ca068c2cd01a103ce4d280a51ee619a43a881c902310346000809b0a5208a2044c0010135017e10882ca80a704641748a1a809f014c52880d30536292407a89751e9e18e40e1804f20ee26d2027c05314a20a6c52480f512ea3d3c39287470e461aec2278639040203cc07b8a15009e11bc60083270b7a034402f81fb0a0202242f840f780a6294452480f512ea113c069829b0c0a151451d8379056d03ce0298a5101a60a6c07a8975016603cc2e98a1481eb0a6c07a80b300a6294452481c30a0e1c943a3844b0ba6224450a827b135103d607a8a3b070a40ec0a9861d03360f6c79b40f583d20a6c06982951491014e52480d30536014c07b897520ce03d482140f796e608ac14d8a490c72248c0808a3f0bf6166207ac379050228ea029ca4901662dcc84d897500a605647dc4053853618e40698a150d92065a021c261028a0894470403d857e15fa018c117054e0b0a00fc131054e03d2003c2ed044100061b78373077e001c1b9800106de072c01881a30402007c74885a90dba3cbc01e401f80620dd473d826f003d00f60fd8e0c806300c41b783730efa31b4011803d16e60ad201ec0011d1a05d4738403186de0dcc0e5800100620d9c1ba80f706821b7437086e90e7a1df40298e8f1d0a3a3412584b9007a) (ReplayFast.packedGroup 6 0x76404a8053009a006c00885710112077421d8291077a009e013837900d604340664033881a002e2ff800a805f018415f800f0319008e02480628017002404b803300f600dc050805500b2002c149802f0046421c1c583890879008e004800b000200bc35b802b00ee008c03c81750ad1002e01b8021001200cc050809700022e74017803500161052003c007022500f628c800f009e420413f400ba2020e2c1de8389001500d604b828b051201ec03a805500b200f421680b507b21054880812108620c8c01a403f80920a940378147034e065415881d701be0aba019c117001200dc000803100661adc032802f0a5600fa032c10900f206242f480ac807f146404482070f4e309c0b782530aca0ec41288c2300e500be2018339019600ba019c009006e025c0f284910066174c880803f0829013603c81890c5a040428c83050d46003c3b585dd035e05c201fc00106d20af412d40318062012401f8088806f021401040278096235c46d878b04a900860138037004100960fb8024804f008403280090002026c5ae8025809a009a010c0250041019e100806680930804024402d840200b2020c24f00810076127801c801b093c100800c8017002c01040a5849e438a019c201006501c603880208147030401040a1840208ec01040438086063c010409f849e091a04ec24f1f61025e13a8020812b08046a74093849e0252048c24f0831023e100824f1fe102361278faa8117093c7a240838b12008203dc239004101d611b802080d309ac010405f84d2008202dc591004101660ea802080ab074c01040538402078a012c001004e014c0af802480a700240fb80270136013602681b680a31e6c129404da21608bc1e1803f85be0a92012c0250ec60ae415d807905ca1fe46478914801300040048003006f093c00e81848027286c50c81b10179003e0dc8058801300fc07183210006093c00e800f00120854009802980a20d7c1df8270802712bc127811b177a1e5c2c981291f5a021c12f806700250026001824f01c60b2401f801d001e013410a80090bfe093c00e8067048609042e99086801314ac0018037001220142e180cf086a18dc0f880290ab6161c0e784ef06521c046f786dd09aa15d2026c0af009a02fc1ae8263102e07c464a404d806e07c440c8dee8027015421c82c0801f000c1278297003a00fc04180e3063e0c840b98287050a016c87180110026005410a8c73063a046c293864302b6013401a83db013e2c2c15182c100460154053800f00a5016e2ff80e30006093c0b9828706420c7c041803f003a1054034805b06ee017c03385d305b60b742e68151210d017e127801d082a17fc02a872f0fb600ec16085d303d2021c02f812080d30a141078211027600d4219809680cf1cd400784f480cb0ab4013403d81760dda00fc031042a010c01e878f044a007a02cc08b028501261118049052e003c021807501da0b0c10c806b208e19e433381428093003c021807501da0b0c10c806b023a0224159803100b20b1c02280c321360b4c80c8142808b02941828075028205ec3318142801f010c046800f009601d431a84710e52199c05280c700ce402402281bf029a1c8c0d687270ec21c2c132859b13563dac3b582090a3a147c03d804903e616b42b880690aaa0194254802f06d20dc429540698b36107420f8351023e1922024c59b037e053403a863508e21c9c3858be9009215c425080650ae617fc05b40658d1a124c328811f0841003e04680750c6a11c439486670e4606b439387610e16010c15f814301ca03740d9859b025e2fa43df80490b322ba406d8555094201a403289ab09ae3dac1a884930dde1474054800e811b01d4021851901a1021610a804280e70abc07f87bb12c1018e0a382bf054901762c78020809f073402540438086272402188f100c6088c03989cd010a017484d8951011a110c027408d80d6010c10f849904e626fa042c223008601cc4e6864100c6087c478806b101e25447bf82e7138a10fc24c8193103604ca039c0630086087c47881b900d61fcc3f8808500e61234283844b0a0a135426c860b0a261c9c064849902ca19dc3858091011a064c0518135138502160318043043e23c4035805d011e400424c8723032226fc38883db07760de41c28084811f010c111844f0882254410d89c4810b40f44e2406382d6010e02182670086088c042808f012601ac031844f0882232c10d88ea80c7010c049806b0f561eb40558085011e01d4031805d09ba44244a9833f0c16144c28a850111ce0f6c01787590dba1a442b987e68127010c03a806300ba02ac390827303b50216021807500c6017405584dd21360214049804b057e1c840ed83b7042e110c0ef859b02f9024e0218223213602142eb806b0126110c0594093808602ac035807500c6017426e8c5b12a60cfc28980fb01e6239a031c043013a01ac11180ab09ba099c039808f00ea02e462d860b01ea23ac80087270ec2254c28185150a2618243d587ad00ce018c3198f490b020b9c042809301ee259412b80a1221d02e621f80b39f3a171c475409d808602ac26e804b057e099c03a8a730e4e30ec3b0813c808702cc02188ed03f2318c4e04043816602e40d887ab00ea010c1e084dd1e963d2434e8c590e4e1ca430585130a2a064c051870b0e9a))) (q (q (ReplayFast.packedGroup 4 0x1c001805905aa07ac16b80430ec60094044400381c6001c0c5836d064203f45958003078a040c00a837105b2022c8434007800e00740048107000d00260008007003a001c20880090042002c003805f02c200342ff8064801b001c004800b00be00e420787cc8017001c02f8037173a076401080090c3617fc005802300f21464207802b179a00bc1ed81e906f20434073807d05da244400781ee801703e420780f100ee021c0f483790131001e0c2800100120084003800b001a3f7c0428029095e00640498fad02c2019c04f8d40801b002435b8fdf002e022410387a7184e05bc1318e9d09563842005c021010a001c004800b095e023c00680a5002200541418491011a0c94842819901221632005c021001202145ce800700fe3f7c1bb800b0195005e12e8078801744042e98698800f000401080090016006c003806902c1001e019802100360204004800b0106016c02e803703b22e741bb803f080a009c03c8017007a012c15f80070209005e01f81d9007600c402a801702ae028c1f74031806206d2013c00b006600dc5ce8377001207642b8808903ba0f6c148802703d100c628c800f007a42c413f401b8012002c02e803300361adc0158031021201e40b181888063022410387a700a2309a00dc033001200dc018800b00ba) (ReplayFast.packedGroup 2 0x664058400b800e0db414c800b00060024003808500460b540f5836d09a20034007816700c2020403882bf002604540bf818d14ce0114016400f9eee07b402b400d86e2001a005c003000e081c1b68371041900260048007013a001c0c58009000601fc25682d501fa0f1416880150426119c0d4806c8013)) (q (ReplayFast.packedGroup 1 0xb5402f81610202007c0f68519008e1daa005c00700060db400685ff077e01da002c00b0006001c07e800900fe12b41e28005002a0104233806d0342) (ReplayFast.packedGroup 0 0x2001c0c58005003a002c0018009000a001c26880850046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22730 : (runProg 6 (evenMask 217) (s22730,get4 s22730 0) p22730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h82 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22730 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4404,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,Z5597,Z1129,Z1129⟩,⟨(R Z2135 u107 107),Z6536,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z7395 u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z212 1),Z4810,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1370,(R (R Z5860 u107 107) u124 124),Z1370,Z1370⟩,⟨(R u49 Z2518 49),(R (R Z6716 u70 70) u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,Z7649,Z3455,Z3455⟩⟩,⟨⟨Z471,(R Z4980 u76 76),Z471,Z471⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6080 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2764,(R (R Z6890 u70 70) u94 94),Z2764,Z2764⟩,⟨Z3688,(R (R Z7829 u40 40) u110 110),Z3688,Z3688⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z5162,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1894,(R Z6311 u85 85),Z1894,Z1894⟩,⟨(R Z2989 u42 42),Z7097,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4608 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5702 u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2214 u44 44),Z6568,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3256 127),(R (R Z7449 u85 85) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4855 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u20 Z1399 20),Z5922,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2543 49),(R Z6768 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3525,(R Z7689 u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z530 15),(R Z5009 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u88 Z1650 88),Z6122,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2826 63),(R (R Z6967 u70 70) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩,⟨⟨(R u79 Z747 79),Z5191,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,Z6412,Z1929,Z1929⟩,⟨(R u63 Z3037 63),(R (R Z7121 u40 40) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4037⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4724 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1273,(R Z5742 u107 107),Z1273,Z1273⟩,⟨Z2351,(R Z6616 u110 110),Z2351,Z2351⟩,⟨(R u127 Z3294 127),(R Z7579 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z364,(R Z4898 u112 112),Z364,Z364⟩,⟨Z1421,Z5991,Z1421,Z1421⟩,⟨(R u49 Z2610 49),(R Z6818 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R (R Z7727 u94 94) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5051 u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6163 u118 118),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6993 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3816⟩,⟨⟨(R u15 Z767 15),(R (R Z5495 u107 107) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z6456,Z1977,Z1977⟩,⟨(R u63 Z3140 63),(R (R Z7154 u40 40) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z146,Z4753,Z146,Z146⟩,⟨Z1304,(R Z5809 u124 124),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6672,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R Z7619 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z423 1),(R Z4953 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6040 u70 70),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u100 Z2679 100),(R Z6846 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3635,(R Z7763 u110 110),Z3635,Z3635⟩⟩,⟨⟨Z677,(R Z5123 u112 112),Z677,Z677⟩,⟨(R u100 Z1850 100),(R Z6268 u40 40),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2940 113),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩,⟨⟨Z963,(R Z5540 u124 124),Z963,Z963⟩,⟨(R u100 Z2062 100),(R Z6500 u94 94),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3189,Z7333,Z3189,Z3189⟩,(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4456 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1150 u24 24),(R Z5623 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2170 106),(R Z6544 u40 40),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3238 63),(R Z7422 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4822 u112 112),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1381,(R Z5865 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R Z6723 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3462,(R Z7665 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R Z483 u42 42),(R Z4988 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6090 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2775 u22 22),(R Z6900 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3716,(R Z7837 u110 110),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z726 15),(R Z5168 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1905,(R Z6328 u85 85),Z1905,Z1905⟩,⟨(R u106 Z3001 106),Z7104,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3918⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4676 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1242,Z5717,Z1242,Z1242⟩,⟨Z2303,(R Z6587 u110 110),Z2303,Z2303⟩,⟨(R u127 Z3263 127),(R (R Z7466 u85 85) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4870 u107 107),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u20 Z1403 20),Z5958,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2549 49),(R Z6781 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3543,(R (R Z7695 u94 94) u118 118),Z3543,Z3543⟩⟩,⟨⟨Z567,(R Z5024 u76 76),Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6128 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),(R Z6972 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩,⟨⟨(R u79 Z751 79),Z5431,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,(R Z6424 u40 40),Z1933,Z1933⟩,⟨Z3082,(R (R Z7126 u94 94) u118 118),Z3082,Z3082⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4736 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1285 u81 81),(R (R Z5748 u112 112) u124 124),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2358,(R Z6632 u40 40),Z2358,Z2358⟩,⟨Z3319,(R (R Z7586 u94 94) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4903 u124 124),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6006,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2633 113),(R Z6827 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3602,(R Z7731 u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z645 79),(R Z5055 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R Z6234 u85 85),Z1783,Z1783⟩,⟨(R u88 Z2895 88),(R (R Z6999 u70 70) u118 118),(R u88 Z2895 88),(R u88 Z2895 88)⟩,Z3826⟩,⟨⟨(R u79 Z792 79),(R (R Z5504 u112 112) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2002 u40 40),(R Z6466 u40 40),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3154 127),(R Z7159 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4759,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u82 Z1322 82),(R Z5813 u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2470,(R (R Z6695 u110 110) u118 118),Z2470,Z2470⟩,⟨Z3397,(R Z7630 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4960 u76 76) u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,(R Z6052 u70 70),Z1506,Z1506⟩,⟨(R u49 Z2701 49),(R (R Z6867 u40 40) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3642,Z7767,Z3642,Z3642⟩⟩,⟨⟨Z684,(R Z5134 u112 112),Z684,Z684⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6284,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2953 113),Z7055,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5557 u124 124),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u100 Z2075 100),(R Z6512 u94 94),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3195,(R (R Z7349 u94 94) u110 110),Z3195,Z3195⟩,(R Z4348 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4508 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1162 88),Z5654,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6558,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3248 127),(R Z7433 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z260,Z4838,Z260,Z260⟩,⟨Z1390,(R Z5870 u112 112),Z1390,Z1390⟩,⟨(R u113 Z2531 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R (R Z7671 u40 40) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u106 Z504 106),(R Z4994 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1618,(R (R Z6096 u70 70) u118 118),Z1618,Z1618⟩,⟨(R Z2779 u22 22),(R (R Z6925 u40 40) u70 70),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3733,(R (R Z7851 u110 110) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z732 15),(R Z5183 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1913,(R (R Z6344 u85 85) u118 118),Z1913,Z1913⟩,⟨(R u106 Z3011 106),Z7108,(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4692 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1257,Z5722,Z1257,Z1257⟩,⟨Z2339,Z6592,Z2339,Z2339⟩,⟨(R u63 Z3268 63),(R (R Z7473 u40 40) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4874 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6791 u85 85) u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3560,(R (R Z7710 u94 94) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z579,(R Z5028 u76 76),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6140,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6979 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩,⟨⟨(R u15 Z759 15),Z5456,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,⟨(R Z3095 u44 44),(R Z7133 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4740 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1289,(R Z5752 u124 124),Z1289,Z1289⟩,⟨Z2368,(R (R Z6647 u40 40) u118 118),Z2368,Z2368⟩,⟨Z3325,Z7594,Z3325,Z3325⟩⟩,⟨⟨(R Z401 u70 70),(R Z4912 u76 76),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1452,(R Z6022 u118 118),Z1452,Z1452⟩,⟨Z2647,(R Z6833 u94 94),Z2647,Z2647⟩,⟨Z3615,(R Z7744 u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z656 79),(R Z5100 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),Z6246,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2906 u118 118),(R (R Z7014 u70 70) u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5510,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2024,(R Z6480 u110 110),Z2024,Z2024⟩,⟨(R u127 Z3165 127),(R Z7172 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4135⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4766 u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u82 Z1329 82),(R Z5827 u107 107),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6703 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3418,(R (R Z7636 u40 40) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4964 u76 76) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,(R (R Z6060 u70 70) u94 94),Z1513,Z1513⟩,⟨(R u49 Z2712 49),(R Z6880 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3661,(R Z7800 u40 40),Z3661,Z3661⟩⟩,⟨⟨Z689,(R Z5144 u112 112),Z689,Z689⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6292,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2965,(R (R Z7071 u85 85) u94 94),Z2965,Z2965⟩,Z3874⟩,⟨⟨(R u20 Z980 20),(R Z5577 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2096,(R (R Z6525 u94 94) u118 118),Z2096,Z2096⟩,⟨Z3200,(R Z7355 u40 40),Z3200,Z3200⟩,(R Z4361 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4540 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5676 u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2204,(R Z6563 u118 118),Z2204,Z2204⟩,⟨(R u127 Z3252 127),(R (R Z7441 u85 85) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4848,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1395,Z5890,Z1395,Z1395⟩,⟨(R u113 Z2537 113),(R Z6741 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,(R Z7685 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z517 15),(R Z5003 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1629,Z6106,Z1629,Z1629⟩,⟨(R u63 Z2815 63),(R (R (R Z6942 u70 70) u85 85) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩,⟨⟨(R u79 Z743 79),(R Z5187 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1920,Z6404,Z1920,Z1920⟩,⟨(R u63 Z3023 63),Z7117,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4020⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4709 u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1264,Z5729,Z1264,Z1264⟩,⟨(R Z2344 u110 110),Z6599,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3272 63),(R Z7567 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4893 u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1411 20),(R Z5985 u94 94),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2597 49),(R Z6811 u40 40),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,(R (R (R Z7716 u40 40) u94 94) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5045 u76 76) u107 107) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1712,(R Z6153 u110 110),Z1712,Z1712⟩,⟨Z2860,(R (R (R Z6988 u70 70) u94 94) u110 110),Z2860,Z2860⟩,Z3794⟩,⟨⟨(R u15 Z763 15),(R Z5477 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1972 u70 70) u110 110),(R Z6450 u94 94),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R u63 Z3125 63),(R Z7141 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4747 u76 76) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1295,(R (R Z5803 u107 107) u112 112),Z1295,Z1295⟩,⟨(R Z2374 u42 42),(R Z6660 u110 110),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3372,(R (R Z7614 u40 40) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z414 1),(R Z4918 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,(R Z6030 u70 70),Z1492,Z1492⟩,⟨(R u20 Z2660 20),(R Z6838 u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3619,(R (R Z7750 u40 40) u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z660 79),(R Z5113 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1817 u107 107),Z6254,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u49 Z2927 49),(R (R (R Z7020 u40 40) u70 70) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3847⟩,⟨⟨Z917,(R Z5530 u124 124),Z917,Z917⟩,⟨Z2029,Z6492,Z2029,Z2029⟩,⟨Z3182,Z7320,Z3182,Z3182⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4805,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1343,(R Z5837 u124 124),Z1343,Z1343⟩,⟨(R u49 Z2514 49),(R Z6711 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,(R Z7642 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z459,(R Z4970 u76 76),Z459,Z459⟩,⟨(R Z1525 u22 22),(R (R Z6075 u40 40) u70 70),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2738 113),(R Z6885 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3680,(R Z7815 u118 118),Z3680,Z3680⟩⟩,⟨⟨Z694,Z5157,Z694,Z694⟩,⟨Z1871,(R Z6304 u85 85),Z1871,Z1871⟩,⟨Z2978,(R (R Z7080 u85 85) u118 118),Z2978,Z2978⟩,Z3880⟩,⟨⟨Z1037,(R Z5584 u124 124),Z1037,Z1037⟩,⟨(R Z2107 u42 42),(R Z6530 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7368 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,Z4376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4408 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,(R Z5606 u124 124),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6538,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3233 63),Z7396,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4811 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1371,(R Z5861 u107 107),Z1371,Z1371⟩,⟨(R u49 Z2520 49),(R Z6719 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3456,(R Z7650 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z480,(R Z4982 u76 76),Z480,Z480⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6086 u70 70) u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2765,(R Z6891 u70 70),Z2765,Z2765⟩,⟨Z3697,(R (R Z7830 u40 40) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R Z5163 u124 124),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z1896,(R Z6312 u85 85),Z1896,Z1896⟩,⟨(R Z2990 u42 42),(R Z7100 u40 40),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4616 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5704 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2295,Z6572,Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7450 u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4856,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1400,Z5942,Z1400,Z1400⟩,⟨(R u49 Z2544 49),(R Z6775 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,(R (R Z7690 u40 40) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5010 u76 76) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u88 Z1652 88),Z6124,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2829,(R (R Z6969 u70 70) u118 118),Z2829,Z2829⟩,Z3758⟩,⟨⟨(R u79 Z748 79),(R Z5192 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,Z6414,Z1930,Z1930⟩,⟨(R u127 Z3057 127),(R Z7122 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4039⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4728,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1274,(R Z5743 u112 112),Z1274,Z1274⟩,⟨Z2352,Z6618,Z2352,Z2352⟩,⟨(R u127 Z3299 127),(R (R Z7581 u40 40) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4899 u112 112) u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5992,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2621 113),Z6819,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3596,(R (R (R Z7728 u94 94) u110 110) u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u42 42),(R Z6164 u118 118),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6994 u40 40) u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3817⟩,⟨⟨(R u15 Z768 15),(R (R Z5497 u107 107) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,Z6458,Z1989,Z1989⟩,⟨(R u127 Z3151 127),(R Z7155 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4754,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1307,Z5810,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6690 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R Z7621 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z424 1),(R Z4955 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1501,(R (R Z6042 u70 70) u85 85),Z1501,Z1501⟩,⟨(R u100 Z2685 100),(R Z6861 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3637,(R (R Z7764 u110 110) u118 118),Z3637,Z3637⟩⟩,⟨⟨Z678,Z5126,Z678,Z678⟩,⟨(R u100 Z1851 100),Z6272,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2943 113),(R (R Z7033 u70 70) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5541,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u100 Z2063 100),(R (R Z6505 u40 40) u94 94),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3190,(R Z7341 u118 118),Z3190,Z3190⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4492 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1151 u24 24),(R (R Z5648 u112 112) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2171 106),Z6546,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3241 63),(R (R Z7423 u85 85) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z249,Z4823,Z249,Z249⟩,⟨Z1382,Z5867,Z1382,Z1382⟩,⟨(R u113 Z2527 113),(R (R Z6724 u40 40) u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R Z7667 u40 40),Z3463,Z3463⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4989 u76 76) u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6092 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u22 22),(R Z6920 u70 70),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3719,(R Z7840 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z727 15),(R Z5170 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1906,(R (R Z6336 u85 85) u110 110),Z1906,Z1906⟩,⟨(R u106 Z3008 106),(R Z7105 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3954⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4680 u107 107) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1251,(R Z5719 u107 107),Z1251,Z1251⟩,⟨Z2318,(R Z6588 u110 110),Z2318,Z2318⟩,⟨(R u63 Z3265 63),(R (R (R Z7470 u40 40) u85 85) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4871,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1404,Z5960,Z1404,Z1404⟩,⟨(R u113 Z2569 113),(R (R Z6782 u85 85) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3553,(R Z7696 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z568,(R (R Z5025 u76 76) u112 112),Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6130,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),(R Z6974 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩,⟨⟨(R u79 Z753 79),Z5443,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1934,Z6426,Z1934,Z1934⟩,⟨Z3086,(R Z7127 u94 94),Z3086,Z3086⟩,(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4737 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1286 u81 81),(R Z5749 u112 112),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2362,(R (R Z6639 u40 40) u110 110),Z2362,Z2362⟩,⟨Z3320,(R Z7587 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u88 Z385 88),(R Z4906 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6008,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2635 113),(R Z6829 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3604,(R (R Z7732 u94 94) u118 118),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5056 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1785,(R Z6236 u85 85),Z1785,Z1785⟩,⟨(R u88 Z2903 88),(R Z7000 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3827⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5506 u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2006,(R Z6468 u40 40),Z2006,Z2006⟩,⟨(R u127 Z3162 127),(R (R Z7168 u110 110) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4760,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u82 Z1323 82),Z5815,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6696 u110 110) u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3399,Z7631,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z440 65),(R Z4961 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,(R Z6054 u70 70),Z1507,Z1507⟩,⟨(R u49 Z2705 49),(R Z6868 u40 40),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3644,(R Z7768 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z685,(R Z5136 u124 124),Z685,Z685⟩,⟨(R u100 Z1856 100),(R Z6286 u118 118),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2955 113),(R Z7057 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩,⟨⟨(R Z969 u81 81),Z5558,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2080 u112 112),(R (R Z6519 u94 94) u110 110),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3196,(R Z7350 u94 94),Z3196,Z3196⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1181 u85 85),(R Z5659 u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2182 106),Z6559,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3249 127),(R (R Z7434 u85 85) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z262,Z4840,Z262,Z262⟩,⟨Z1392,(R (R Z5871 u112 112) u124 124),Z1392,Z1392⟩,⟨(R u113 Z2532 113),(R Z6730 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R Z7672 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4998 u76 76) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1619,(R Z6098 u70 70),Z1619,Z1619⟩,⟨(R u63 Z2808 63),(R Z6929 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3735,(R Z7852 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z735 15),Z5184,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1917,(R Z6346 u85 85),Z1917,Z1917⟩,⟨(R Z3013 u124 124),(R Z7111 u40 40),(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4696 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R Z5723 u124 124),Z1259,Z1259⟩,⟨Z2340,(R Z6595 u118 118),Z2340,Z2340⟩,⟨(R u63 Z3269 63),(R (R (R Z7484 u85 85) u110 110) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1408 20),Z5980,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2594,(R Z6792 u85 85),Z2594,Z2594⟩,⟨Z3561,(R (R Z7712 u40 40) u94 94),Z3561,Z3561⟩⟩,⟨⟨Z586,(R (R Z5034 u76 76) u124 124),Z586,Z586⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6143 u40 40),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),(R (R Z6980 u70 70) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3771⟩,⟨⟨(R u15 Z760 15),Z5461,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,Z6440,Z1944,Z1944⟩,⟨(R Z3096 u44 44),Z7134,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4742 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1291,Z5791,Z1291,Z1291⟩,⟨(R Z2369 u42 42),(R (R Z6648 u40 40) u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3326,(R Z7595 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z406,(R Z4913 u76 76),Z406,Z406⟩,⟨Z1464,Z6026,Z1464,Z1464⟩,⟨Z2652,(R (R Z6835 u94 94) u110 110),Z2652,Z2652⟩,⟨Z3616,Z7745,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z657 79),Z5103,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),Z6248,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,(R (R Z7016 u40 40) u70 70),Z2912,Z2912⟩,Z3832⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5519 u124 124),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2025,(R Z6486 u118 118),Z2025,Z2025⟩,⟨(R u127 Z3166 127),(R Z7295 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4136⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4767,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u82 Z1334 82),(R Z5828 u112 112),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u49 Z2509 49),(R Z6704 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R (R Z7639 u94 94) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z450 65),(R Z4965 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,(R Z6062 u70 70),Z1516,Z1516⟩,⟨(R u49 Z2713 49),(R Z6881 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3665,(R (R Z7801 u40 40) u118 118),Z3665,Z3665⟩⟩,⟨⟨Z690,Z5145,Z690,Z690⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6298 u85 85),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2966,(R Z7072 u85 85),Z2966,Z2966⟩,Z3875⟩,⟨⟨(R u20 Z990 20),(R Z5579 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2099,(R (R Z6526 u94 94) u118 118),Z2099,Z2099⟩,⟨Z3201,(R Z7358 u110 110),Z3201,Z3201⟩,(R Z4363 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4544,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1218 88),(R Z5678 u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2205,(R Z6564 u118 118),Z2205,Z2205⟩,⟨(R u127 Z3253 127),(R (R (R Z7442 u85 85) u94 94) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4850,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u20 Z1396 20),Z5906,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6744 u110 110),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3521,Z7686,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z518 15),(R Z5004 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1630 u24 24),Z6108,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2820 63),(R (R Z6960 u70 70) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3745⟩,⟨⟨(R u79 Z744 79),(R (R Z5188 u112 112) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1922,(R Z6408 u94 94),Z1922,Z1922⟩,⟨(R u63 Z3024 63),(R Z7118 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4712 u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1265,(R Z5730 u124 124),Z1265,Z1265⟩,⟨(R Z2345 u110 110),Z6600,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3273 63),Z7575,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z349,(R Z4894 u112 112),Z349,Z349⟩,⟨(R u20 Z1412 20),(R Z5986 u94 94),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2598 49),(R Z6814 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R (R Z7717 u40 40) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5047 u76 76) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z6156 u110 110),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2870,(R (R Z6989 u70 70) u94 94),Z2870,Z2870⟩,Z3810⟩,⟨⟨(R u15 Z764 15),(R Z5479 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R Z6452 u94 94),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨(R u63 Z3127 63),Z7144,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4748 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1298,(R Z5806 u107 107),Z1298,Z1298⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3375,(R Z7615 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4919 u76 76) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6031 u70 70),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u20 Z2662 20),Z6840,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3620,(R Z7751 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z669,Z5114,Z669,Z669⟩,⟨(R u100 Z1845 100),Z6256,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2929 49),(R (R Z7021 u40 40) u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3848⟩,⟨⟨(R u20 Z922 20),Z5531,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z2057 100),(R Z6494 u94 94),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3185,(R Z7321 u94 94),Z3185,Z3185⟩,(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4807 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1364,(R (R Z5853 u107 107) u112 112),Z1364,Z1364⟩,⟨(R u49 Z2515 49),(R Z6712 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z7644,Z3437,Z3437⟩⟩,⟨⟨Z460,(R (R Z4975 u76 76) u112 112),Z460,Z460⟩,⟨(R Z1526 u22 22),(R (R Z6076 u40 40) u70 70),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2743 113),(R (R Z6886 u70 70) u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3683,(R (R Z7819 u40 40) u110 110),Z3683,Z3683⟩⟩,⟨⟨Z695,(R Z5159 u107 107),Z695,Z695⟩,⟨Z1873,(R (R Z6306 u85 85) u94 94),Z1873,Z1873⟩,⟨(R Z2986 u42 42),(R Z7081 u85 85),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3881⟩,⟨⟨(R Z1046 u22 22),(R Z5586 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2108 u42 42),(R Z6532 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7377 u40 40),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4420,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1142,Z5607,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6540,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3234 63),(R (R Z7412 u85 85) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4812,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R Z5863 u112 112),Z1375,Z1375⟩,⟨(R u49 Z2524 49),(R (R Z6720 u70 70) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7653 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4985 u76 76) u107 107),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6087 u70 70) u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2767,(R (R Z6894 u40 40) u70 70),Z2767,Z2767⟩,⟨Z3701,(R Z7831 u40 40),Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z5164,(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z1899,(R Z6316 u85 85),Z1899,Z1899⟩,⟨(R Z2991 u42 42),Z7101,(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R Z3898 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4636 u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1235,(R Z5705 u124 124),Z1235,Z1235⟩,⟨Z2300,(R Z6576 u40 40),Z2300,Z2300⟩,⟨(R u127 Z3258 127),(R (R Z7451 u85 85) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4857 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,(R Z5954 u70 70),Z1401,Z1401⟩,⟨(R u49 Z2546 49),(R Z6777 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3538,(R (R Z7693 u94 94) u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z550 79),(R Z5011 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1655 u94 94),(R Z6125 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2834 127),(R Z6970 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩,⟨⟨(R u79 Z749 79),(R Z5427 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1931,Z6416,Z1931,Z1931⟩,⟨(R u127 Z3062 127),(R (R Z7124 u94 94) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4732 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1282 u81 81),(R Z5745 u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2356,Z6628,Z2356,Z2356⟩,⟨Z3317,(R (R Z7584 u94 94) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4900 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5996,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2622 113),(R Z6822 u40 40),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3598,(R (R Z7729 u94 94) u110 110),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5053 u76 76) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z6166,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6997 u70 70) u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3820⟩,⟨⟨(R u79 Z786 79),(R Z5501 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1990,Z6460,Z1990,Z1990⟩,⟨(R u127 Z3152 127),(R (R Z7156 u40 40) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4109 u76 76)⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4756,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u82 Z1316 82),(R Z5811 u112 112),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6691 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3394,(R (R Z7628 u110 110) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u1 Z426 1),(R Z4957 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,(R (R Z6044 u70 70) u85 85),Z1503,Z1503⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6865 u40 40) u110 110),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3639,(R Z7765 u110 110),Z3639,Z3639⟩⟩,⟨⟨Z682,Z5127,Z682,Z682⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6280 u110 110),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2947 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3862⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5554,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u100 Z2068 100),(R (R Z6506 u40 40) u94 94),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3191,Z7342,Z3191,Z3191⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4496,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1154 u24 24),(R Z5650 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6548,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3245 63),(R (R Z7427 u40 40) u85 85),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z251,(R Z4824 u124 124),Z251,Z251⟩,⟨Z1388,(R Z5868 u124 124),Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R (R Z6727 u70 70) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3464,(R (R Z7669 u40 40) u110 110),Z3464,Z3464⟩⟩,⟨⟨(R Z485 u42 42),(R Z4990 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6094 u70 70) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2777 u22 22),(R (R Z6921 u70 70) u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3722,(R Z7842 u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z728 15),Z5171,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1907,(R Z6338 u85 85),Z1907,Z1907⟩,⟨Z3009,Z7106,Z3009,Z3009⟩,(R Z3958 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4684 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z5720,Z1254,Z1254⟩,⟨Z2319,Z6590,Z2319,Z2319⟩,⟨(R u63 Z3266 63),(R (R Z7471 u40 40) u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4872 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u20 Z1405 20),Z5968,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6783 u85 85),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3557,(R (R Z7698 u40 40) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z576,(R Z5026 u76 76),Z576,Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),(R (R Z6975 u40 40) u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩,⟨⟨(R u79 Z754 79),Z5453,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1941,Z6428,Z1941,Z1941⟩,⟨(R Z3092 u44 44),Z7128,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4738 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1287 u81 81),(R Z5750 u124 124),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2363,(R (R Z6640 u40 40) u110 110),Z2363,Z2363⟩,⟨Z3323,(R Z7590 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u88 Z396 88),(R Z4909 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z6016 u110 110),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2636 113),(R Z6831 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7739 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z647 79),Z5090,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),Z6242,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u88 Z2904 88),(R (R Z7009 u40 40) u70 70),(R u88 Z2904 88),(R u88 Z2904 88)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5508 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2007,Z6470,Z2007,Z2007⟩,⟨(R u127 Z3163 127),(R Z7169 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4763,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1324,(R Z5816 u124 124),Z1324,Z1324⟩,⟨(R Z2477 u44 44),(R Z6700 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3412,(R Z7632 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4962 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R Z6056 u70 70),Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R Z6878 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R Z7793 u110 110),Z3649,Z3649⟩⟩,⟨⟨Z686,Z5137,Z686,Z686⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6288 u118 118),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2956 113),(R Z7066 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩,⟨⟨(R u20 Z978 20),(R Z5562 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2083,(R Z6522 u94 94),Z2083,Z2083⟩,⟨Z3197,(R (R Z7351 u94 94) u118 118),Z3197,Z3197⟩,(R Z4356 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4520,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5661 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6560,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3250 127),(R (R (R Z7437 u40 40) u85 85) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z269,Z4841,Z269,Z269⟩,⟨Z1393,(R Z5872 u124 124),Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z6735,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3512,(R (R Z7683 u110 110) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z512,(R (R Z5000 u76 76) u124 124),Z512,Z512⟩,⟨(R Z1627 u24 24),(R Z6099 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2811 63),(R (R Z6936 u70 70) u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3737⟩,⟨⟨(R u15 Z741 15),(R Z5185 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1918,(R Z6348 u85 85),Z1918,Z1918⟩,⟨Z3018,(R Z7114 u110 110),Z3018,Z3018⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4704 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1260,Z5724,Z1260,Z1260⟩,⟨(R Z2342 u110 110),(R Z6596 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3270 63),(R (R Z7485 u85 85) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4890 u107 107) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1409 20),Z5982,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2595 49),(R Z6807 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3575,(R (R (R Z7714 u40 40) u94 94) u110 110),Z3575,Z3575⟩⟩,⟨⟨(R Z587 u44 44),(R Z5035 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6144 u40 40),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,(R (R Z6982 u70 70) u94 94),Z2855,Z2855⟩,Z3773⟩,⟨⟨(R u15 Z761 15),(R Z5462 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1951,(R Z6444 u118 118),Z1951,Z1951⟩,⟨(R Z3097 u44 44),(R Z7135 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4077 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4745 u76 76) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,(R Z5792 u112 112),Z1292,Z1292⟩,⟨(R Z2370 u42 42),(R Z6650 u40 40),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3327,Z7596,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z408 1),(R Z4916 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1470,Z6027,Z1470,Z1470⟩,⟨(R u20 Z2654 20),(R Z6836 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3617,(R Z7746 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z658 79),Z5104,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1797 100),(R Z6250 u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2920 49),(R (R (R Z7018 u40 40) u70 70) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5521,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2027,(R Z6488 u118 118),Z2027,Z2027⟩,⟨Z3175,(R (R Z7296 u85 85) u94 94),Z3175,Z3175⟩,Z4140⟩⟩,⟨⟨⟨Z194,Z4799,Z194,Z194⟩,⟨(R Z1337 u94 94),(R Z5832 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2510 49),Z6706,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R Z7640 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z452 65),(R Z4966 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1519,(R Z6063 u70 70),Z1519,Z1519⟩,⟨(R u49 Z2717 49),Z6882,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3666,(R Z7812 u110 110),Z3666,Z3666⟩⟩,⟨⟨Z691,(R Z5146 u124 124),Z691,Z691⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6300 u85 85),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2972,(R (R Z7075 u40 40) u85 85),Z2972,Z2972⟩,Z3878⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R Z5581 u112 112),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z6527 u94 94) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3203,(R Z7360 u118 118),Z3203,Z3203⟩,(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4548 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5679,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2210 u44 44),Z6566,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7443 u85 85) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4851,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1397,Z5915,Z1397,Z1397⟩,⟨Z2541,(R Z6746 u118 118),Z2541,Z2541⟩,⟨Z3522,(R Z7687 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5006 u76 76) u107 107),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1631 u24 24),(R Z6112 u85 85),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2821 63),(R Z6961 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3746⟩,⟨⟨(R u79 Z745 79),(R Z5189 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z6410,Z1923,Z1923⟩,⟨(R u63 Z3025 63),(R Z7119 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4032⟩⟩,⟨⟨⟨Z88,(R (R Z4716 u112 112) u124 124),Z88,Z88⟩,⟨Z1267,(R (R Z5739 u107 107) u112 112),Z1267,Z1267⟩,⟨Z2347,(R Z6604 u40 40),Z2347,Z2347⟩,⟨(R u63 Z3274 63),Z7577,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z353,(R Z4896 u124 124),Z353,Z353⟩,⟨Z1413,(R Z5988 u94 94),Z1413,Z1413⟩,⟨(R u49 Z2606 49),(R Z6816 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3591,(R (R Z7719 u94 94) u110 110),Z3591,Z3591⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5049 u76 76) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6158,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2880 u40 40),(R (R (R Z6990 u70 70) u94 94) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3813⟩,⟨⟨(R u15 Z765 15),(R Z5484 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z6454,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u63 Z3128 63),(R Z7148 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z4749 u76 76) u124 124),Z139,Z139⟩,⟨Z1300,(R Z5807 u112 112),Z1300,Z1300⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6668 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3376,(R (R Z7616 u40 40) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z420 1),(R Z4920 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6032 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u20 Z2665 20),(R Z6841 u40 40),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3632,(R (R Z7752 u40 40) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z671,Z5115,Z671,Z671⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6260,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2930 49),(R Z7024 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3849⟩,⟨⟨(R u20 Z924 20),Z5533,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2059,(R Z6495 u94 94),Z2059,Z2059⟩,⟨Z3186,(R Z7325 u40 40),Z3186,Z3186⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4808,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1366,(R (R Z5857 u107 107) u112 112),Z1366,Z1366⟩,⟨(R u49 Z2516 49),(R Z6713 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3451,(R Z7645 u40 40),Z3451,Z3451⟩⟩,⟨⟨Z462,(R Z4976 u76 76),Z462,Z462⟩,⟨Z1553,(R Z6078 u70 70),Z1553,Z1553⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6888 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3684,(R (R Z7827 u40 40) u110 110),Z3684,Z3684⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5160,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1885,(R (R Z6308 u85 85) u94 94),Z1885,Z1885⟩,⟨Z2987,Z7095,Z2987,Z2987⟩,Z3882⟩,⟨⟨(R Z1048 u22 22),Z5587,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2115 106),Z6534,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R Z7381 u40 40) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4452,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,(R Z5621 u112 112),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6543 u40 40),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3237 63),(R (R Z7416 u40 40) u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4815,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1376,(R (R Z5864 u112 112) u124 124),Z1376,Z1376⟩,⟨(R u113 Z2525 113),(R Z6721 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R Z7663 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4987 u76 76) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6088 u70 70) u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2774,(R (R Z6899 u70 70) u118 118),Z2774,Z2774⟩,⟨Z3703,(R (R Z7832 u40 40) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R Z5166 u107 107),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z1901,(R Z6320 u85 85),Z1901,Z1901⟩,⟨Z2998,(R Z7103 u110 110),Z2998,Z2998⟩,Z3914⟩⟩,⟨⟨⟨Z35,(R Z4644 u124 124),Z35,Z35⟩,⟨Z1236,(R Z5707 u124 124),Z1236,Z1236⟩,⟨Z2302,Z6580,Z2302,Z2302⟩,⟨(R u127 Z3261 127),(R Z7452 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4858,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1402 20),(R Z5956 u70 70),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2547 49),Z6778,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,(R Z7694 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5023 u76 76) u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z6127 u94 94),Z1659,Z1659⟩,⟨(R u127 Z2837 127),(R (R Z6971 u70 70) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩,⟨⟨(R u79 Z750 79),(R Z5429 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1932,Z6418,Z1932,Z1932⟩,⟨Z3073,(R Z7125 u94 94),Z3073,Z3073⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4733 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1283 u81 81),(R Z5747 u112 112),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2357,(R Z6631 u40 40),Z2357,Z2357⟩,⟨Z3318,(R Z7585 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4901 u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6000,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2624 113),Z6826,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3601,(R (R Z7730 u94 94) u118 118),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5054 u76 76) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z6168,Z1765,Z1765⟩,⟨(R u88 Z2892 88),(R Z6998 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3823⟩,⟨⟨(R u79 Z787 79),(R Z5503 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2001 u40 40),Z6462,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3153 127),(R Z7157 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4111 u76 76)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4757,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1318,(R (R Z5812 u112 112) u124 124),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6692 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R Z7629 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z434 65),(R Z4958 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,(R Z6050 u70 70),Z1504,Z1504⟩,⟨Z2700,(R Z6866 u40 40),Z2700,Z2700⟩,⟨Z3641,(R Z7766 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z683,Z5129,Z683,Z683⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6282,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2952 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5555 u112 112),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u100 Z2069 100),(R (R Z6507 u40 40) u94 94),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3194,(R Z7343 u94 94),Z3194,Z3194⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4500 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1161 88),(R Z5652 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6556 u110 110),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3247 63),(R Z7431 u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z258,(R Z4836 u124 124),Z258,Z258⟩,⟨Z1389,(R (R Z5869 u112 112) u124 124),Z1389,Z1389⟩,⟨(R u113 Z2530 113),(R Z6728 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7670 u40 40),Z3465,Z3465⟩⟩,⟨⟨(R u106 Z503 106),(R Z4991 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1606,(R (R Z6095 u70 70) u118 118),Z1606,Z1606⟩,⟨(R Z2778 u22 22),(R Z6922 u70 70),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3724,(R (R Z7849 u110 110) u118 118),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5179 u107 107) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R Z6340 u85 85),Z1912,Z1912⟩,⟨(R u106 Z3010 106),(R Z7107 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4688 u107 107) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1256,(R Z5721 u112 112),Z1256,Z1256⟩,⟨Z2338,Z6591,Z2338,Z2338⟩,⟨(R u63 Z3267 63),(R (R (R Z7472 u40 40) u85 85) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4873,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1406,(R Z5970 u85 85),Z1406,Z1406⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6786 u40 40) u85 85),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3559,(R (R Z7708 u94 94) u110 110),Z3559,Z3559⟩⟩,⟨⟨Z577,(R (R Z5027 u76 76) u124 124),Z577,Z577⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z6978 u70 70) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3764⟩,⟨⟨(R u79 Z757 79),Z5455,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,(R Z6436 u110 110),Z1942,Z1942⟩,⟨(R Z3094 u44 44),(R Z7130 u40 40),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4739 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1288,Z5751,Z1288,Z1288⟩,⟨Z2364,(R Z6644 u40 40),Z2364,Z2364⟩,⟨Z3324,(R Z7593 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u88 Z398 88),(R Z4910 u76 76),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1447,Z6018,Z1447,Z1447⟩,⟨Z2645,(R (R Z6832 u40 40) u94 94),Z2645,Z2645⟩,⟨Z3614,(R Z7741 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z648 79),Z5093,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1787 u36 36),Z6244,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u88 Z2905 88),(R (R Z7012 u70 70) u110 110),(R u88 Z2905 88),(R u88 Z2905 88)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5509,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,Z6472,Z2015,Z2015⟩,⟨(R u127 Z3164 127),Z7171,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4764 u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u82 Z1328 82),(R (R Z5824 u107 107) u112 112),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z2478 u40 40),(R Z6702 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3415,(R Z7633 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z447 65),(R Z4963 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1512,(R (R Z6058 u70 70) u94 94),Z1512,Z1512⟩,⟨(R u49 Z2707 49),(R (R Z6879 u110 110) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z7796 u118 118),Z3651,Z3651⟩⟩,⟨⟨Z688,Z5139,Z688,Z688⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6290,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2958 113),(R Z7070 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩,⟨⟨(R u20 Z979 20),(R Z5564 u124 124),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2095,(R Z6524 u94 94),Z2095,Z2095⟩,⟨Z3198,(R Z7352 u94 94),Z3198,Z3198⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5662,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2203,(R Z6562 u118 118),Z2203,Z2203⟩,⟨(R u127 Z3251 127),(R (R (R Z7440 u85 85) u94 94) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4847 u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,Z5882,Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R Z6737 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3515,(R Z7684 u110 110),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z513 15),(R Z5001 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1628 u24 24),(R Z6100 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2814 63),(R (R (R Z6939 u40 40) u70 70) u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩,⟨⟨(R u79 Z742 79),Z5186,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1919,Z6402,Z1919,Z1919⟩,⟨(R u63 Z3019 63),(R Z7116 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4008⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4708,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1262,(R Z5728 u112 112),Z1262,Z1262⟩,⟨(R Z2343 u110 110),Z6598,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3271 63),(R (R Z7488 u85 85) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4891 u107 107),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1410,Z5984,Z1410,Z1410⟩,⟨(R u49 Z2596 49),Z6808,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3578,(R (R Z7715 u40 40) u94 94),Z3578,Z3578⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5044 u76 76) u107 107),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,(R (R (R Z6985 u40 40) u70 70) u94 94),Z2859,Z2859⟩,Z3774⟩,⟨⟨(R u15 Z762 15),Z5463,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6448,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3124,Z7136,Z3124,Z3124⟩,(R Z4079 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4746 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1294,(R Z5802 u107 107),Z1294,Z1294⟩,⟨(R Z2373 u42 42),(R Z6651 u40 40),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3352,(R Z7612 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4917 u76 76) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1471,Z6028,Z1471,Z1471⟩,⟨(R u20 Z2656 20),(R (R Z6837 u94 94) u118 118),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3618,(R Z7748 u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z659 79),Z5106,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1798 100),(R Z6252 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2921 49),(R (R Z7019 u40 40) u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3845⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5523,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2028,Z6490,Z2028,Z2028⟩,⟨Z3177,(R (R Z7300 u40 40) u85 85),Z3177,Z3177⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4804,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R Z5834 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2511 49),Z6708,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R (R Z7641 u94 94) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z455,(R Z4968 u76 76),Z455,Z455⟩,⟨(R Z1521 u22 22),(R Z6064 u70 70),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2719 49),(R Z6883 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3668,(R (R Z7813 u110 110) u118 118),Z3668,Z3668⟩⟩,⟨⟨Z693,Z5147,Z693,Z693⟩,⟨(R u100 Z1867 100),(R Z6302 u85 85),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2976,(R (R Z7078 u85 85) u110 110),Z2976,Z2976⟩,Z3879⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z5582 u112 112) u124 124),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z6528 u94 94) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7363 u40 40),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4600 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5701,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2212 u44 44),Z6567,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z7446 u40 40) u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z300,(R Z4853 u107 107),Z300,Z300⟩,⟨Z1398,Z5918,Z1398,Z1398⟩,⟨(R u49 Z2542 49),Z6747,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,(R Z7688 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5008 u76 76) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u88 Z1649 88),Z6120,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2824 63),(R (R Z6964 u40 40) u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3747⟩,⟨⟨(R u79 Z746 79),(R Z5190 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1924,Z6411,Z1924,Z1924⟩,⟨(R u63 Z3030 63),(R Z7120 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4720 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1268,(R (R Z5741 u107 107) u124 124),Z1268,Z1268⟩,⟨Z2350,Z6608,Z2350,Z2350⟩,⟨(R u127 Z3292 127),(R Z7578 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z354,Z4897,Z354,Z354⟩,⟨(R u20 Z1414 20),Z5990,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2608 49),Z6817,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3593,(R Z7720 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z618,(R Z5050 u76 76),Z618,Z618⟩,⟨(R Z1735 u36 36),Z6160,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6991 u70 70) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3814⟩,⟨⟨(R u15 Z766 15),(R Z5486 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),Z6455,(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨(R u63 Z3138 63),(R Z7150 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4750 u76 76),Z141,Z141⟩,⟨Z1301,Z5808,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6670,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z7617 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z421 1),(R Z4952 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1496 u94 94),(R Z6038 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2668 u36 36),(R Z6844 u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,(R Z7753 u40 40),Z3633,Z3633⟩⟩,⟨⟨Z676,Z5118,Z676,Z676⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6264,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u49 Z2932 49),(R (R Z7031 u70 70) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩,⟨⟨Z943,(R Z5538 u112 112),Z943,Z943⟩,⟨Z2060,(R Z6496 u94 94),Z2060,Z2060⟩,⟨Z3188,(R Z7332 u94 94),Z3188,Z3188⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4809 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1369,(R (R Z5859 u107 107) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2517 49),(R Z6715 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3452,(R Z7648 u110 110),Z3452,Z3452⟩⟩,⟨⟨Z470,(R (R Z4977 u76 76) u124 124),Z470,Z470⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6079 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2756,(R Z6889 u70 70),Z2756,Z2756⟩,⟨Z3686,(R (R (R Z7828 u40 40) u110 110) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5161 u112 112),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1893,(R Z6310 u85 85),Z1893,Z1893⟩,⟨(R Z2988 u42 42),(R Z7096 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3883⟩,⟨⟨Z1049,Z5589,Z1049,Z1049⟩,⟨(R u106 Z2116 106),Z6535,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z7392 u110 110),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩,(R Z4400 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22730 ok22730)
