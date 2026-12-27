import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s36182 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522841) (lf 9002776810074652622884) (lf 90119)) (node (lf 778263) (lf 13825761358) (lf 778263) (lf 778263)) (node (lf 56630151028807) (lf 1134999473396187176) (lf 56630151028807) (lf 56630151028807)) (node (lf 942183) (lf 990873288258060308) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3211591) (lf 7674737340853250474026) (lf 13624500363)) (node (lf 8486322021408760414342) (lf 684626313029550096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967751) (lf 11677532206) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712016041) (lf 120952655151152) (lf 16712016041) (lf 16712016041))) (node (node (lf 3422773267) (lf 3252619) (lf 8117513262709334491216) (lf 3422773267)) (node (lf 103915460059277) (lf 8265105194513416765456) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308438262509879316) (lf 123159932829786) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028083) (lf 1044949469739343952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 828750302635278484) (lf 13087506460) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11511308765289750265880) (lf 8264916049926136627228) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 9298140911126400680014) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 7674692288364302270476) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335443) (lf 3260709) (lf 7674692301558441803812) (lf 1335443)) (node (lf 6509830173) (lf 963877534855512118) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 7822203208151649861676) (lf 7047028807) (lf 7047028807)) (node (lf 1925283) (lf 1004411579561197604) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 3211601) (lf 936852081955274800) (lf 95117487743109)) (node (lf 57728185999397) (lf 756683907336044560) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523123217) (lf 1008901980485681198) (lf 44535523123217) (lf 44535523123217)) (node (lf 1925293) (lf 1099000916571226162) (lf 1925293) (lf 1925293))) (node (node (lf 1243008891927830546) (lf 3441023) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 96218677297294) (lf 9150341748868272947224) (lf 96218677297294) (lf 96218677297294)) (node (lf 12618104422856248573974) (lf 119852807848008) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 6051198665889813790732) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 92369916067880) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 85767007830044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 122609640030271) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 8560226075896518934540) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 765703199339659302) (lf 13355835527)) (node (lf 352291) (lf 123156241842248) (lf 352291) (lf 352291)) (node (lf 12175328519692063703115) (lf 7600878308063751618604) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16443547813) (lf 1004403883113906214) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745239183) (lf 3490135) (lf 1098993765584617520) (lf 11745239183)) (node (lf 1400875) (lf 7600842263873569800208) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 119859250413626) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 936852082962071612) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 107212048007184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11289920815357025861650) (lf 117657945423896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950549) (lf 1135026961187029064) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259417144) (lf 7748371178268217606156) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127537679366701088780) (lf 94568939323436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 774711499716657192) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 891789698409218060) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 828743699055116308) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1188989886728962054) (lf 3211577) (lf 7674755353052736733222) (lf 1188989886728962054)) (node (lf 1026915284114751620) (lf 1135020368882270286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167996941) (lf 7822347323339725979692) (lf 5167996941) (lf 5167996941)) (node (lf 9076870068535266164902) (lf 945849386612178986) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436219409) (lf 3514795) (lf 7674755370644922777670) (lf 5436219409)) (node (lf 1417261) (lf 954842291477479440) (lf 1417261) (lf 1417261)) (node (lf 133605361344659) (lf 15033172044) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 1098987168514957382) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957911) (lf 7896134288639582126104) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 1008926169741606988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 828739301008605196) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 878301994572759086) (lf 121506572181645) (lf 121506572181645)) (node (lf 1540280) (lf 117659019165736) (lf 1540280) (lf 1540280)) (node (lf 1843297) (lf 1004393986301149204) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 9002956945263654748180) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 891802890870849572) (lf 1106053)) (node (lf 1319055) (lf 14362894422) (lf 1319055) (lf 1319055)) (node (lf 12027664488512367419398) (lf 1008898681950797864) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13060808272824844976162) (lf 1098959680724000788) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 24740957921293) (lf 3195211) (lf 9002947950159027896362) (lf 24740957921293)) (node (lf 31338833174565) (lf 6420169578360718196752) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 117659421818926) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255266891) (lf 134148203995184) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403094675) (lf 3506553) (lf 9003056057440805912656) (lf 10403094675)) (node (lf 12684992677) (lf 9298167898639304491024) (lf 12684992677) (lf 12684992677)) (node (lf 134705007206611) (lf 138553498501216) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 990907373118521426) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959660571) (lf 954870333855924252) (lf 3959660571) (lf 3959660571)) (node (lf 101717107875993) (lf 783712102170083356) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555816989) (lf 8265105231896812109908) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025498824769596) (lf 9002857861673805905932) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 8560181053094384680996) (lf 11074117765)) (node (lf 10805813401) (lf 927848738104918074) (lf 10805813401) (lf 10805813401)) (node (lf 7047094345) (lf 102266124582956) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 1004417077119418404) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3162451) (lf 990900775847247920) (lf 774698310208405636)) (node (lf 7046832169) (lf 9297915697060171284496) (lf 7046832169) (lf 7046832169)) (node (lf 53331750395921) (lf 12214435894) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980418733) (lf 1004413779926663224) (lf 16980418733) (lf 16980418733))) (node (node (lf 1243039678521868309) (lf 13086818339) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 26941189365801) (lf 7600833261072361553944) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650887) (lf 954876376337989704) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 7453151215494289850380) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 954870334661230632) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 954848888547278876) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 738667311078342668) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 8560280119092047478796) (lf 1007727) (lf 1007727)))) (node (node (node (lf 891803995751956615) (lf 3211569) (lf 846767993437683750) (lf 891803995751956615)) (node (lf 1400995) (lf 116559171977292) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694858) (lf 8264979109117012951084) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7047274567) (lf 1004418176765280294) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 3440987) (lf 8117504239017405317170) (lf 11745222791)) (node (lf 102816082665643) (lf 9664266256) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470512453668972429395) (lf 622664) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16040927441) (lf 1004423675799896124) (lf 16040927441) (lf 16040927441))) (node (node (lf 5838675991) (lf 963877532305375248) (lf 5838675991) (lf 5838675991)) (node (lf 133603213598867) (lf 138548666662936) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354475983060) (lf 981897974504865868) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130793) (lf 6272640659568023879692) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736230924) (lf 927848737165393964) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 7895981175048344272936) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 936825694683004940) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 990873288056373268) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 3440955) (lf 9002947947960004640806) (lf 5033271307)) (node (lf 88859811120685952419553314) (lf 1135023667417153620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241755149) (lf 9150512896649229615148) (lf 6241755149) (lf 6241755149)) (node (lf 57731273269289) (lf 1098971775352168490) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 87970662170764) (lf 3260771) (lf 8117513257211776352326) (lf 87970662170764)) (node (lf 33538124898341) (lf 1134986279256653840) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206032956583854226) (lf 117661569302606) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 945866978798223434) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825410071) (lf 927848735823216664) (lf 3825410071) (lf 3825410071)) (node (lf 135801968418983) (lf 8043744270026546003992) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1135030259721961548) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 936825693676109836) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117288054694580748428) (lf 927848737299611694) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 138549740404776) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600452128) (lf 801722103908155412) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260685) (lf 6272640672762163413028) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1098968476816900132) (lf 1597573)) (node (lf 1826971) (lf 16643981347) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 9298086847040151207976) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 1004396186398179364) (lf 1876163) (lf 1876163))) (node (node (lf 9887652997286160605194) (lf 3391821) (lf 936846584397054000) (lf 9887652997286160605194)) (node (lf 57727649128487) (lf 8264843985735028801552) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 138550143057966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1925323) (lf 936846585403932722) (lf 1925323) (lf 1925323))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 702645109854011416) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 1008906378532192310) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461982863572) (lf 1098993765584724050) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6107127819) (lf 1135014318951071772) (lf 6107127819) (lf 6107127819)) (node (lf 16711622809) (lf 10469605404) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605901) (lf 9298140915524447191126) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980598973) (lf 9002902897670079692812) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 122887) (lf 3326247) (lf 9002920925262728740900) (lf 122887)) (node (lf 10805780625) (lf 1135014320964337722) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 116559775957036) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 1004423674189283364) (lf 958565) (lf 958565))) (node (node (lf 1171471) (lf 3293523) (lf 990902974870536240) (lf 1171471)) (node (lf 128105521160359) (lf 774698305845559312) (lf 128105521160359) (lf 128105521160359)) (node (lf 12396576851988690042896) (lf 119858981978166) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449731119) (lf 990893079467360312) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321931657349) (lf 878296495001272336) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369121227842879528) (lf 95667712540696) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 118211661586583) (lf 963886874261880904) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 6125057699778824273932) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477269) (lf 1135014319756378152) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001260109979) (lf 1134992876326453276) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218715) (lf 765688908842614796) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 8560027921910960783380) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4899151879) (lf 3162419) (lf 945847186716229670) (lf 4899151879)) (node (lf 1315075283132653602) (lf 119859854393420) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1053962173398212802) (lf 1008900880974020652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577798375) (lf 1044957720237375526) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3277149) (lf 8117477220718175928376) (lf 1187857)) (node (lf 129205167038635) (lf 117657408552976) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470512453668972421138) (lf 14630469704) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7852679251) (lf 1004413780866187334) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 1135014318145765392) (lf 10268893331) (lf 10268893331)) (node (lf 1089973376418857106) (lf 1008889885857742872) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354475983000) (lf 963886874261880908) (lf 136354475983000) (lf 136354475983000)) (node (lf 136905641238713) (lf 8560036924712169029644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386186381) (lf 981891932693938220) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091053) (lf 783718698971414568) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 1004423672578670604) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 7674737328758622568468) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 846770192460939306) (lf 9597722763)) (node (lf 96218610196615) (lf 1008923977362178134) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 8265105209906579554348) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282128667113555558440) (lf 122608834625584) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114359947894926) (lf 3211625) (lf 8117504252211544850506) (lf 114359947894926)) (node (lf 26941055082509) (lf 981863889644388368) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327672045651) (lf 138552290541646) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867109) (lf 1044946171204460618) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330428900450345598996) (lf 1008913529116033048) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1107986675685179542) (lf 92369446043676) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 8265096221399022469198) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 6936777489418304241676) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615890572) (lf 12215148598) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6778626121) (lf 837761894499958824) (lf 6778626121) (lf 6778626121)) (node (lf 15101305041) (lf 891794096455729172) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 7674593222366639472676) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 8117396144929766834212) (lf 1597575)) (node (lf 999887088542466190) (lf 16913031292) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035941177349128326) (lf 9298167911833444024360) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892547) (lf 828752497765449764) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720907) (lf 3457359) (lf 990893079265738800) (lf 86321394720907)) (node (lf 31339370061861) (lf 92368640737296) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523156041) (lf 963865983540854830) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250187) (lf 1004423675128807474) (lf 16846250187) (lf 16846250187))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943849737030778894) (lf 756688305382555672) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 8265105217603160948794) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1098999263142862940) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 11275624488) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 119857237147676) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 122605479125012) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 8560199054298754662412) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 8117513238520078680100) (lf 2617368583)) (node (lf 15100813457) (lf 116559171977288) (lf 15100813457) (lf 15100813457)) (node (lf 58829979623499) (lf 136350985551916) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443580645) (lf 1099000915631702052) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301723143) (lf 3359063) (lf 990906273405468720) (lf 5301723143)) (node (lf 127554691580068) (lf 9150359758868735950864) (lf 127554691580068) (lf 127554691580068)) (node (lf 14027448465) (lf 12482838586) (lf 14027448465) (lf 14027448465)) (node (lf 1958063) (lf 1099000916973879352) (lf 1958063) (lf 1958063))) (node (node (lf 702645114753925252) (lf 13087408144) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1369121227708629008) (lf 10201137176) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430150809) (lf 1008923970718318664) (lf 14430150809) (lf 14430150809)) (node (lf 70926621122665) (lf 6936714439023520940044) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51129237020685) (lf 13087637548) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486385306) (lf 9298140883638609985564) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053766813) (lf 1004400582834143244) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 8560036929110215540756) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4899282961) (lf 3359031) (lf 7674674288259443916838) (lf 4899282961)) (node (lf 774711505958748292) (lf 954876383787122766) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8634058124478159274122) (lf 963864884029259820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 891806191083634730) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 3408225) (lf 7748542341442337062972) (lf 3288473613)) (node (lf 8633913991695816810658) (lf 138548129792016) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361361107) (lf 13825065036) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 990900776048754758) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 878297595049787416) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 981868287690899480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278171) (lf 981902372551442508) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 7305676342096147333132) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 1135014320024813612) (lf 103914654638221) (lf 103914654638221)) (node (lf 516151) (lf 11274879016) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 1099000914021089292) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 7748542319452104507412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11476787339) (lf 3260741) (lf 1098971775351783466) (lf 11476787339)) (node (lf 100617059360903) (lf 1135030264486920288) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644899552838074382) (lf 9298167914032467279916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712016103) (lf 114355585286192) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812111379) (lf 3178869) (lf 9002956974950468698186) (lf 1812111379)) (node (lf 11068316684945203691532) (lf 8265069165716397735952) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7852499029) (lf 119861129461846) (lf 7852499029) (lf 7852499029)) (node (lf 13724936103172250681428) (lf 945870277333106768) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 101715631349909) (lf 783715955829489692) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136297) (lf 6420241642551826022428) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 9150548944137946316878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 7674674273965792755724) (lf 16846250171) (lf 16846250171))) (node (node (lf 778273) (lf 589859) (lf 778273) (lf 778273)) (node (lf 178127595274312) (lf 963862685005971496) (lf 178127595274312) (lf 178127595274312)) (node (lf 843877) (lf 936830092729516052) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 6936741473815424745508) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155655) (lf 3326235) (lf 801730896981262372) (lf 155655)) (node (lf 86441664369572614215221262) (lf 13826023502) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 927833887450169384) (lf 47834057990151) (lf 47834057990151)) (node (lf 843811) (lf 1004423673115541524) (lf 843811) (lf 843811))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 8560181056392919564330) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 684626313297985552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858267791) (lf 11677564974) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117020816129425576) (lf 122610311200816) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5570256915) (lf 3375481) (lf 9002956978249003581520) (lf 5570256915)) (node (lf 12684992683) (lf 9150548910053085855760) (lf 12684992683) (lf 12684992683)) (node (lf 14832804051) (lf 136354072559706) (lf 14832804051) (lf 14832804051)) (node (lf 136905641320661) (lf 1044957723055947856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 107212853280796) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 9297933718055750565916) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 9150593980134220103758) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619420) (lf 7748479264659274694668) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1597587) (lf 3309861) (lf 7748479277853414228004) (lf 1597587)) (node (lf 2214797329) (lf 981891933365026870) (lf 2214797329) (lf 2214797329)) (node (lf 598087) (lf 8264925065921484406828) (lf 598087) (lf 598087)) (node (lf 1990851) (lf 909817291058266148) (lf 1990851) (lf 1990851))) (node (node (lf 95118293082253) (lf 3244369) (lf 1044938474622779440) (lf 95118293082253)) (node (lf 7046766629) (lf 7600815242275805528080) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412305) (lf 8265069182209072152622) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072805) (lf 891813887665029176) (lf 2072805) (lf 2072805))) (node (node (lf 10182981046451145187346) (lf 3473791) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 130853629149350) (lf 9297915701458217795608) (lf 130853629149350) (lf 130853629149350)) (node (lf 14430134471) (lf 123151745384520) (lf 14430134471) (lf 14430134471)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 107213658587176) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 981870486714122268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 127558314950719) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056879) (lf 9002947933666353479692) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 6936741474914936373286) (lf 11208417415)) (node (lf 417827) (lf 123158389325896) (lf 417827) (lf 417827)) (node (lf 12175256455500821782538) (lf 7896026213243641315372) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1892455) (lf 1004406082137194534) (lf 1892455) (lf 1892455))) (node (node (lf 13892722831) (lf 3539287) (lf 1044956066809086000) (lf 13892722831)) (node (lf 32438747504683) (lf 8264925050528321617936) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 123157785346106) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 945859282216828988) (lf 16040714415) (lf 16040714415))) (node (node (lf 954848893111279748) (lf 927848735286345744) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 102816619585683) (lf 119856968712216) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101239449) (lf 1135030259721961544) (lf 15101239449) (lf 15101239449)) (node (lf 136905775554793) (lf 8117306059743079727116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280084) (lf 107213927022636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 774711499985092648) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520916) (lf 1004411577950584844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034785) (lf 846758097833033748) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1188989886728962064) (lf 3277113) (lf 9002920926362240368678) (lf 1188989886728962064)) (node (lf 1368103) (lf 981901280086278228) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 7896134299634698403884) (lf 51132458688525) (lf 51132458688525)) (node (lf 1908841) (lf 990885382885965866) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072140) (lf 3539297) (lf 8117504250012521594950) (lf 82209907429036952849072140)) (node (lf 26941055131685) (lf 981863889644355600) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056162730178) (lf 16643981388) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 1099000917913403462) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 107212584845336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 8043708241229526974488) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 1117012562409111628) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 846753699786522636) (lf 8255332411) (lf 8255332411))) (node (node (lf 121508719730837) (lf 878304193596047406) (lf 121508719730837) (lf 121508719730837)) (node (lf 12617973920) (lf 119858042454056) (lf 12617973920) (lf 12617973920)) (node (lf 53332555735073) (lf 1004396185324437524) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178765) (lf 8560280123490093989908) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 936838887815643172) (lf 1138821)) (node (lf 1826977) (lf 14631329882) (lf 1826977) (lf 1826977)) (node (lf 12027736546106405347334) (lf 1134999473396219944) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892581) (lf 1098959680724262932) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3244363) (lf 9003001993354556440618) (lf 42333143965709)) (node (lf 2751782949) (lf 85771570872336) (lf 2751782949) (lf 2751782949)) (node (lf 131405532717199) (lf 119858445107246) (lf 131405532717199) (lf 131405532717199)) (node (lf 7181262891) (lf 134155384815664) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013707411) (lf 3187075) (lf 9003002015344788996178) (lf 12013707411)) (node (lf 11611185293) (lf 6346382606463792283672) (lf 11611185293) (lf 11611185293)) (node (lf 121510330785941) (lf 138555109113976) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461525) (lf 1004423677276291154) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 981870486713819164) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297257) (lf 100066027552796) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294605) (lf 8265123246295321624660) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599029) (lf 7674737324360576057356) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 7674755351953225105444) (lf 11074183301)) (node (lf 10805813393) (lf 963877535123947578) (lf 10805813393) (lf 10805813393)) (node (lf 663625) (lf 11543314476) (lf 663625) (lf 663625)) (node (lf 7852597349) (lf 945846088077295652) (lf 7852597349) (lf 7852597349))) (node (node (lf 774704907479523466) (lf 3195219) (lf 1044943972181000240) (lf 774704907479523466)) (node (lf 7046897705) (lf 94567664025616) (lf 7046897705) (lf 7046897705)) (node (lf 53331750363153) (lf 113261912113206) (lf 53331750363153) (lf 53331750363153)) (node (lf 138554170441900) (lf 936849883938816056) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 86321931657363) (lf 878285499884830736) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189365777) (lf 8043555118842196099096) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430036119) (lf 963883575726948424) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 7674512144379207122956) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537051025429) (lf 963877533915988008) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393259) (lf 963856087936237596) (lf 138001394393259) (lf 138001394393259)) (node (lf 105181121531399715726983244) (lf 1004392886252634124) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007711) (lf 9003001976861882023948) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1677860871) (lf 3244337) (lf 891803990382477350) (lf 1677860871)) (node (lf 1466531) (lf 116561319460940) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 94563100852268) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274535) (lf 990883183862710310) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706439) (lf 3539291) (lf 7674737348549831868472) (lf 13892706439)) (node (lf 96218878664843) (lf 9664299024) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470404365078758055954) (lf 13825065032) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1908945) (lf 1044957721713770556) (lf 1908945) (lf 1908945))) (node (node (lf 3691175955) (lf 981891930814890000) (lf 3691175955) (lf 3691175955)) (node (lf 837769598262853778) (lf 819738699897421848) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123159665344664) (lf 1008919572671742028) (lf 123159665344664) (lf 123159665344664)) (node (lf 136905775456441) (lf 747674507178983436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86322065875085) (lf 954870334929666092) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399599773) (lf 8264916056523206393896) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135028616763703452) (lf 945832893937762316) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3227907) (lf 1044916484390125588) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2885804043) (lf 3506491) (lf 8560235097389424853030) (lf 2885804043)) (node (lf 88859811084653856798556166) (lf 981902372551442467) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249052440094493458444) (lf 9298086849239174463532) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 122607894986800) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 936836693155233932) (lf 3309923) (lf 8560280150977884684358) (lf 936836693155233932)) (node (lf 24741897609229) (lf 927820693310636048) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 119860592590926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1004418179181199434) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2214797333) (lf 963859940656201752) (lf 2214797333) (lf 2214797333)) (node (lf 828762948696850582) (lf 9298140881439586730008) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733373595) (lf 1135043453861691468) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 990868890009862156) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939732) (lf 963877534318641198) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 819747495990444072) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695200) (lf 1004400583371014164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 747687701318516772) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 6936777502612443775012) (lf 1138823)) (node (lf 1237135) (lf 16644333688) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 9298113868637915480104) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876131) (lf 90166329212964) (lf 1876131) (lf 1876131))) (node (node (lf 9887797112474236461066) (lf 3359055) (lf 891813885987192880) (lf 9887797112474236461066)) (node (lf 3825541159) (lf 9297861653864642740240) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125265038) (lf 819750794525327406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925291) (lf 1004417078058942514) (lf 1925291) (lf 1925291))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 26941189349415) (lf 6346436649659320827928) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416725) (lf 102259682246714) (lf 16443416725) (lf 16443416725)) (node (lf 1117027414004498644) (lf 1099000918718709842) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107389979) (lf 774711505823563816) (lf 6107389979) (lf 6107389979)) (node (lf 136901614182553) (lf 113260167282716) (lf 136901614182553) (lf 136901614182553)) (node (lf 51133398229021) (lf 9150593984532266614870) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067049149) (lf 7674755338759085572108) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 188423) (lf 3162411) (lf 8117504231320823922724) (lf 188423)) (node (lf 1319065) (lf 5100863523) (lf 1319065) (lf 1319065)) (node (lf 50033081294923) (lf 117659287601196) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852564517) (lf 1044925280483532836) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154255887) (lf 3342675) (lf 1044946171204288560) (lf 3154255887)) (node (lf 128105521160357) (lf 7600833256674315042832) (lf 128105521160357) (lf 128105521160357)) (node (lf 12396644407632502259728) (lf 123157516910646) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958123) (lf 1004423675531460664) (lf 1958123) (lf 1958123))) (node (node (lf 117108525703317) (lf 878297594512916496) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215841098488869093392) (lf 9297942723055982067736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 981901273039798344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 6272631652368769122316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129505521685) (lf 783720904101576748) (lf 51129505521685) (lf 51129505521685)) (node (lf 846779546229620890) (lf 7896134290838605381660) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890977949) (lf 76972189679628) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 9002749779680795328532) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4899282951) (lf 3277107) (lf 990883183661023270) (lf 4899282951)) (node (lf 10773348923201055662114) (lf 123156241842252) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 981897982089117834) (lf 1116987273641525292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257863) (lf 1098969576328912934) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973581) (lf 3342685) (lf 8117504242315940200504) (lf 1140973581)) (node (lf 102816082649227) (lf 119856431841296) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 15033172040) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 936857580520210502) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 878294296514854936) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 927825091357147160) (lf 1499191) (lf 1499191)) (node (lf 136354475966616) (lf 981901273039798348) (lf 136354475966616) (lf 136354475966616)) (node (lf 16712114361) (lf 765688905688498188) (lf 16712114361) (lf 16712114361))) (node (node (lf 121508719730843) (lf 1008900885470511148) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091037) (lf 8264925063722461151272) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 1044912086343999500) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 8560181044298291658772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10403029131) (lf 3178821) (lf 891806189405732906) (lf 10403029131)) (node (lf 127005338443943) (lf 1008926176385433690) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 9298122878036193493036) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807751456828358694338600) (lf 111057050353712) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114359947894924) (lf 3309929) (lf 8560226109981379395658) (lf 114359947894924)) (node (lf 33538393350157) (lf 1008885487811264528) (lf 33538393350157) (lf 33538393350157)) (node (lf 7852433491) (lf 123159530176596) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 1044957722653294666) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094462613) (lf 1135014318682636312) (lf 101715094462613) (lf 101715094462613)) (node (lf 1107986125593821334) (lf 756690504137375772) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003407855771) (lf 9150539936938691559502) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 13087719478) (lf 270363) (lf 270363)) (node (lf 1459221260487196744) (lf 92364077596712) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 15101304993) (lf 1004411578487455764) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 8560036937906308562980) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 8560118002699601379364) (lf 1204363)) (node (lf 1318945) (lf 107214598111286) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 95669054717996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 1004403882979688484) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 3490127) (lf 1044936275599491120) (lf 95117487743115)) (node (lf 3288670245) (lf 6715371526736136437776) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412365) (lf 1008901980485648430) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250155) (lf 1044932977064927282) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 96218744414351) (lf 7600815246673852039192) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 113254932774984) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 1099000919389798492) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 13087604776) (lf 14698127515) (lf 14698127515)) (node (lf 67624059232299) (lf 123155772080156) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555767837) (lf 122606687084582) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980353213) (lf 9002920912068589207564) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4764917767) (lf 3440941) (lf 8560280132286187012132) (lf 4764917767)) (node (lf 1843361) (lf 116561319460936) (lf 1843361) (lf 1843361)) (node (lf 50032947060747) (lf 138550008840236) (lf 50032947060747) (lf 50032947060747)) (node (lf 15638241445) (lf 1004396186532397094) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301985295) (lf 3408215) (lf 1044949469739221040) (lf 5301985295)) (node (lf 1044936279962468516) (lf 9297933711458680799248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15101206673) (lf 12482871354) (lf 15101206673) (lf 15101206673)) (node (lf 16040943823) (lf 1004411581171810364) (lf 16040943823) (lf 16040943823))) (node (node (lf 7822122132367603810436) (lf 878301992559493136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 10201169944) (lf 1466419) (lf 1466419)) (node (lf 16711950551) (lf 1117010363385823304) (lf 16711950551) (lf 16711950551)) (node (lf 66528306077753) (lf 7305649320498383061004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569877) (lf 819749701120606252) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126002723126591642) (lf 6420241649148895789096) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218709) (lf 828739303625916428) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958111) (lf 9002758786880050085908) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4899282969) (lf 3424567) (lf 8560118003799113007142) (lf 4899282969)) (node (lf 1026915284316102818) (lf 963883575726948387) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5436448843) (lf 981879282807177260) (lf 5436448843) (lf 5436448843)) (node (lf 16577781959) (lf 909820589593149482) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 3440993) (lf 9002920938456868274236) (lf 5435957261)) (node (lf 8633859947400709554314) (lf 819734301850910736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410819158163) (lf 14227767372) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 1004423676470984774) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 10939990040) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 1008889885857775640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 1008923970718318668) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 7674611223571009454092) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506840682637) (lf 11677319203) (lf 121506840682637) (lf 121506840682637)) (node (lf 516143) (lf 11274911784) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 738671709124853780) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 9002920916466635718676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13624270987) (lf 3293509) (lf 6936804527508742930474) (lf 13624270987)) (node (lf 6715398561535624495238) (lf 6198790635077291409424) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300615) (lf 9298276000423524368428) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638257833) (lf 122609505796144) (lf 15638257833) (lf 15638257833))) (node (node (lf 3422724115) (lf 3277173) (lf 8560280153176907939914) (lf 3422724115)) (node (lf 103915460059301) (lf 7896161305839299887120) (lf 103915460059301) (lf 103915460059301)) (node (lf 6241820693) (lf 123159664394326) (lf 6241820693) (lf 6241820693)) (node (lf 13724918087124272316500) (lf 1004418179583852624) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805780629) (lf 878297595318222876) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136281) (lf 94568469331996) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 9298122896727891165262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8117396131735627300876) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 1335368) (lf 221207) (lf 221207)) (node (lf 178127595274316) (lf 981877083783888936) (lf 178127595274316) (lf 178127595274316)) (node (lf 876645) (lf 1004417076045676564) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 7305676355290286866468) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155659) (lf 3375389) (lf 828752495148138532) (lf 155659)) (node (lf 1319067) (lf 14227767331) (lf 1319067) (lf 1319067)) (node (lf 56630151012359) (lf 954855485617045544) (lf 56630151012359) (lf 56630151012359)) (node (lf 942187) (lf 1044916484390510612) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3342663) (lf 9002920928561263624234) (lf 1155085)) (node (lf 1384489) (lf 6198808649475800924176) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 113261375242286) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 127550328922160) (lf 1925227) (lf 1925227))) (node (node (lf 5570453523) (lf 3424633) (lf 8560280156475442823248) (lf 5570453523)) (node (lf 11611234445) (lf 9298122862643030704144) (lf 11611234445) (lf 11611234445)) (node (lf 16443416787) (lf 138553095848026) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576213) (lf 1098992666073096272) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378259) (lf 107212853313564) (lf 1946378259) (lf 1946378259)) (node (lf 12416639129) (lf 95667980976156) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817037) (lf 9298167932724164952142) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 8117414146134136815628) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 8560136017098110894116) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 1008913531129298998) (lf 6509830169) (lf 6509830169)) (node (lf 5436416071) (lf 9297942734051098345516) (lf 5436416071) (lf 5436416071)) (node (lf 1597603) (lf 1004413778584485924) (lf 1597603) (lf 1597603))) (node (node (lf 6346382602072256233604) (lf 3293521) (lf 1098981670956531760) (lf 6346382602072256233604)) (node (lf 3825606697) (lf 8264898028930557345808) (lf 3825606697) (lf 3825606697)) (node (lf 53331750395977) (lf 102266795671606) (lf 53331750395977) (lf 53331750395977)) (node (lf 1876141) (lf 1004411580903374904) (lf 1876141) (lf 1876141))) (node (node (lf 1243039678253408274) (lf 3506559) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 130853629149326) (lf 94568200896536) (lf 130853629149326) (lf 130853629149326)) (node (lf 16577650899) (lf 136347495530568) (lf 16577650899) (lf 16577650899)) (node (lf 16712130775) (lf 666609713886167052) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 107213658619944) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 1008892084880998428) (lf 103916399648939) (lf 103916399648939)) (node (lf 51132995575837) (lf 666609717040283660) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 8117513225325939146764) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 801731996492890150) (lf 13355901063)) (node (lf 1351843) (lf 113262784528460) (lf 1351843) (lf 1351843)) (node (lf 12175328513094859710474) (lf 8264961094718503436332) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7449944167) (lf 1004411579695415334) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 3359067) (lf 1098999263142838320) (lf 11745222795)) (node (lf 90068884478223274941366282) (lf 100065222246416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618214931) (lf 136351925076026) (lf 50033618214931) (lf 50033618214931)) (node (lf 1958121) (lf 1004418178241675324) (lf 1958121) (lf 1958121))) (node (node (lf 1237015) (lf 954852740864573456) (lf 1237015) (lf 1237015)) (node (lf 133603213631667) (lf 123155503644696) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711852185) (lf 954876376337989708) (lf 16711852185) (lf 16711852185)) (node (lf 16712130805) (lf 8560027917512914272268) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663781805736280076) (lf 107213927055404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 7600833269868454576168) (lf 12685107373) (lf 12685107373)) (node (lf 1008927827197329564) (lf 909804096918732812) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162371) (lf 936830091722620948) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138699) (lf 3359035) (lf 8117504232420335550502) (lf 1138699)) (node (lf 30239724216359) (lf 1008922875703066708) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241787981) (lf 8043708252224643252268) (lf 6241787981) (lf 6241787981)) (node (lf 66527500755017) (lf 1004423674591936554) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 114908697059469) (lf 3162467) (lf 8560226107782356140102) (lf 114908697059469)) (node (lf 33538393350187) (lf 1008885487811231760) (lf 33538393350187) (lf 33538393350187)) (node (lf 8043744303020015894674) (lf 16912449612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 936859779543466058) (lf 16846315731) (lf 16846315731))) (node (node (lf 1253401) (lf 89620398833688) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 9298086838244058185752) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 1135026961187029068) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255266907) (lf 891789696731316236) (lf 8255266907) (lf 8255266907))) (node (node (lf 121508719730829) (lf 107214061240366) (lf 121508719730829) (lf 121508719730829)) (node (lf 1540256) (lf 123156577386536) (lf 1540256) (lf 1540256)) (node (lf 70925010313249) (lf 81370236190740) (lf 70925010313249) (lf 70925010313249)) (node (lf 3195149) (lf 9003001981259928535060) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 990882084149395492) (lf 1204357)) (node (lf 1269911) (lf 15033172003) (lf 1269911) (lf 1269911)) (node (lf 12027736550504451858438) (lf 7822347321140702724136) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3260747) (lf 9003056036550084984874) (lf 42334217707533)) (node (lf 57727112241189) (lf 702640711539064848) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 123156980039726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958123) (lf 1004411580500721714) (lf 1958123) (lf 1958123))) (node (node (lf 14161191059) (lf 3219847) (lf 9003056058540317540434) (lf 14161191059)) (node (lf 12684992653) (lf 85772107743256) (lf 12684992653) (lf 12684992653)) (node (lf 134704470319253) (lf 1008906378532159542) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 1044950569250971730) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959644179) (lf 981891931620196380) (lf 3959644179) (lf 3959644179)) (node (lf 12416524441) (lf 102265050841116) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605909) (lf 8265123247394833252438) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 8117459182130410602508) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 90169886736517) (lf 3260711) (lf 8117477209723059650596) (lf 90169886736517)) (node (lf 1319069) (lf 981891933633462330) (lf 1319069) (lf 1319069)) (node (lf 860233) (lf 11543347244) (lf 860233) (lf 860233)) (node (lf 860261) (lf 1004418176631062564) (lf 860261) (lf 860261))) (node (node (lf 774704907278172292) (lf 3227987) (lf 936859778536783920) (lf 774704907278172292)) (node (lf 101716168335525) (lf 6715389541134645952528) (lf 101716168335525) (lf 101716168335525)) (node (lf 12396644407632502292552) (lf 116560447045686) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1957999) (lf 945857083193573432) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 878294295977984016) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941189333009) (lf 8264916047727113371672) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650839) (lf 1008919572671742024) (lf 16577650839) (lf 16577650839)) (node (lf 16577781975) (lf 7748299120674179547148) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237069845) (lf 1008898686447255592) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001394393243) (lf 981870486714155036) (lf 138001394393243) (lf 138001394393243)) (node (lf 105180088500219139439820828) (lf 747674510333100044) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 974943) (lf 9003056020057410568204) (lf 974943) (lf 974943)))) (node (node (node (lf 2751602695) (lf 3309873) (lf 909818389160394790) (lf 2751602695)) (node (lf 1351717) (lf 117660831105100) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 927836086473392172) (lf 120410416439435) (lf 120410416439435)) (node (lf 6912794663) (lf 1004423674323501094) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892968591) (lf 3178845) (lf 8117459206319666413624) (lf 13892968591)) (node (lf 129204361732267) (lf 113259361976336) (lf 129204361732267) (lf 129204361732267)) (node (lf 12470512451469814947858) (lf 14227767368) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 15973810384) (lf 1098981670956818492) (lf 15973810384) (lf 15973810384))) (node (node (lf 5838659603) (lf 1008895936393117712) (lf 5838659603) (lf 5838659603)) (node (lf 1089973376620322978) (lf 83567984574488) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1117015867253227672) (lf 1117005965339246668) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130745) (lf 6789149493632830849036) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914386186389) (lf 963864889196724268) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 9297933724652820332584) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232471708) (lf 1004418175020449804) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3260675) (lf 1098959680723877908) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033385995) (lf 3522875) (lf 9002956955159259398182) (lf 5033385995)) (node (lf 88859811120682653817520134) (lf 981902379597906006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 8265096202707324796972) (lf 1695823) (lf 1695823)) (node (lf 13282196222757368004680) (lf 103360468844592) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 114358941237388) (lf 3342691) (lf 9003056051943247773766) (lf 114358941237388)) (node (lf 33538124898317) (lf 954842291477512208) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 123159127523406) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 990902975072010314) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 963877532842246168) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675685277862) (lf 6346436651858344083484) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139035) (lf 7896161339924160348238) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 1044912086343614476) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939724) (lf 981891932828155950) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 8264961092519480180776) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095471648) (lf 1004403881905946644) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457297) (lf 6789149506826970382372) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 8560090981101837107236) (lf 1204359)) (node (lf 1826967) (lf 16644595832) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 8265105207707556298792) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925351) (lf 122606552743972) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270329483274) (lf 3408207) (lf 936849882931986480) (lf 9887797121270329483274)) (node (lf 57728185999399) (lf 6346436645261274316816) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 95662612480046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 1004418177570586674) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 61026184060971) (lf 92369177608216) (lf 61026184060971) (lf 61026184060971)) (node (lf 134705007206549) (lf 954865381221662778) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980628) (lf 1044956066809110620) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85232590957988797898440714) (lf 878296496611885096) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1116994424628641944) (lf 116558702215196) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718605853) (lf 9298167937122211463254) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549853) (lf 7748542315054057996300) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 319495) (lf 3309867) (lf 8560226089090658467876) (lf 319495)) (node (lf 15100813465) (lf 13086851144) (lf 15100813465) (lf 15100813465)) (node (lf 58829174317131) (lf 119858310889516) (lf 58829174317131) (lf 58829174317131)) (node (lf 827429) (lf 1044957720103157796) (lf 827429) (lf 827429))) (node (node (lf 5301739535) (lf 3391829) (lf 1098989367538040880) (lf 5301739535)) (node (lf 101166412513444) (lf 7822194185559232315408) (lf 101166412513444) (lf 101166412513444)) (node (lf 15101206735) (lf 136351656640566) (lf 15101206735) (lf 15101206735)) (node (lf 1958119) (lf 1044936275599810616) (lf 1958119) (lf 1958119))) (node (node (lf 117108257235077) (lf 9663963152) (lf 117108257235077) (lf 117108257235077)) (node (lf 1369121227842879504) (lf 100065759117336) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101255893) (lf 1008922871206674504) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 738667307924226060) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 878297596391964716) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126003273486450858) (lf 8043708243428550230044) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053766869) (lf 122604942131212) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 747678905225494548) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2751668241) (lf 3309875) (lf 1044926379994775590) (lf 2751668241)) (node (lf 1315106069458231330) (lf 123158389325900) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1053955576127045770) (lf 1135001672419442732) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473615) (lf 3318163) (lf 8560226100085774745656) (lf 3288473615)) (node (lf 129205167055019) (lf 123154966773776) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092925651) (lf 16643981384) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 945864779774967878) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282175639) (lf 774708756306296856) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 954846689524023320) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1008922871206674508) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 6789167508031340363788) (lf 16712016057) (lf 16712016057))) (node (node (lf 88521223348365) (lf 1008913530458210348) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429847708) (lf 100066832859176) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 778327) (lf 1044957718492545036) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3195205) (lf 936842186350526506) (lf 11476770955)) (node (lf 100616656707719) (lf 1135026965952036954) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 8265123224305089069100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196222757367775272) (lf 122609103093808) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1204243) (lf 3285391) (lf 9002947967751213940810) (lf 1204243)) (node (lf 33538124849165) (lf 1134986279256686608) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933397) (lf 136353669906516) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 1098989367538212938) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268893333) (lf 756694358065217564) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 756690504405811228) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 8043744299713359953998) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 7305739392490930634764) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 12483584058) (lf 270359) (lf 270359)) (node (lf 178126521466952) (lf 927833887450136616) (lf 178126521466952) (lf 178126521466952)) (node (lf 15101206689) (lf 909808494965243924) (lf 15101206689) (lf 15101206689)) (node (lf 3293461) (lf 765702099828031524) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 7305757420083579682852) (lf 1335435)) (node (lf 2214830105) (lf 107214598144054) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 783720897994670124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 1004406082002976804) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3539279) (lf 1098979471933243440) (lf 95118293049483)) (node (lf 57727649128485) (lf 6862945479326081286160) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523155985) (lf 1116988373153153070) (lf 44535523155985) (lf 44535523155985)) (node (lf 15772246187) (lf 1044957721042681906) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403384971431) (lf 7822176175558769311768) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672326) (lf 116553870311496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147447) (lf 1099005860212703327) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 878301994170105896) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 136349911810076) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057741) (lf 122608834625599) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054572732) (lf 7748569336651822268428) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4765048839) (lf 3506477) (lf 9003001990056021557284) (lf 4765048839)) (node (lf 303139) (lf 117660831105096) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 819749695013699628) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 122606686961702) (lf 2007269) (lf 2007269))) (node (node (lf 9731956875) (lf 3424599) (lf 1098992666072973360) (lf 9731956875)) (node (lf 127555698237606) (lf 95667175669776) (lf 127555698237606) (lf 127555698237606)) (node (lf 123159329751184) (lf 113262180548666) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040943791) (lf 909830485197799484) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848893111279762) (lf 878304191582781456) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11289920815357227327522) (lf 113259898847256) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101255833) (lf 1135024762163740744) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515496) (lf 7453223273088327909388) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51131384569869) (lf 878301994438541356) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 94569274638376) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 1004403881369075724) (lf 123709890928797) (lf 123709890928797)) (node (lf 137455464202462) (lf 765693303735009300) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 1188972293469110278) (lf 3506487) (lf 8560136018197622521894) (lf 1188972293469110278)) (node (lf 8412490009117514285188) (lf 963883583041880142) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921869) (lf 1008900880974053420) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781927) (lf 1004413778987139114) (lf 16577781927) (lf 16577781927))) (node (node (lf 26940249612301) (lf 3473761) (lf 9002956967253887303740) (lf 26940249612301)) (node (lf 8633913990596238000266) (lf 79169938063376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 14362001484) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1044943972181205062) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 13087473688) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 1134990677303197720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 1117010363385823308) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615723) (lf 8560054939110678544396) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719763613) (lf 11678277678) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685090977) (lf 113260972589096) (lf 12685090977) (lf 12685090977)) (node (lf 1827031) (lf 1004392886789505044) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 9002947938064399990804) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11476885643) (lf 3342661) (lf 7674674290458467172394) (lf 11476885643)) (node (lf 8486322024707362447522) (lf 6346364587667236257808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967755) (lf 100067235512366) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712016101) (lf 115455096930352) (lf 16712016101) (lf 16712016101))) (node (node (lf 5570207763) (lf 3309941) (lf 9003002010946742485066) (lf 5570207763)) (node (lf 95119232770189) (lf 8043735258429244735504) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327672045589) (lf 136353804124246) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 990906273606893648) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416393365) (lf 10469269532) (lf 12416393365) (lf 12416393365)) (node (lf 66524279021593) (lf 6715389547731715719196) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 8265123242996786741326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 8560117989505461846028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221199) (lf 1597512) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 1008898681950765096) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 945837291984273428) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 7674611236765148987428) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1161947396767301638) (lf 3391773) (lf 846766893926055972) (lf 1161947396767301638)) (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854519879) (lf 981877083783921704) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 876579) (lf 1044957719029415956) (lf 876579) (lf 876579))) (node (node (lf 42334217674763) (lf 3162443) (lf 8117504234619358806058) (lf 42334217674763)) (node (lf 26940786663461) (lf 6346382602065745772560) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532717255) (lf 116559910174766) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960523) (lf 127558314950704) (lf 7449960523) (lf 7449960523))) (node (node (lf 10134659219) (lf 3449251) (lf 9003002014245277368400) (lf 10134659219)) (node (lf 103915460010125) (lf 8265123208911926280208) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916693) (lf 136354475212896) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028053) (lf 1099000918584492112) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946378251) (lf 927848736091652124) (lf 1946378251) (lf 1946378251)) (node (lf 16711622839) (lf 783712101901647900) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 8043744303011894837332) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227422780) (lf 8560136003903971360780) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 6509830161) (lf 107214866546746) (lf 6509830161) (lf 6509830161)) (node (lf 7047028807) (lf 100067101294636) (lf 7047028807) (lf 7047028807)) (node (lf 8929278100447367282850) (lf 936838888822538276) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 702640716170477700) (lf 3342673) (lf 936857579513495600) (lf 702640716170477700)) (node (lf 57728186064937) (lf 9150341744470226436112) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388905489) (lf 12214403126) (lf 44535388905489) (lf 44535388905489)) (node (lf 2072749) (lf 909828286174543928) (lf 2072749) (lf 2072749))) (node (node (lf 1243039678521843730) (lf 3539327) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 130853629116558) (lf 774702703623634968) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134423) (lf 138546787221576) (lf 14430134423) (lf 14430134423)) (node (lf 16712130743) (lf 6936642381429482881036) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 927848736896958504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393267) (lf 1134992876326420508) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 1004384090159480844) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 9002956940865608237068) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 828753594659766310) (lf 13356032135)) (node (lf 1368227) (lf 116553870311459) (lf 1368227) (lf 1368227)) (node (lf 12175328519691929477130) (lf 9297978762848117375020) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7986815079) (lf 1004413778718703654) (lf 7986815079) (lf 7986815079))) (node (node (lf 13892706443) (lf 3391835) (lf 1099005860212703280) (lf 13892706443)) (node (lf 90068884532266470469812234) (lf 102264245534736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63227757748243) (lf 138550948364346) (lf 63227757748243) (lf 63227757748243)) (node (lf 1958097) (lf 990895278490615868) (lf 1958097) (lf 1958097))) (node (node (lf 3691192343) (lf 954870333050617872) (lf 3691192343) (lf 3691192343)) (node (lf 133602945163411) (lf 136349643374616) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711950489) (lf 963883575726948428) (lf 16711950489) (lf 16711950489)) (node (lf 136905775554745) (lf 9002749775282748817420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663780156267462668) (lf 927836092177694764) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 7822194198753371848744) (lf 12685107357) (lf 12685107357)) (node (lf 9298167940976811344028) (lf 1004413776973873164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3187075) (lf 945837291111579668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 3391803) (lf 8560226090190170095654) (lf 2885787659)) (node (lf 56628540203047) (lf 1008922877850550356) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448781) (lf 8265069181109560524844) (lf 5436448781) (lf 5436448781)) (node (lf 66527500754985) (lf 1044957720505810986) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 114909770817677) (lf 3195235) (lf 9002947965552190685254) (lf 114909770817677)) (node (lf 26941055131661) (lf 1116971880478736400) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929188018558074372242) (lf 116562057658446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 1004417079669555274) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910037) (lf 107212584878104) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669479) (lf 8043735262827291246616) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1117015860944044108) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255266875) (lf 909804095509233676) (lf 8255266875) (lf 8255266875))) (node (node (lf 6936696433977169445004) (lf 107214061273134) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1507488) (lf 136350717116456) (lf 1507488) (lf 1507488)) (node (lf 12987084341976450695248) (lf 122605479002132) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3244301) (lf 9003056024455457079316) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1044925280483147812) (lf 1335429)) (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511622) (lf 8265069178910537269288) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1990885) (lf 1004393987374891044) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3342667) (lf 846774590507466800) (lf 42334217805837)) (node (lf 3288670247) (lf 702640711807500304) (lf 3288670247) (lf 3288670247)) (node (lf 8191291231262545068174) (lf 136351119769646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056427) (lf 909824987639660594) (lf 2056427) (lf 2056427))) (node (node (lf 12013723795) (lf 3375485) (lf 9003056064037875679324) (lf 12013723795)) (node (lf 846771849111306380) (lf 702645109585575960) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443482325) (lf 1116992771199664182) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863588) (lf 1044957723190165586) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959644171) (lf 1008895937198424092) (lf 3959644171) (lf 3959644171)) (node (lf 16711622825) (lf 10469572636) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 9150566962934502342742) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599005) (lf 8560181039900245147660) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1105927) (lf 3309863) (lf 8560199067492894195748) (lf 1105927)) (node (lf 15100813469) (lf 1008913531397734458) (lf 15100813469) (lf 15100813469)) (node (lf 7047094345) (lf 113261241024556) (lf 7047094345) (lf 7047094345)) (node (lf 7047258149) (lf 990882084351082532) (lf 7047258149) (lf 7047258149))) (node (node (lf 774704907479523460) (lf 3277139) (lf 945866977925742640) (lf 774704907479523460)) (node (lf 128104447402149) (lf 774698305577123856) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553310987325458780586000) (lf 117659958689846) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449960527) (lf 1004418177973239864) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525670547) (lf 774708755769425936) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941055115281) (lf 9150359763266782461976) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804116164807) (lf 1135020364117164104) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 9002677717688710758412) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237069837) (lf 1134999476013858856) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260109995) (lf 1008892084881031196) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890978005) (lf 1004393985764278284) (lf 123709890978005) (lf 123709890978005)) (node (lf 115457138689183988937637950) (lf 738671705970737172) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2751668231) (lf 3326257) (lf 936839987327270950) (lf 2751668231)) (node (lf 55528357437477) (lf 119857706909772) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509461643) (lf 981879282807144492) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040927463) (lf 1044926379995160614) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600842263877932630150) (lf 3244381) (lf 8560181064089500958776) (lf 7600842263877932630150)) (node (lf 102815948431499) (lf 116557896908816) (lf 102815948431499) (lf 102815948431499)) (node (lf 12470512453668838203410) (lf 14362001480) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1990771) (lf 909835982755938374) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 1008913528579162128) (lf 5838921751) (lf 5838921751)) (node (lf 1089971177395601554) (lf 954846689523990552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136353804877976) (lf 1135020364117164108) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712114409) (lf 6936723446222775697420) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506572230805) (lf 963877534184423468) (lf 121506572230805) (lf 121506572230805)) (node (lf 12684992669) (lf 95668786282536) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 990868890211549196) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 9002839851673342902292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033517067) (lf 3350935) (lf 9003056034351061729318) (lf 5033517067)) (node (lf 100617059377319) (lf 1008923975214694486) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 9298113870836938735660) (lf 44535523139655) (lf 44535523139655)) (node (lf 13282196222757368004648) (lf 108858027065392) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 936836693155233932) (lf 3178857) (lf 7748569370736682729546) (lf 936836693155233932)) (node (lf 33538393350181) (lf 963849490866470928) (lf 33538393350181) (lf 33538393350181)) (node (lf 6241820755) (lf 136353267253326) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867123) (lf 1004423676739420234) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825475609) (lf 981891931351760920) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675685277846) (lf 6420223628153316507676) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407855819) (lf 8043735292514105196622) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 1098955282677366796) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414155484147122316) (lf 1008901984982138926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5704884297) (lf 9297978760649094119464) (lf 5704884297) (lf 5704884297)) (node (lf 12987084341976450596896) (lf 1004406080929234964) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178773) (lf 7305658340891777351716) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 7674674287159932289060) (lf 1335431)) (node (lf 1826959) (lf 16912769148) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 9298122875837170237480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990887) (lf 1004400584444756004) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121271134789642) (lf 3440975) (lf 945857082320945200) (lf 9887797121271134789642)) (node (lf 7046766631) (lf 6420223621556246741008) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 927837185985019950) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 990889780932476978) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 3506557) (lf 14161436819) (lf 14161436819)) (node (lf 91277957943850287122137102) (lf 756688305114120216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364884) (lf 1008908577555447866) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135043461982748884) (lf 1044957723861254236) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537361547) (lf 878297596123529256) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 117658213859356) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 9150593986731289870426) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980549821) (lf 8117477196528920117260) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 581639) (lf 3326251) (lf 9002947946860493013028) (lf 581639)) (node (lf 1319057) (lf 113262784528456) (lf 1319057) (lf 1319057)) (node (lf 43435877294091) (lf 123156845821996) (lf 43435877294091) (lf 43435877294091)) (node (lf 1908965) (lf 1098968476817285156) (lf 1908965) (lf 1908965))) (node (node (lf 5301723147) (lf 3539285) (lf 945870276460675120) (lf 5301723147)) (node (lf 1044936279962468516) (lf 8264916043329066860560) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 123709085573265) (lf 138550679928886) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958095) (lf 1044957721445335096) (lf 1958095) (lf 1958095))) (node (node (lf 117108525670533) (lf 10939924496) (lf 117108525670533) (lf 117108525670533)) (node (lf 1369121227842846736) (lf 102264782405656) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16711868629) (lf 981902372551442504) (lf 16711868629) (lf 16711868629)) (node (lf 66528440393833) (lf 6789140486433576091660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537050976269) (lf 11544059948) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 8265105201110486532124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733455517) (lf 801717705861644300) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 7748380189865518874644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4899151889) (lf 3326259) (lf 1098969576328527910) (lf 4899151889)) (node (lf 1315106069726666786) (lf 138551552344140) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1053962173196812426) (lf 927836086473424940) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911047) (lf 93464864096298) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214731789) (lf 3375457) (lf 8560280143281303289912) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 136349106503696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211795902611) (lf 16912449608) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 1004418178912763974) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429659287) (lf 878296495538143256) (lf 14429659287) (lf 14429659287)) (node (lf 65424633258007) (lf 963853888912982040) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 1135023662652096588) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 6936741460621285212172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682645) (lf 1135001675037114412) (lf 121506840682645) (lf 121506840682645)) (node (lf 516155) (lf 102265856147496) (lf 516155) (lf 516155)) (node (lf 778319) (lf 1098955282677751820) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 7674755343157132083220) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624254603) (lf 3227973) (lf 1044928579018031146) (lf 13624254603)) (node (lf 127005875314855) (lf 1135030262339436640) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 9298140892434703007788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13282196222757233557544) (lf 114354578513968) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1543675923) (lf 3482023) (lf 8117513259410799607882) (lf 1543675923)) (node (lf 11068316686594672508940) (lf 7896134284241535614992) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 64327135158293) (lf 138552693194836) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 1099000918181838922) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12416393367) (lf 878296495806578716) (lf 12416393367) (lf 12416393367)) (node (lf 31339772715033) (lf 7822176177757792567324) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675210) (lf 8265105228598277226574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 7453313345080875483148) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 13087752250) (lf 270351) (lf 270351)) (node (lf 178127595208776) (lf 954855485617012776) (lf 178127595208776) (lf 178127595208776)) (node (lf 1013431976714698912) (lf 1004413777510744084) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326229) (lf 6789167521225479897124) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 7453331372673524531236) (lf 1597579)) (node (lf 2214830097) (lf 927848737836482614) (lf 2214830097) (lf 2214830097)) (node (lf 5436416071) (lf 783720898263105580) (lf 5436416071) (lf 5436416071)) (node (lf 1925315) (lf 891802892548751396) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720901) (lf 3178833) (lf 909830483788398640) (lf 86321394720901)) (node (lf 3825541157) (lf 756683907067609104) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412361) (lf 963865983540887598) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072811) (lf 1098976173398679602) (lf 2072811) (lf 2072811))) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384938639) (lf 8043537104443686584344) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 117653516157000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 1099005867393450088) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 837761900606865448) (lf 14698111123) (lf 14698111123)) (node (lf 94902964506261946789871642) (lf 138548935098396) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555702301) (lf 122609103093823) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056891) (lf 8117504218126684389388) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 9003056033251550101540) (lf 11208351879)) (node (lf 319523) (lf 119859854393416) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 819749695282135084) (lf 50033081278475) (lf 50033081278475)) (node (lf 1876133) (lf 1004400584578973734) (lf 1876133) (lf 1876133))) (node (node (lf 9731956871) (lf 3473751) (lf 1044950569250865200) (lf 9731956871)) (node (lf 127555698237604) (lf 783705504831881232) (lf 127555698237604) (lf 127555698237604)) (node (lf 1728595) (lf 117660227125306) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1004413780195098684) (lf 16040911055) (lf 16040911055))) (node (node (lf 954846693886673028) (lf 107212047974416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11289920813158002606098) (lf 116558433779736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711868569) (lf 1008926169741606984) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 7674584201973245181964) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85835946946058649289785356) (lf 878304193461829676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064438813) (lf 6715389554328785485864) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 846753702135431180) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 9002776801278559600660) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188989886728896518) (lf 3522871) (lf 8560181054193896308774) (lf 1188989886728896518)) (node (lf 1026913085091496068) (lf 1008919579315667022) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241755211) (lf 1135001672419475500) (lf 6241755211) (lf 6241755211)) (node (lf 15503777959) (lf 936842187357421610) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398541) (lf 3490145) (lf 9003002003250161090620) (lf 44533509398541)) (node (lf 8633913991695749628042) (lf 927820693310603280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 14630469708) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 1044957722384859206) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957927) (lf 7822347312344609701912) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1135024762163740748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 9002776796880513089548) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 13087653934) (lf 103914386137229) (lf 103914386137229)) (node (lf 12617973920) (lf 116559507521576) (lf 12617973920) (lf 12617973920)) (node (lf 1827023) (lf 747678908379611156) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 8117513229723985657876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624369291) (lf 3162439) (lf 8560136020396645777450) (lf 13624369291)) (node (lf 8486285992611741450374) (lf 83572547584016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300559) (lf 102266258800686) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638241449) (lf 122609640030256) (lf 15638241449) (lf 15638241449))) (node (node (lf 5570224147) (lf 3342709) (lf 9003056054142271029322) (lf 5570224147)) (node (lf 11611234469) (lf 8043744265628499492880) (lf 11611234469) (lf 11611234469)) (node (lf 7852433429) (lf 138552827412566) (lf 7852433429) (lf 7852433429)) (node (lf 13724936103172250566740) (lf 1004423677142073424) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12416458905) (lf 10940022812) (lf 12416458905) (lf 12416458905)) (node (lf 1405154423445192728) (lf 774704902646890524) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224371956382669815962) (lf 9150566958536455831630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7305757406889440149516) (lf 2072701) (lf 2072701))) (node (node (lf 778267) (lf 1597516) (lf 778267) (lf 778267)) (node (lf 47834058006599) (lf 1116985074618269736) (lf 47834058006599) (lf 47834058006599)) (node (lf 876647) (lf 1004418175557320724) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 8560054952304818077732) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p36182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0a16ec24905b90d2e125834a869f092c1a744eb87da13aa272c3ed09c909ee123827a88370fa420d45338bba14ca1a6c24b06990d46125835085bf092416f441987d2106220ac3e90829105e1f4841688ab0fac22a445787d6115a274c3ed09d115fe2ed857e8af7176c2bd45798bb615e22bec5db0af917de2ec85f6883b0fa420e52158c7e485a906c3ed241947de12491f68c4b189490a52698c8246ca8dfc22d237d461e1259186a287091c8a152678c721c3a932c329191e498e35c86cca4c303c401f827e900f17442f588d91226201c1eb818922b20714058808501d1497e64780c1043149762d18ce2a4b71674671525982e2236c3fec9070ff9495e13d82810cb20c9292ac6b9064920464088202a4a72174460c8e11181216e483885aa4a300fc10c524f846203c2926c27b04fa0024305825ea4971bec924c3f910f623f290fc0fb24453ede7db921ea48f144409e524584660f92921c7f511f9490634f86a30c4d45260d19148863f1ef418f8218883b011c32f841ca47f03240628024815f004430880aea47b186400c827ea47705541b744e787da139a7dbc4f309fe3eda91cc0c1229948ce0d180bd043122ee3e185d52466130446288c7123a244c46b88bb0bd607d428f52378c6e1a0a91ac7c30b36489c11088e303862036438880ca467064c3b484c10abd48c63b883b48bdf17442f7522f8bba17642a4522d8caa1a0a915c6b50d66189a914c8db120b241c48252278ba208842cd85eaa44b3f9427a910aa4470494910d1c907f1139e37484e6a43f3eec27a906ca43b383427a8f12a1833f3427a90c089cf045c273521ba31a482c313521987d61a74313521780520c2c05752158c320064140483790de20da909c20b042a0602908c10d09d1483e2ee85d90a9948362ed85dd09c5482e32e86590f790cfe121833ea41308a40c0520787da043427352058ee20eda901c3ed09cd480632480370ce601848ffc8f30fbf23543ef51fd87d2194c20c4f919f223e6c2378fa2a3f7091c32a827ca3f306640f651f78d3a020416e51f58456028c07751f3845a0f7a130c2450c8209828f8c62d0ce547be19186bd8d821af431351ed8482019c16351eb95ba2e840448c4aa3d310b431683f8a3cf0914156836f0505479607080db1ec1478e154828f1ea1478636d86df0775477e120806f058d4776122830723a521ee46a887aa3b7190438751d981fa13dc8ad915502491fd646a87f4a3af00a412c51d586fa1bea8e9c02904c1474631e87970e1d473e3cc91cd8a1e1c428e5c469037245848c091c990fa1fde43787f6a38f185430b877ca38b1834307877ca243197c89044918bb212dc0618490a38708ec1f151c184760f928dfc3d307c9444e11b83e4813b028c04e9113007e00928ded1a10f7946ee1f485df0bba10728dcc239233546de3a587bca36b01bc1624851921621428d9c2450056097a8d8c11709d50d6e1ec835aa35f1f6443a51ad8c7602ba8d5c35f224146a601480aea34f01dc229483f923a20fa8d2c8d92347244c40351a18eda1dac313519f8b12316a8cec23723370304078425da0160a2c82740af848a0972055c0ab001602ba13fc24704fd466603b8454a243091c8905197870e0f9a8cac1fd01c503ce11b80f2a273177c0669138a32701dc22b51918ee613642bd40ed818203b246fc8e111bd463e3bc918d8d661ef28c5c5db0ef61ef28c4c23b07cd461e3748117069d46160609183846e03a20f8c6d90c4e1c8c38941ef83de08140f8518189fe03ec093517f8c5e09528bec64d007a10328bdc28b22f3094c8bbc05f22eb20743ecc90d0fb145ce0b28060a2e31dc43de516f81a202a28b6c2a304a545ae3e38872a2d30a741718252a2cf078c2e55165847a0ba412b47cf8f9e23ec37e51638e6205841b74887910e242c43951618c6213fc1fd515f8d8a1ef28aec4f701fa049a8adc63304ad456611082030bd6203c48e88d6a2af049c8aac8210fe723d43f947e3910e242c3f151538e861ef23ffc7ff11c224228a8c5130279453e1048207064e1edc1b8514d8d720c9a8a5c3d9028e1c741ae874110b2247448151498ede15ea0a1c63b04b504f60a1800d0279451e03a80a4a28b1d243de513f87d644fa8a1c65505620d940218280a28345040bc8138a28344ec10c8173027144fe34e808108a944f63bc83b4a27704240838218a26709141568258904f44cc41351398d86124289bc5df0d861252889c1cb03aa027410c8107048e029c01281cb03aa444a88cc24b223120c62ef84908fab1f54418488391aa220a43fc90b110d1f1e3e3887ea26b21fc899c90b11dd20ce4858832a263055c10c48af8f9e22ba897c649081523c633987c98f9223c2429c7cf10a522063e4888090532434414512d82fa04e2895c90b104d44a612282608fdb23dc3f6415f82b6057c012415982ba056401251278bb6030c05f802509b615ec2bc869908a905460a98151004944963b7819b0af5448e31b86cca243011c140511f878e447611683e4a237219448e890e8e2f042c1a742cb85960c92388c7170c1e1c4288cc10b0dbe0d3a868c46908c2434288bc247003218641414253847a094a86fc2470c2e0d1414150dd87da0fac86d90dd21be117c2ab8a5095f31294253849915f1445601f911380860862888c0270281) (ReplayFast.packedGroup 6 0x462c1ae836719694aae32a827ea5532f9c8f392a904764a941ab83e719aa4aac1268be700b60a8c8ce825d168e42ec1c291faa5570d5c14d8be6a5532f9c25d91e6a54f08bc2df85f6a54b4a94671526597ce248c1949265245a323c35c9122a54b125c66a84a709322b5c67792a38d6e030c3669123250a124a950c19b0af94a7e32f841aa53b08a409981e8a5374a0461c5299834a1dec2be5297823e070a94ad2810bd94a4e1e98b9c942b0e8c160832486af0d5c1e98a14a5230304192528fa34a0712944cc8f250f030492a4a15973a28546838cd5251228546838b9d250e0d5a946c6390d054a2e0c481c4a50f088494592870bd14a2e11083bd11b2468c1e883c9187233140c481c5011e338a944c59f19c549ee2338f6aa4f301dc056525f838a46942f64a15a4f62f9c50a91e7a3ce2b5a92ec76f0af9479e02c8cd4942b08d450a879b06ad452e11c8a15897617da1abc3571a16452c1ab8cd51a1649e42a191e6924f18fc12d442582ea08621abcd0b084a341c3e08357078e33143b08cd5077a249c56b84ab044e284e93985ec924f49ec1ab822907ce0e141e383cf124e0f3c61c822917ce285450981d1013e079404c815123ae38c4806832924bd249e65a8cc518722f9c8c280e9191e02fc05e83290586099413d82d7208110961ab83cf187249ec66a8be724ba2f9c49391d708494976197832915ae323c7f7c4bb233933d60c5875f0982157a1abd27b06ae46d2403c6c30649109611a842486af2e74685927b06ae16842d38d070a8633d21abd27b070a32d41ee8b9d19aa342c5f38fef1a0e1f04110928923720d5c93588d7107e201c02c8ad6900f46140748c8f0162030c1328cef062f1ac418b4357a372088468587c10ba20e1465a83d907ba2f9c1de925d15ae49ac8c280e911ae323c0618865065233bc61c86b1078a33140c48761100e0e841ab88e6a5132e747f78d070442342c3e0927b070a32d466a8be7077a49ac46d88d9250222f441c8c39251240342e6853919fa1c7c0a784230a414a26197832915ae323c06091850d720c9404282c105f14a1e2528ce2a50b194c34152838c161854355528191b223ec1de83c5198a49fe3b087869fdf49ec66a8be71fde46e4493c059124e016425d8ad6a4fb12ec07951b9860e475a7f7c3dd19aa3fbc212d00d17ce016456b853d0be2402c0788425018602fc20b90089fdf0e141ee8cd517ce0a3c02c8ad7097646e4078853d018602fc67e8cef082e09ec1ff8feea4f7335493ccbe700b62d1a92ecbe7065e497293bc8af10f123b647d88eca4eb49ac939c78724e323ec46c526f852e403a936c4d706a149761848c38902b21ec40a525b8056495e31d825ea467239c46b521b8fa6235a900c22d07cd479e92e8cf4a3b31f4440a51b584660f9a8c6c20311d545fe35b8492a2d318c4925516591ea18228acc6b70d99452e92d8d06a24f1684935492781e62b5a492c6b90645248e194832f191e48e456b4921822e1ba41a848078442201a48fc24724350276013809c923b02f48934913a3ce09fa488c5d122b12436123925691771c6c45d490b884e48022f5c7c30bd5241e1bd914a9203176c919476d8eda463247bc23d23b1238634591b491ab18cc8b2489b847a45fa438c62f22d1094611e8250858f090416342c584820b122f6c5d10bd90d761ec835c84db08fc1364269847e09a2135c23f04d50c5e1ed831686b30f641ac431987b60c6212ac23d04a9095e11e82568683090c1a0433d84860cf22b0c5d30ac111d62eb8474901f21c4407486d90e221b242fc87110bd2006438880084072384101480b91c2202a437c8e1113506564378194800f21bc003484f90de213a412c86f10491fae43787ea8fc321bc3f0485790de215a3e8c8d50fa1229646a88a491632354458489991ee226245ec907117923ee4898910918f244c46348b5922622d2448c9131121219e48988669073244c41c48e7923a239a3e9c91d0fa5231648e88c49173247445c4893923a224a432c91d10c9216648e885891eb23d447d48d191ea2342431c8f510c5233e48088ce91472404451488b9202222a425c90110951f9e48087e6914324344504861921a2182424c90d1091206648588188f8b242c3e248a9921622a23d7c9230f5d246e49387ae91db247c3d748eb924a1eba474c9210f5d239e48d87ae8c1323a430448e591ce182240cc8e50c11205e4768608902b23ac3044203902e080a409c8150405203e40c82029007204c10147d3901e080a0cac8030329001e3e980068fa31f4400347cd8f9a001a3e5c7cb000d1f163e28006873f0f5c1cf43a187ae0e821d1c3d70745157e2e9855e8a3b175428e451f8baa147a290c5d50a4111e62eb847888ef175c23b526b8ba217aa2f3c5d10bcd17a62e885e8a293176c8a4521984924862908c3ed242146ae32f91aaa3a709148e951d7848a475a8efc68b23bd469e1f591a6a3631ba48d8519387d6464a0a1c245028546661f59198a323176c8c851258b724492899c02b2265097e122825e84b3091412c425b848a096a24ac5df09290b5e12482d685b7092416d42d984920b622bbc5db0aed11661f5845888a70fac229445187d6114238bc24b0e2d123e2ef848e891b177c24644938bbe124a271c3ed09c50a06123828084fb091c13e4283848e)) (q (ReplayFast.packedGroup 6 0x4c86004801301594c7e1c19188a63b066410c531b8eea1de48918626a0e31b0c0668492a00f401c7b182eb20e14bce0a792f2a63301d498bc69305b54c5616d807900ea03ba56fc49b0952129456f531383324812988c6df0e25486e0a7871f040621741ad412d825a04d401248139026038a0dfc5d10292486c2f740d583120f5c10f80d501b206fa06ac80501aa1f4a982d305033e0d2a987c30507714c3631e870ea61700d413652f58d864bd2982d187260a0d32984c69b05b94c1e3af8786a60b1b9c2bd530388ea4c0644c88dca5ff042c1a55271a4d649c43c252fd90be246a509c7c114254bee193827104f20e5297cd23f064d4bde1f683eb0af14bd60668326a5e71c7c1ad52f1a27247dc4034897802a04e21abc357112d2276407889ca5df083c41852ed87060f9a433c809038921064338840924706243b0892303894bae0be813ca5d320243c252e7804e0292972c3d710ca1f4c1d0814506760dba971c20f0af90b261e282c8900f033440352e1812a4b7e3f5887ca5bb1f2443a52db84c6198c15e52d9845e17da96bc08105b54b56938926aa5a7083c07852d1808a14ac32d841aa59f183430e8712a59b190412d4343859e0d0a965c63f22514b2608f81c095af33f41fc42c985920f94102820915ad4b1e10483e4a58b22e45a3c8d70bdd03b65a380ed22250d0e1a18024a587214c3e6424f8312093a463c0a32309093e1e0824e90271fb44094895918e2252960cf6b08be3d9a95fc7290f794af621992bb8d6211d295cc775076e4ade37187bca3f308b48fc52b5805644a2958c673254b1f2440e51e788d211848584be78ef20ee25a3cb4723ce2f9a8cac21f19c6342e1e092b0968f340c9528b469a0f0c140554ce38b421f042f64ad7a32a1ecc1dc47a98312093e3b083a2830b15fc8c383b681db061456b822b01da125c67187a903ca341c671824f01d9341e2fb8d06998b1a4c16c40eda56a061456b822b01da0ef41e983c71a06342c6628b470ec2338c95b81e50bee30e468352b795ae4ad40794f5b85e23d6a898c5dd22614ad656b8ce30976341c0768185077a0f4c1e38d031a1633145a3929b8ec230e61129294973b04c4095802486af22f42904185830a2b5c1ab8d07080b08e425d92b486af10140c28b9d04420d5c61c83bd079233140c48ce30b3e023c949525f8b3e023c92f4ad795ae4a6c07652b58f3617da94dcd0325362d1a949c1c5234623642f4528184aa33f6412887c996b084c0c045618ed210cc2b04c8f82b20dc2508c0bb08ed0d5e1e881859a162e7407683bd2526341c67e83d51a062d1c94d8ad7046e0f9c1ba8383196a051c647818519c6126c1ab4185987216843e08221077a28442f688d911f6338c3c48631030933563bd857e991f2e746858d070b421f04110849719aa17b46718c8f11b64a54060885b0f4e4534131835c9a0708cc1c683e699fb342c9498d0725022e72677c6a50c4d026e050809b0049335624b84b919aa33bc5ce8d0b1a0e168411087c10bda235c4498ce30d6202ec23a8477086210cc1ff8d0319fa1dec0d292b38afe15f426985cca50316843e08221250249aa958c7610b421f0493952ad846203a2949c0ed25260f5411d9189071a0e0c5a392a5097603c410780c1017a02fc95686b30d6a1b1435582830c7e0ae2957cf3f1eb60b8c7b452ada2461aac30e87790d2603cc1dd80ad001a0d3a954c027014d0d263ba819d06920eea949c0ed23120e345a39293254b2b5c94dc05719a94a4e25d9289861a03ca932c0c1232b0b241924811a3462042491c7871013203448c435786ae33ba3d4c49701de030c677849919a90d5e06180f081db03b467192932552341c2cf8221254a03b41ab83bd07a20f2461c8cc5011e06240e288051012468c43287ed11b217b43cf83a305820b8c1618c8f0d720c9405880c101c62b5a202cce3049f129466a41fd82aa0dc2076cd0b12464a940fe83cf2552341c0768c3919c6167493290b881db0f1c6628761079e08b49548d0717ce0ef40f280ed15ae089c94d40ed998a30e407680ef191e02f419482c305ae41d20feca11077a4aa46838d0b254a2e7411087c10b4217b41ab928118722f9c1278ce3030b1f0411085a10bda236447d88912346235c449808f252a07140e4846b0f121ea43ae875f0eb607f40c2818709fe1bec47c887f10321f14224840508ed248e9548d071a160ef424b892325122b5c1139195173a0f1c66287612537338c94ac7c10b3a284a8cad2a91a0e089c3e083bd0b4217b446c88dd23461fb48ca8089253546568ca81c4a513125c9548d070f820ef425c8ce319aa33bc2ce9295173a0f3c1e38c39198a1d843c38917121e237c43285ed03e60e8c16082c325114a569548d070b3a0d5c3e08be7077a284411085ed11ae23649408893234620e444888fb1872093c04781c505ee1e1c235878903fa1a2c3d4875b07de11dc37d840122c9248e24b92a91a0e342c3e08be712462b5c113832f18720f3c5ce85a12529248e24b83572552341c68587c1077a08dc1f38ce30b3a248c1e783c71872331417187610f0e245c48788df10ca17b40f983a292474aa46838d0b0b3a2f9c1ab828705321f041de8b9d044217b446d88d92502216c8d188fb18720f54047892306520714647878703f6062c35c87a71a06) (q (ReplayFast.packedGroup 6 0x35642ec8d5b0416296c3538d5f0b0e3c5c9a385c894b73a1c2ee8d1f0f76085c2ef84231dbe107420b8e51064e004c64f93170626399a1f8d4711de629ac2ef85d90bba35dc2ed8d750b0a3c5c21d843914b634ac21183f107de3b7c8ec8d6c94d751c477985dd0bb6177c2198437086a29ac69b845f07e20fbc78b8d8708463b7c8ecc17d0a1e140c20b84151c0e3c7c787802f0c8603f436891d8a91748a42f34b6989fe13d478f947d1e1d1f9e3f387da96c32d842ed8b6928e2522aa46c5dd1681522e5ab84331de5522630e86aaa90f18fc8d94db99baa082c6dc83e4a90b082c1f254838f2a170aa3fc5dd0bb651e26ecc4ed09fe13d46ec8dcd28fb1b749065479821a1392a39c3ed236136e66dc82851b8e36ac14e8db4a8d7078c2e34dc78612249a6dcc42d0c5a51f4a39947110e621f443a8dc710a21fdc41287c91ba251aca3c8da71b7236f4a3f948304aa36aaa41c63f04b60ab46d794818c9619c2a3fc2e10612094c6d54db98e6a1cec6ec879723a21c4436786dd0dbe13b46e68db901fa0cfc1bd8124a8fb10b431683f710ea1f24a3585d90bba1cd443e87e128fa1542a3dd47b1b8551f62ee85df02ca4f1c0308dc3006a51ee20e8daea8f31444a365477861251d631f92b4a8e751c46e38dd128da13b41fc54718bb6177ca37c69108a151b62ec85db0f36170aa35c62d0bba177c9bd8dc3083a36bc325842d0ce5371e22f84691b8d51a662f8c5d0b0e316aa33c7c10f1151963bd81a507714b0618680aaa3cf479c96046d58daa1d841a0546384660e441f35461848e091415b529f808e4a7a2f5c5d10b321bcc2f592290e7d517e96e8670a8bb00f413553ed80d2118c9f654598d265162a2dc4cd00061032a28c4bf0b025142a2cc3a505b9515e3cd944ca8ab06dc8ae54538ede15daa28c5770aae118c6a9544f8aae354aa26c69306061aaaa25c72d0c4d51263488454a88f1a7422b5445a54a094aa21d43b0f7905fe0bf8177043151062e1819b0b9950fe2e185cd287b066c2bf543b8aa61c942a554398546226aa1bc649084e00dc205543586be0a02a19c64b261550c632484270ce550be0b2854aa85b0d7c1a7542b8fee0492994c731265150a6306860b08f61064a13c01308a9509616781a10765504e08283412826095a415c84b1055508e01381412843006c056541fa4ee0feaa0ec28704a5506e2b19210a8330d048c083c10df9505e00d80a8a82b18cc3698255067e504e428881aa8231d4c8e7540f8dba1d3c38954038f2e0c34a01540d820a1b5c267540ba74e23aaa04c795280f18f438a540586aa0e02a01c63d28031a4435553ff8ea61c4a035c51125d500e611f806b0072001a9fec7d510f94fee0b6842d24454fe600980a8a7ef003400d80a6a7eb0a2c12a53f38f361aaa9f8c42b27c14fbe39d86faa7db155c22353eb8c9219c29f4c6dd24054f9e12a8cfd07ed4f960ef80aca7c71cd437d53e187f246bc02f53df861e1a4c16f53dd82ca488a9edc2ab10fa21d43f087c900c20dec8f853d98e261cd48f853d785064f560049128917f226445f53d3820a1f129e8c149264a1ffe3ff8170a79f14640be854ea79b1a448cc53cb8c7a1e5438653c98ac6138a90fc4ff243d4ef69de8254a78f00dc03053c58eae1cec07653c382da0a7c9a853c18a261c529dfc6dd021a143490153bd903a1f249bd53bb95ae09529dcc037276f05b403053b580ce02529d9c69d01020b7a9d8c8c111d54ebe9528670a75b230429053ab88de2baa958c62f2562226a9d4d17500c14e9e2eb80bb040534b6458882295bf2b7c57c8d2d093a2b929d2c65f008e0a0a9c1c16d27054e8e3489192a743004c053539f88f644fa9cecad704ad101e3248406a737158c8c953998d9e133a9cbc6dd0e194e56128938b01294e4e25c80f0a3ab1b4c07d9393067e215442887f511f24754092539386ee0de49c8c12524861bea9c7c63f0616474a9c6c5f10b994e2e3f3881ea6d74dac12a53898c721c4a888c1e122214e1e3ca8710a70b06e40935383824a455444d5381884e19249bfc03708194df6092915504a94dee210864923e14de62919206a6ef148c9bac65308354dce36b810509994dc6086813ea6df2d145a1858716914db612b936b8df64da647a8820a6cf183c9b2c00d04bd4d8e36986faa6c3494c290535f8dba48428bfc4b922fd4d761eb876111cd4d6e5c78cd7078232e29acccfd04a54d5e30b841909bd4d5612482470645137e26f8532a56f1b9c95b53538be212f2165c025247e0b2a981c08b043e0712166c325064e0b341398626a57702ec95d48b9844e02d498185ee8f4702d445f88b91132235c23b87a326890f7e11983dea6a301848ba8254a69f06943bd857aa4e31f04938534d817a02fc012534b83121d841d05349847617da9a3c3cf07c94d1611384ab0bdd4d0e38f814f06b94d0611b933f871e0f9a99ec5a103894cee0a4871b0a3d21a642d8868a67316a44915337884642aa99ac29f201d4cce31a83f892470f044914d638b0e358a80dd33320360a6c84d533385520a8c80253318bde4cac42fc85f11c54cbe01482bea65b08840c58589251f4a3c935532b86f6051c38e835ca653058429953278ebe284a992c71b0e7d310e0a381491885044608a811104314c8e2698550977316742cf85851771) (ReplayFast.packedGroup 6 0x2d94a358e070abe51c4779845f1e2e140c78780fd1e3e1b44276863111f223f447f88a910f6133c1fc843b0846001aa35c55f28e23bcc22f85111e2d3c0e272920d002a185c8dd4edf87e205945b5c5d90bba152a2afcf1f0abe13b453546d58eae15422afcf1f0c620fec43c88f50abe1b4436a86fa800f001c76f46d587e23c7c2af86d5023612fc0b28735241e2dac28b4da3844a1f0c9358c9fa4521d025b5c5d90da218c41fd887911ea21f43fb8b698bb623268ae86fd0f5306a45b546d58abe2da41f881651c0e1ea439a86d51d963c5a3d4cf1f0abe1b445b4863107f621e447a86f50daa381c3bf8f170bb2176c28885c28dab155c64f455f96d23c7c31883fb10f223d4439885110fa0fc46d185dd0b9e176c78783ed23623a7401c8b551c0d00e636987f70c62460407d86fd0df608740c586d506820cfc2ca855f0782051c46488cb10b621b4407932b00721ea25b4cf1f0c620fec43c88f510fa1fdc439885107e2368c2ee85db16d23c3c1f691b11d3a090c3698f031e2e2d54703918101f61bec10e81ad067e02e42d086fc817317642ee85cf0bb6177c6c68d7d029e4cec05c91d9917a200a781cf1f10f223d443e87f70c623c0c3bf85030bba176c1f691b11d3a1764a3f85c71c0e06a48c04f039e3e17742ed83ed23623a7436986fc9d9714449074b699e3e18c41fd86d110f223d41f881650bb217745b24307860e52525aac50728fd001e2ee85df083a105c728802f047e001a535c4ff09e62da470347ef82fa1d5c91747e9a4261d4c91743f18fde0fc427687e91baa51c4779850f1e2e117c5aa83fb0c6a29aa5aac3f10fde141478794711de6143c78b85570a26381c07e8b550a8a13b4439887d11521fdc26781230d9e06ec8e88eca8fdf0fc43f78f170a223c0a3e7c7cf10f13c0e3f78f1707e2140c3f48dd51e3e381c3f78f170c620fc427694711de617642ee85db0bbe3c3c07e946b08b63c0c9a9922323b2108c3bf8edf0b9210540519282a8d73c7c1f884ed285750ac8b047ef8b020fc4a388ef316aa17642ed845f0fde04cc921cce11722162466f47ef9e3e13b42ee85db1c0e145c8b083ed236221f474e87f701f604921f8c5dd0bb61fbc78783ed236251fc272920d28fa3a7470380f5002a185c3678f1f23763b7c7438f1709fa51c477983f10bbe18c422f922307fe3512743c5d90bb613fc2e185c50efe06a43188ba38dfa490c8c047ef8fd237542ec85db17463c7c36887ef1e2e170c2e2877f0352078431884f31c0e33e40944ba393161fbc78b498b8bb2176ca4147efa8e23bcc2ab84ef28e23bcc2ed845f1aa51fa6a388ef30bb61fa471a8f1708c61fbca3e8f0f0aae13bc6a947ef8fde141478747ef9c6a144c78b94711de6155c5aa808504224a74276806907e217742ed85df1c0e06e407e898b176a048c5d187ef07fe1f1476f802f082d38d63ca850f29352d9e3ca85d90bb614542e147e99e3e1fa478b8b671d0e51fc78784f328e23bcca508e350c6651aca52c46107f551ae319947f1e1e1b442ec85db10fa21e441288f504ae1bf417a877f28d63b2aa50d47f1e1e1b44a388ef300d217642ed863f08c218c427983fb10fa21e43f588f50dfa1dfc2e381a9256a0b8404b4e878a222d9ea518e0729423a1c5b354a3810a51b62ec820b0422176c2e2946d03cd5286a3884611de53a1e2ec85db035206dc2e4879b1d951fa678f94711de601a42318e872946381c0dc80970fd21fcca5054a39d0e51c477984631e3e01a431884f9291a21f43f58825012e06f4765947704ae38d2743c2e11e3e17742ed94a3294a3c3c08684eb0c1e4ad474354a59e3e13e4318948d10e622a443f94711de6118c0348b5507e2176c36885570886133ca0680f51d3a05f4a528edf07fe3342a52c2150bba1ee42ef841d082a0dc430b834ea947528c7034e879d0e38d2a51c4fd037251c477984632396458474e887d29221fdc78780fd024552860dc84fd0251527e1fd8cfd04ad527630e84eaa85750ac43e549b8bb2176c2e154998bb6177c040869d08b12dae3bf85c896d351fc7874b6789da1444281850f1c0e3c3c78f916101fa296a5aac5db16d217645aa877f0b9206a42e184ed0bba1444281850f1c0e3c3c78f863101fa1b4409187f511fa2d969f18550817302dc05c87c496bf24143a04b5596be2da42ed8b5516d61e5478f851128fe2d9c2798f0e96ab51c47798b5f16d214441f885df28fe2d542608f0e96bf176c2ef94711de62d7c5b58b6508662d725afce0728e23bcc5b485db0bbe1e5478f949909fe2d9c5aacb5508662d7aa4ccf1f16d2476627685031e1e18c407e86d123b1525ea3b938f03d1525632091d2a6df17642ed936ea92717642ee87350aa152462ee85db28e5523e9ac83faa91b11a41fd4e8785e23a1a8ecc12519f3490c37e4b699e2e17642ed8b451686161459d4b6184160f9a535d38f1c690fc62ef85dd16c20fc45358b690a22484a5b4ca6b07e2484c78b813316d217742ed8cf90b122e5a5b4c5d90bba33ea535c5d90bba176c5b48a6b1e2e47646c6858b1ab5476678b85dd0bb6165c2c18d589ccf00ac1304a6b96d20fc453585db0bb2171410581e307c52da65b48c9fa8e23bca5b4c5db0bba361c2ef8d6d08663542535cb691c0d296e8e4812287e352341f885db0bba)))) (q (q (ReplayFast.packedGroup 6 0x11ce317825288e310b49ed44478d260b7221ec50b28fd07de325864903db383c20e8e20836b1b7c28a9408829b13cc8f4414b82fa3b2a06bc42107f1024e01d8df701260214a3680070a0637fc316846108420fdc43987c700d2034c2ed8037286e10346908a330989024e01d94a3000e37cc2168df708c218b42ef85dd083a378406984ed07f621d43e486710522379a01dc085000e177410582110b9e177c0f680931c0637dc6cc81e91c1a01a4231862b09f25234439887d10ea44ac43f87e10fd61f24069803b088e181c3438689029a37cc20e8de1006a10b406b82970f8a47c4030826d02961cdc39d87391e2e05c20a6ce0d1c0613e4315948d10e621fc2318069010a082c10881e90076111c34486870c0e181422185dd0bb6108423981b51a6e13e4315948d10e6100c0a687c4836b383470184f908c6176c25f85171aa505360a684f90c56523443c88d111ea36642ee85cf0bb637fc1f691b11bd604040da871b0df506d628f88c3117a203c47481b50bca16b201dc0d309f218aca46887911ea21cc3e38d990bba173c2ed85570ab637fc1f691b11bd6090c36993630e6e1ce440c8687087a23ac46081f70a3a147c210803b081507de2ec85dd0bbe35dc2c48bb281a717742ef864b0c92378420e8df28127130c0f6800716aa18b4234809301a63bac77b84ef0da20fec43980eb103208f41208e25148e3972075c5dd0bbe192c3248e47083a3b42069c469000e18b45aa85dd0b9e177c03480eb1b423c4c27c842d23d221cc43e88750f8e21fc3f087c9088e11142ad81af01a63b5c20e94811c91034e324803708e2034c20641af855239fa075c46909de4fb444383fa8127130c0f6800716aa17fc0758eeb1e2601a4343868916aa024c06c8e7e81a719cc03087370e724ec499d409388d213e4069862d07f621f43f580d7085a21d43e48da10b9e024c0de81af1d8a51dc71682a31c0e4f8439b873900664632069c42d0c5a0fec43e87eb0062034c9f0809505460aac14b82e11c5a3abc8998e4881d718142ff84c303da11a4003862d0b9e13bc1fd887310fa22a43f58def1b3e3bdc21681f7281a13242678005000603fc0818b650d5e156472380eb01ae178c06993e1012a0a8c15582e11c4a44cc75445e3913a11d206bc469036a035c04940eb810a085c105849701b603ac56e4559885a21cc8958469052e50cc13587e727b602ec90d41f7885a11a431684ef07f621d43e488730f8e17fc2ee85df03ee50dc768841d1c8e11e614b867083ef10b46cf84690b9e457435785590eca11a431684ef07f621e447a887d0fd621cc45487c70c0a161c37a87370e72239c47588d710de07dc23c85e30a363bca0fbc1f7016e3b7c2f745e390de080c2f18474a2bb17646914f179002246a779c6050bfe516a262c4c508061f1276fc4690b12128c0494e078c5a10b415186729bdf130c23480070aae176c2168d209bc7015404947e7836a035c3f3809298b717742ef8e55083a3b8a261c4c317572d5478544c39dde07b426180071e36118431584ed07f621e447a86d127c607b42618eef000e3c6c230862b09da0fec43a87c90bb217745d5873b1d6605f42a84bab800e10b43f4862b0ce60aa474144c39e3651fc78586d1000e18ac7778069175613cc23085dd0bb6177c6a88d531a8a0fec262843d098621ca3f7c7b90fde2daa62cc2f11d052eae11e82411c623994523c63f05fe4ad23f4c5dd0bbe192c32485fb9c9a107476d41ed800e17ec3f48ef31bc607b22aec02f0bba177c20b44c390fe157422241ed88c2001c316947d1e1601a42ee85db0bbe07b46a88d531a8a291c1fd84c3098a10f4439855d8f8a206401784031dbd07b6230947d1e1637bc62c86ed010a176c3538cdf0bb2177410582110aba13046ad8d5f0f821e0c48b88df244e2eac1e781ec98b317742ed8c5b098231626f7c2e11cce38c417582f51cca381c7644de39de61ed4a288def28fa18b423180690bb2176c21683f710fa1fac78b915d1bc6025a6f7c463010a37baa28c4ef28a14576231806928fa155c2c78f170c5a025c3f5887d1e3f10b41fb4f1785c2399c71682f11cfd3bcea3e80851dd63bbc23484ef1bdf176410582110bb6354c6aa85870b12355c5d4879703d91fa63f48b6a9bc7166c6b045fb810a001c105821109da144c7018df703d2118c03485fb0c5a5234439887d0fd6209404b81bd1bde3bcc18183091bc6379c4388ddc91170a746f345fb8a2637dc78b88731c060214105821103d23c7c3cb82e109da0f542828dff0bf637ac1d28de305ce379a2fdc557281a22b444593ed0bf6523278bcf171e3f37bc1798de69e2f0b84042820b042207a46fb8ef31c053c3e2ab940c9de71e5c454887f09da0f542828dff0aae4fb4a06868b1bd60e946f14edf8c8646ec76d4eb78dbe3a7608583509d0f0bfc7334e078c7a37563cb944c87e318d412b4007800e3b7c2898e0707e217642ee81650aa21d4c0b68eb699f3176c2ef91a696cb176c2ef8d4894d717642ed87950b911f9e3f3805e8abf00f4326840a800f17642ee85db1e3e157ca3886311de6117c2308f171baa001c53585c50b8606a40f0877f1c0e23fc78783ed2362483474e86cf1d0d23fe3688cf922b9001e2af94711de6117c78b8f1f0c620fc40b285d90bba13b42818f0f0da2) (ReplayFast.packedGroup 6 0x47c415581029c77384427a87d49bff38443ea86631b3a07b439b84f70bbe177420e8dff055238f2708c5dd0bb63c0a6ffc5d90bba37fc706c7350a9137fe017842d0ce623cc43d91e883db17742ef81ec9bc31cd49074d9d885a18bc069c0d3054618bc01793ae9b371cd45a1c1650aa1291e085814091d31b5c19f84cd26861c7c9b0464581fa03ec32287d50dd205aa36ac5dd0bbe1b52460c2a30c5e4e0c00193c28ccf17642ef84bc8c8f0e9448646458bba176c07a80fd09d61f52301c1df25cd0b162ee85db0da21b4c3ea91b102d509a633586fa83ef18bc14e8a47254a09520b5c5dd0bbe09a2069c2a304a900be324864b168600bc27680b789fe13d462d947d0fa900be5a186490c96034c1ba8b650c8e17e430086030c8617742e785df0c8a316c3a9842d07f221cc43e88a90fee07dc20e91bb005e230471f94910faa03f426784cd2446049c3e2818b029214840b582c5016e47620fbcb430bf2034c324864b0c8a316c3a9842d07f221f4412887310a20dd432386010c86391447488c11d1a1b7c1a780ed002a199c1408255055a07da460c3f910e622a442885d90bba03ec911833f02ca059c1ae854d10ba141446087d50a421332474c35306be3a3407d833e8c8b10b45a1866903ee192432580d30c8e19142fc86010c8617742ef924b0e72199c47484151c8923a61fc887911ea1bf4925837516ca17742e785df083a0ab46cd88e910b63674746835906be2f526cec3f910e6214407d833f2656488a6cdc2ad0bb61d7c5f14b658bba177c6ce841d1b3519a62fc86010cd12d0e324864b01a617e430086630e6e222c0fb8b5517661f5462d84f30cd319a492583f90cce4a02334c5f90c021994334936a92374da412a47e98f6a17642ed936f168a2d0c3ce858903be2c3236acebb083a390a134ce8d083a38fa069c64b0c92040c2ec85dd01a65244134811b24261f5407e86d48fab17742ef8e49083a3b5a134c7d50c96192408182ab01a617e43318737111607dc134911902ca0d4c12a882110c60e0433288c28fab192c32481030f72198c9e28c5a8fa317642ee811b242615421cdc2a104a90b162ec85df19ce33b428785890fd1034e162921301a61924325810307363a3407d85d90bba1b562a585f909da4fea1cdc64305190b1610a87b906de192c32481030bf2190c331811b0e6e07dc150826902ca095441187df051a39142168061005e0afc140428d8bba177c20a42698bb2177413485130a9509a633185d90bba1ee436a41038bba177c752841d1c8103fe2ee85df28f503ae01d80070bba177c3ea864b0c9251ec00387d50c96230c3248c5b0c8e191430086430bfe09a4445810b0bb6009c9d180eb1bc22d94317823d021652443da82110b9e0ee497f835f1b3639247228e3b1c8646ec03782e9005e0a34129881b104620843e888330fbe23d407f810323be0b14030805f073605940598223027e203c276891b0e721bea6f0c027000e192c32486430c5e378418280751c8a46ec017828d04aa208c3ef916f00bd36e6182832726311f56445810b00761eec10b87d506be1c5c97f861702fa37fc1d283250506002409c81df1b7137fe445835f25fe00ec3da8211077236e46f0c35f0e2e18741828de08fab222c0be87d49bd744ac3eb47d5800e09a43178deb0faa0b8414687e7a88a19c23eac88b0fce230c3ea810b0f6a0844013813903c2077c1dc879d06a237be30e860f0d551f5601d93191b7109a6445949111861cdc01d80071b5638e4716862b0da209a40fb87d50d26378603a82dd074a52120fbc5dd0bbe07da3eac5db27463894708868b048218aca488e2d0da2009c0858817106e1f545b2c1df22591f5670885db274638943da82111c3a0ee497f835f1c1e385412082e506262382134c5db274638943da8211061a0c1470a83b91c224bfc120868b06a60d7c707864b05220c4c40b87d504d1230e44587370076001c3da82110bb6230c5b28e2d1b564e8c5b38e251c6218b422f84ef07e621cc4548f0f1c2e3adc36f91191bc237bc6ff830d261d37fe3da820b04224c641dc919723a137de03a82da9bdf44641af8deb8f76085c1934de191161b7c10583e30c7a1e5c9e04bb38ea62eca146c29d051a38f26cfc7e111092d965b28735111600ec00385db1b724e8c6cf829d05422d9c74185db27461d4c46185db1d5e3aa42898da189de117ca274d9f8c5e0954411881d10f61f241fb867301d62d9c22f87e89b3300d49a84bb382fa2eca5b2cb6511152ece289920e96cb17642ee85130a91230e286947e91171cdc01d80071b4e3774216888b1185262e1af834c911718bc216888b0bb64e8c6fb83f707f2117c276898b1c05230e01d8da7000e1cdc6ee8e0d1186176c9d18df70c5e08f4069888b07ee2d9421cc5db0bbe10e421a8cea911721d43e4888a96cb23943e48de7148f18bc14e8670911718bc069888b0ce128ce2ed85df00ee1162461c5dd0bb61b443698dff28e637aa44ec1e10bb2176c28885c48fdf085c10580f08fcf00ec6dc4765869e0eea39bc03b271e36e237ac50528f91a26284947c8d0f203448d45e5a5ba47c2049c03522f500eea38803b0bca024a303c3bd07c917962888b670fdd156e08581388ab318bc178829d04a5025e1fd92df012d14763258035052e09aa261c62f22d9)) (q (ReplayFast.packedGroup 6 0x264a775c00f002248aa76fc62d1e3d300e60184a318113b2e2b18456873718b41cd4ec58c9e19443de42898512501275dc22d268d39762db8e5c86b71c741ad4ea9856a18ec15e4ea18b664b62746c07500e20c92735c5ed260211da72ec4d31cab066c2bd4e498f6e1ecc375922a9c8f00540ad93569c8b1a3431b86269c87195c20c4e418082086257ccaf91c822bcc2508d4a9c8312ac24f8aea9c7f09d41b84e3da03638ee15282ab266938d611580bf0431387627c84ff1fc537362158dcc9c1f108421490269c1b3834210841f22113836876842921cd37fe325826a9bc32aac61784a3186d3736216842321c936f6216842320bd36be905828102a649425d9c21116d34adc1a84b658bbe030c10c4b5d848e0fa432f91a092db1624935496b92d625b43134b558d9a0ae4535c6b5050528ce1e89112942b1aec31349138bee0814104857d0f6620c2474c07f0ad6115a464c07505b9230e11c84bb01dd1fa60c1820f14291bd60c5864784420712304c2ad1b8d0b16369833e83db1f0c11292c5267506ce2c38b5c835f0c1405440ffa2ae095205bc0ff035e00e42108663118600e4210862d016e0fe443e87e1277106be15580ff81d60b1414281b30ea652148e786631766222c01c84210c5a02dc1fc887d0fee06bc07e81ed01fe182414e8db5270a3a0a304c2a91c2903fe07f87bb042e08543dc86410c12096c00482fb07a20c948ed8617122503fe36f835f069e0d3400a80fe836706cc162c1ed007210843168663058a191c6de803b016e0fe443e88250ab239aa323c2c50072108431686631766222c05b93ba858b07b401c84210c5a198c3238dab0e6e02dc1fc88750f920b1236ac1b7024d191e01c8421005e18b4331803b016e1916a2f83f8858b00bc33841af83da00e4210862d0dea00bc3318dcd007602dc1fc88750f9219c437a81ae83db00e40f682c5016e1914210862d07f221d43e4802f055219c2322c6f51cfd0b162108663118507b601c84210cc6230c01c8421271e07b41628e351c610b162ed93a3058a38920f6d38f054600e4210862d016e0fe443a87c910fa20943fb8873115200bc33987350bb64e8c07e812704aa06a47128a6b1c6207b42ab939923a1182632082ad04bd10e63e1932c83db38c40dd8e1c83670aa473541ad83c24542075c0390cc606b44458b551c9203ac0d98421118506ce2798e5481d7198c0d6888b007636bc39b8e0f16aa3924317823d007200bc21c8e5503661b440b281ed0842492c1fc873510e63b2c45488191c9a1a145198e4701d63c3c71f41ed8872395433181ad0e6e383c31781ed007110e633181ad11161cdc707862f00722ecc72082a108424eea0d9c663035a222c01d8daf0e6e383c31780391caa06cc0f6ce4105421cec9de41b382fa2cfc0be85110fd239320d6c039016e06b43168421244606cc72a81ed016e00e4210862d07f221d43e482150f72059490787350ea64dec720837106ee32b20d9c1ed016e00e4210862d07f221e447a81b31c9206b436892230df605946f041ed816e00e4210862d07f221e447a887d0fee06cc72481ed1c9a143c72a86d10bb22da20f6c039084206cc72481ed058b176c2ab845f1a4107b6a388e46836702dc01c862d084217742ed83ed236238fc0d685d90366141472a86d32446366c92541b38bba17642a4947d241a1cd472a86cf249506b62ee85db01fa03ec72494731c7d03fe1af82170c8d02de07f80b70c5e08f4276811b007200bc2ec85dd0bb6177c27f8421243a39541f691b109ca483475080f50036005430b86cf0c3a116477b81ad067e0d4c14082851c1a4ef20d6c85510a621ec304843907ed02de33180ff016e13fc71c40b789da046c2ee85db016e13fc90e8e55055a13949b3920c82d7183c12f40b789da046c05b40ff89ea13b401c947d0c5a05ac757811b242603fa0b5c4ed28fa13ec7858753270d040e32093fe81ff483c155816d0e6a242a05cc883104502de2ec85dd0f72484c3ab854c807318b405b80ff0faa141407f87d50bbe177405c841d016e13b48f4887911ea21f4439842d0cc636740f687370072140c72640ff820636740f686630e6e02dc27691e910fa1fdc2ef85dd0172107432084ed0c8a049c28780ff1c99040e25f80b907d202dc27691e910f223d443e87f70cc636740f68737023617642ed8c5b0a2e0b1446440b9816e13b48f4887911ea21f4439842d0cc636740f687370c8a1b5401c8edb0a061f5405c816b2446391405b84ed23d221d43e4842d0cc636740f68737005e05940b68103055a0d7c7218394817347a443988a910a210b49fd922302ce23a201ccc5b0fee2144276864502362d942ee85cf0bb6160428b83ed097e46c4162816b0486460492592230dfa0cfc0d681b30072168405c46d59c8a02dc27691e910ea1f2443e87f710e6198c6ce81ed0e6e00bc32085050faa143c71e8edb0daa05b408182ad04be002c6ff8165072a0d7c0b54dff9152176c2ef82430dae3c3c40c8ed10d0a116236ac645024603fe0dd81b90daa477407f40b78cc636740f68737016e47a443a87c9085a37fc01785d90bba38ec2a68e438e6a47c41548e709c7710b43318d9d03da1cdc32293dc9bff36740f686630e6e37fc62d86411c7647a443a87c91c7a1c4c30b828c9c7b10b401787350ea6) (q (ReplayFast.packedGroup 6 0x53fc30586b903da1b1c11b92611c1e1adc076867d0c7e53bc8338bbca9ff4d0407654f99bee0b6c03c80e8a75f4e9c074529b8c7a383207fc0fd01fd383e94d867f050a07b406886b7275e12ec70794f3985644266168499185d383e31f83391092207435b86290c164424a5c8c2b04a614d481a84151c1d4ebe35b93af29df539461b53afa53607b4919837507061adc35c86ad18561efc61b8c2d18362c946178c27044a167405d871d1cd6109c64f529b83da08dc9d75067a536419aa5cc6f318614bee11092faa0d340dc834828729715396617849f185550ce5e2849f1781419e81a828720cd4ebe363863f0c6e1adc35c860b01e202fc13f8e431fe637345e051098d8e18fc31b863d0c524424a5c9036a5370a741488ff09fe70aa4147829b1fe522666e693af05711e263df86f30f1116e62dc92a083db1adca7981ed15962b3424c8ac88f5f2b2c566849b15a907b6a7294ef01da53e41ed94f329ca1adc3d986ad03da4c7c8e083bd15962b3456285d70e3a4a6c88f91bf158e2b643b087bf11ce1ebc487889924fe4aec896858108620724569529ba9e6539456594ff0cfe02ac5458ac9011e1b1c2168fa083db53cc0f6911d223e46fc1de8ac715b22b2c53f929b15a907b6a7f94f929e6539453f94ef0d6e1ecc56581ed0d462b620f6c7bf159a2b5454582250b3a338c04783c31246235ca19947f158e224c0d2811f25762b3c218857f097e134c0f68ad08fff1ffc39f54ffa9e62aaa972c1890ec24b92a77c67f29dd53f611294f511b624143e1837507062b14213930ea9f71c749ae54f9a9e61ae455e54f78d6e12f2a79d4f306561ae4a7b8b30971302340448b88a9ef015ca79832b0d723202a7ac7c30bdd2dfe0458b7e98af12842538c56a9e753c4592521ba6ba486aa78c057185553be995838f0c820afaa76c01b29d7005406754e9a4b217a2a73cabf06522a7aa72d4e10d725372a71c16106e5538635c94d8a9bf18dc31f86c729915376a6e832f06522af2a6eca9906562f3a601c5e10952300a844d089062641a2a6dc21d0f7e1684a33d2d528cd53665558bbd065a306a5bcca87065a2de2884d109053a40daa6bcabb065a3092a6acb7b023e30c2a2ec3870ead400680082e71e8d4f061128223154946968d2926aa68700dc9c08d9f00bd4cee1c182be9fef3fdc79b82e31ea93fde17882e71fed4cae3db838f0ead4bf69e0945ca4a70f6438f92fd2685333e6678ca72676494c995435786ae11daa69ce0f206953462198f96a98b0524a6254c985525322a67c14706b5533619d835aa51708841df928aa99715f42bb819f2405532614d9034a98f1f0ca6054c587fe1c6c29054c385c60bc4a5754c1844a4cc28b2d1650df952fe2d8857ca97b10b481d513ba276058aa5dc71d06f61d023c4c5a30f1152e6129881f10960ce2991d3230aa552de18988e0a96b06940ce84e8a96705841b854b18662094aa57cf59084e3d72198c81f10960cc2a56d1bf0e2152ae2889362a953038455754a7885a2aba841c42321055176326945ca1970d3c1db50818846432a415c423210109ae415826aa94721641ae54a1909220741295307a6b243920f9c18b10ce4c1a0e4d3fb0af9071e0e381f30391527e48b9306a93707ec0e1549581162f0aa41c85b06b551fe2d08ce3234a0722a3dc4ff22b551ce20c80c9064151ae9ff80470d86390aa2dc5190aa151462a985510a0614caa27c0ed14fe0dec562543381da2b5456984391515508e154828f20b537fe6ff882b90560cda9edc07327b5504e03b80a8a813109c79d5405834a0eea9ffc04704fd4ec602193b0904f192c28e88270ce14fee0d2819b07a94fc6022852b0835387670e8fe6a31b1c740a3918ca287450c10c53ef8f8608942f753eda7fa455a9f1c1df01554f6e0e880a4a66b009c99a53c58e3a309a9e1c009274d4f06417888322f94ef61898bbaa7630d9414053af808e10629d3c07303a202b29ccc85b26854e162119026a70703849f8537987520b729b7c7c3193d4d9e06c8faca6c7078c09e53618442327a9afc4bf03d94d5e92c85eea6a30f241a8534ba27604e29a3c5c101554cf610980e8a3ff47fc02f5233846e0f9a3b4c76924654cd60ef813900360292996c1e501554c9e08884ea993f327c2f7531b88fa44fa98cc50f0aa54bee97d85eea61f1c743a052fb91b61c745af52df81fa1f128d7c05f235e0fda96ec0c106414b1611580f0a57b01d405452a583c2508a940c205041e03a26f5c0350a3a37ac02f524d8da603ec1a0524ba8be0fda90ec22b01d1486e481873ea3e3004c16d51db80fa0b6a04ec24701392476107891c91ff13dc47f51d98dae504a8ddc62d27f50b2e9aa82ca859b1af416651b18baa486a8bfc7b3263506fe11281bea2f7032497d516f8c564fba2f5c7bf0bd545b62c393268f4712843d1515d85564e0a45cc4a311713916110933c8c9f193c7224bb382262eca4b6c22112d9456e31a949e8deb162437a51578c5a035a899c3db274d44b605d92bc8ac3064c2b04cf58b1e33d2892c2452499241e3e18906a1cb18d41fb4e3f82ba38fa7f1c2972865137e39484de9e3f0f049a54f178a0e4de2671c22119c5238612088e09e2708f48ad4f03860a4c6277bc50d26bd3bce061917e9ca3176c89240eb81d639424c9c32d0656) (ReplayFast.packedGroup 6 0x89408f9259244d2db6211902896ab13542a94403844a53d446d88bd0e360524290840300bd2ccea6a8b248a3f147c97984bf06761baa591c7990e2124be498892f0c4d2c76152901a956b1f0459141ed8d4607b4a3180ed163a2ad40f6823307ce0e141ba86b70d722d541948c8518fa32446468c810e3a1efc335853d261e2ccc6444b55963a2ad435c860b03da340c11983e7070a09f4a3186b70c1a53745f28bcf17d2452c25d8543239a4c54a82950921112cce48483ff029e4eb258ec1ed28c603b42e88ab503da08cc1f3838506ea1adc35c86ad0f862c741948c81190a31f4648866b093e1c749878c9f120608849ae8b85223e31fa58ec7c30ba207b411983e7070a0dd468186b70d5a54045ec8bdd17d22f5405d849f0e3a2c745b8911f17ae4d745ed88d7164716742f34b1d893e1f0c35685a1044217ac7358bdf07fe14e45f04ab58d721adc55a8b1d03da08cc3058d0307ce0e1413e860d163e53646158c37183630bc613914b097609942d88c2d2212114461a843320c12c7e6818bbc963b07b4a3180ed03da2ad458e8543186d2c7635c81ed1a06518c55a8711163a30ac61b8c3b177a52e419686b90c1607b4681823307ce0e1413e86b70c1a18a43358b1f04ca41bc31d86c9085641a258fcaad187e310425d8499262a422258ecc1f18420fbc60e4ab583da340c11983e7070a0dd4a3186b7156a46fc07685e129de1f0c6158bbd184e2dec33592fa956b07b4a3180ed0d6e1784a7781ed04660f9c1c283751a061f0c6158c2d18762ef4613866b0b3a522c98748958f864d8237acb7916d9100655a832d178d0d5ea6b8bcc83db1bd41ab840103da1ae431b863f0d461b1c599832916462d5491946f586ae2c92332c07905b50d5e35186b903da48cc1ab84bb0c6e18fc5aa86b70802199444a8b1d163e0ca460884990de92c7e35b8c6b2a0e2f3237ac40129be2c7c5e643578cca07b49198375046e100435b86b90c1a182c35686c70dea4d041c392610c7a18fc3518895182e537c5e68c1917de40dc0a38c43182614dc1ab4c43844a165c27f94e88deb1a8c20086b70dea310c6a18d85093235a2621cc43094a127c6a74c439a4e126c69746f58802342435b84010cca07b466b855318f61bd48894c17982e0ca460c849b1821305e63c849b18d50d5e58e83570652305c608950f17dd0d5e6358c43188e31cc05d8356912b302c1948c5e8f4f158444a912c8deb15441de87b3044a1bd472e8ce51a0a16142f488d7112644b467846f5844a33945cf859f011e17a446b88d91126468c37a81c519e234140c187a7257531ee3d986ad0f6e317c63d8c7918d61f0c11285ef11b6235c45e8893298a44b450892bb18e631dc1fe843109a6527e2bf8c97841a14ca58fc32917d12c7662a83291801226664d8c9709363252332c4010d721a8c64844019132540ca698329080219fc58a44018cca07b425d94d32a06452c2c088990d6e182c356911324660ef458e85410a6a16bc20a840107062c7a590c14f2a192c7e59c8b3d16762d0459a8499163702ec58cc14f06ad100619486b716362c6458b8b21163e10043df949e963b07b444c94d30652540c58e934116292c760f686652a062264a699233097618fc31e82390d6e1ae4306860b16aa0ca49308b1b16322c7458b8b210de6126481b54d3aa06534a404c785038720240e155078932537aa81c1ed0cca226435b86ad2466540c9a083870a76541c1948bd917ba54245ea8be12a1f02ec0a38356aa1b12641ab55078d6e1ae45e7950729bd540e36281ed2466199425d86b90c7e2d54a81550b99b612646735503aa06226435b86b92a0e0ca4a84cbd917b612645ee55079902321424c8c82aa0b1bcc5ef550383da199425d863f24661ae4a818b5587062d52a81c1ed0cca12ec31f92332296444ca08823911321adc35c860d0c164984a6f9503206e54140765037a06e42241788df71f4554163798bd917be14d420a8dccaa031ae45e746658d8e199433f81ed24661ae41c1863f16a9534e35c8b308ccb1994a804b5581e62d544ed86ef8012004c11580ac88031264356886f14224aec20084350ddd4a6e24d8e6a9943098c15b46ef8c52534c94d86ef2a111996363889903da19949a0950519420ca45f24ca18d6e1ae46518bd31942537c24c8c9aaa0b19f49a086b70d5a1f04112950506522f745ed80bb0936167473583fd1b9a2f62a82c6b70d722f3c6418c850936537a332c1ed246608dc36388990d721994a8383292a0a2f92a83c6b9191919960f69233046e1b1c44c86b90cca541ca82859d065208943e09113077a1adc31486ad17ba02ec24d8e6b252a0ff43ad875d17b21004a8486c529a718fca695509847a206440d8254a5ab4b5493f550791320ca40f6823724661ae45ed95058cfe0e0c31f89db81e202fc5aa466583da48cc1ba9113077a034435b86b90c52276c642849b2a0a0a143328c80aa0b1ae435b8c850936540e35c94df179d276e35c8c828f4f134c218857e8ccb08943e085ef11b6241419b884719064a543d3875b0eba03b44ed87410cca2062a80c8990d7253fe58a832916610d5e1ff871f06ad53ce281857e993b2ffc1948c9c9c1f2f641948c80913307b470794ff29e612ec9a0867f0c7e1adc305889918a553ce35b94f329be2ef2a7fce0f03da))))) (q (q (q (ReplayFast.packedGroup 6 0x27744ef8c85170a189c4978c831916126c8b6411d868a08dc1f292330d720e940d483bd06ea034435c81ed07aa0e541428337108e21446468397043a1f0c64889dd13be31f42d0922b028e49ac3fe86cf11b604741a09482874b08dc1f2923306ea31046468c91043a03540fd8c870f861ad40d481ed0f6e16845e789dd13be49ac1d2922b11b624145af8c890e362f1a1a2c6b9068a0dd41bd83e107ce08b410381ed18fa1edc6f5836f074b277c88483d4868b1ae41a283a5191a324455e87c30ba21adc3568b85223e31f438e8c8518fe0e749ae88d6874b0d1406a81ed0749273e2d091a51c890e9664694dd050a2af464887c30d6e087435685a118fa27744ef8c8524d648ac25180b511b6015c28f94c125fa39aa1a2c34501aa0e9411683e712f30e0ca6e43a581aa07b43db897b12f2273c915838307ce0f841038b4707a90d160d480d503da1edca6e838307ce0f846f5820707aa0dbc1d283451dd648ac894801f014a3fda4e7ca89065e2dba476d4dd01a907ee3e181fa8d2f1a5c96b41fb844a166c476811f244e2de417981c191b207ec8d181c0939b1efc4e6434b9c8e13541a549cd843a047c379840080a30894a7a88db120a1f0ca60930f00a237fa4ddc1472999264e11294f511b624143e189d52661191e11085ed11b6236442d91a306ba07ec32348ed96f207ec476492f8b6e304a476c11f246922d61bd89568a43224c61f40d581aa518c06a88ed0d7207b4290471f9c86274c29945218d021ad435b86b30d5a4d0499f8c172656086c4e687030a6e2554497871f117a264c4dd88b5029214824e6c38f07c24cfc1168207040a4cac60b93410a9627343db87010dba0f5429991e123e210624e6c955125e015c4c949bb917a127c4c9c9c31382189a476d4e1246607b406a825b0d721ad4476827d0eaa3fcc5de48ed870e035245bc7970e2922d64e789cd2455216614d8ff09003127c1ff85ef0ff74c0450843598176127c58c40d586b203542a186b901aa340c11983e7070a1ad413e86b703da096c1ac86ad0a721a0c3fd880110b23fcc5e58bbb178a50cc58d48599fe62f22400cff3177d1fee7f98bc08bd71e54355435986b21acc0f691c10bd64fcc8a545eb8d72035468194d88a031374375439d844e128c2f7435981da035411983e706b246fc72a911f18620f941de838506ea1adc35c86ad073a30ec2cc8500873b319c6228c791892175c38e87bf24350d6606a8c311a0608cc1f386b907ca1adc3568b7b070a0dd461b8c1b185e2ef461385d10f86489c11083db0176099438e88db11ae17ac42d883f11ce41841ac8319073a30a206acb2501da035435981ed0deb46fc35545018f7e306c6178c29184e0f6c2eb87610e3a23b43c240d593b203541ab835b8b761b1c9a443578d6607b435540d596f627648e08357080a27648c4835b070647041ab94d507921adc1de8c2f184e30a455585d7028e03521adc9d906ae1ae48e0840529b10d5e4ec823b0d6a1adc35991c10d7207b409e94d50e2239541ea8357072e034425d93151f7e0d6c1428339108e20cc8ef8fdb233203ca1add26104b630449de8fba86af27648e083d51caa1c44a6a813d23120dd435c81ed06ae0e0c1ad8a8717062df411186f486b7382470586b30f661edc10e8801116e2aec6128c6f188e02cc0a381710ff21fec42c87d3116a0d6c0c1818b06760eec63b86eb05b602042be84bf0b02140245bc21d0f7e100461348018d6a1acc4eb89bb0deb1efc200c1470e3a1ffa1abc9d923820f5472a871129aa0ef48c483750d721ecc3db83950dea10041ab821d0f7e169c9e88b5513260d1437584bf0a0222dc40688011a5d264e35a86b30d7207b4497899324552d561f683e92652273a48fc7b30f761edc915891f0492092c5aa5109868a48aa0aec36f06da057413f5089868a0ed48ed83b6a0d3068416d49d9964a27640764803a906200a81bc21301e127664ec8c3698233ecc1438fba96bf058426a837327fe4ca24ecc9d90d6e53ba4eccc2113b22d7a4ddc9bd137648aa5afd2330d6a1adc359837501a21ae40f68395050a0ce442387c7044a53d446b889311b624143e186ad183630446178c270a3e28449c0930e93b3276435b94e496ab40dc1b949d9984248cc62087c3044a0dd435c81ed0d5a53d446b88930d661adc35a8c2f177a306c6088b5f14222d5461949d793ae27643134b5587fa2d549944957844a53d49148956a0c30f2461d49578f86255a610cb2529e22aaa4d9c20507c9264e4c989b29013169c40444018802308281bc20d077540a608f87fe9cab52e461d4df7804e04e26f5c24704960db26c2c6971bed1ff610e926b11b623643fe91a31a5f526c0b84c7ba6ba1d841e08c73921e1e1262fd34d0431310e20c932898830e0c9194a158d7e28525a3c34506dd1e8e68185528f4317bc28f88da8a4302d41ff87a308ee148444987a1168d30fe97e8476983f1efc379873e9833004400f80ac982f08ec99f4c1389b2395228fc9050a3e1bb49924c11937226dc3134bef89b21baa4eacdeb261d274e12583ed0dd2189a1a5c34b0dd5271e1c192ed04de453a4abd4c125b64c3a4aac95512ae189a45ec9c71392189a38fc9d313aa189a28fc71f029e1ecc3db88bd10b6147a5e3c2a90e812d7e38d82250bde236c1548b5e96f3) (ReplayFast.packedGroup 6 0x174435b89f10f6e30fc46b831906ea513c1f08abd159a0ef41e280bb25ca2b1a18cc6b7157a2b3418c849b15950c6605d82250f8630fc46b8893107e16842e882e1050a1ab43db8b6f08ea0e7c201917d26620c6456291df07060f04972439f87fa1f0c11286ad0f6e53f440083e107ce255c56883c5040e0e7c5624c49807a09b2623c5110aa531162d39296987f1efc893435b86b6093a612c5b32541304e05a80b3194530463df892298070afc1b282b897df16a45794bc98952128c66c4bc79a1632f25dfcb8b29f62e325c3c22729e926865c2919518fd1e0e47d87828bd31eec4d092510505070611285e9038253a25c1c5b70aa52df69fb8df696f3045c2744b6f8f8239aa5a3c227168d2d7e113871d168f1f0c2558c9e964308142fb49cd958a2a2c56789cd15b1071e40581c69633003c00e80a695830f9c1038370957f00249d049098aee069a476c8ed121228dc2528a4495771ecc3db949e954710849f54a8988be11a47cc4a87861a4702506c5a125a928165cd8c8d1a1233b46598cc3043a0f6c0c487610e3a175ca054a01821a04ea4f8c01722260c344edc6c701e5276636f834e93af02fc02449d5a2ee09424d0c04314d525e60c58189198125b62cf9292926b195c20a4347840e4cf204dc24b0c4e0d1c04d492f840e40da48fc22128fd242624f849b146923b652a8a5f0932290a475c5a90b2a358244ccc91142233c2422c69508a9210621190ea8ffb01cc03882188ff3300c3fc8aa2802f1ae400b47fba37e02aa3fcc49b15411e86004800b019d005e00b87f911d91c7e552849f154517be020841882e305c419594e6802f005c0f686b322961aac3cd911280a3167c602401783da1fe435a86830d72014406a85ef2226327435a86b703da1ff400b84148bdf1e8435a86b924660e1413e9113077a07b412d86b30d6e08c406a87b329f2005c3fe88eb0d8e03c4079820f0e3e021437a83d510821e6c21c9199113215f48338bfa802f1ad435b823107d210640048013002e02fc9d785ee8f431adc35a84150d7248cc1c2827d22260ef41ba81ed04b61acc11880d50f661ff43fd884511d61b1c07880f3041e021437a884108721e8444cc6ab113246643cd83290afa2fea3d0d0670f4226844d1862691d72ff41948c9a8f431f0c11087a0908b2fac1948c9290832dcc1948b868ffb1b1c6e647fb97f20ca464c47f99a0601423b3c71b18f5099e24f8ac08397072c056405181aa014435c94ff04ce310435c823703da1ecc3dd87b722be1b1c3b389da8f3f0814969471f8d661ad435b87b30f6e083c10980bf0e3e0eea3b4c01b02751d9e8e980f28bdf1adc3dd87b72456057c7238c5e8a43143c2818e4886af0dec4e6405181da099c889805122961e6c1ab43a38b76452a133c26701aa0e8c1958a7e87471ae41338b3086b7446c93f426786b6099c076435b86b603b21cfd163124214ca1adc6b901aa01441ad839f0656321c64083ef19050e7e5658acf07de2b22133c05123120dd435c80d50d5a099c19589790d6e2b645668ac50f7e175c05d871d06962b3c4e68c1f1516240c88f935d158d0d2e56486b7159a1ab429a8acb16422b42133c6b903f72af402b8c8082e32afc1978bd080a30354356805107b60ca41ab877f237e1adc1cf923322260dd41de83c903f62e6c6768a0d17ca330c10e85d70176310416181891966051c89987d310d61fe41d181710f3e047c13341fb86ae0e7c88983c924660dd435b91bf01aa014419481ed0d5a08943e18767188207ec5c58b930a422e3a0fdc6ad0d6e1fec16187c3044a17443bf83db0f661edc0fd81890ed20d2c38e87630ffa28045018ceb245616d498285ee8ffb051c3e182250ba202ec8998845063208fc133434b8d6e1ecc35687b7194e32ac4f989f1100248ac657870506951da66568a050ed2339a3fdc7c3044a32f4652852119711d9e3e1822517ae2dc45ed808f0b3e4694945439f81aa01441958ad50d6e0d5c8df877f01aa014419586b90d5a174411287c3073e1d9c1e48a8b289e07ec3fd4767a37e03541958a8b07c20dd41cf87c3044a174435b877f01aa0cac35681fb0ece1fee49a8acd158e2b1416181890ed3051c133476787ca081435b86b307b61ecc1dc9205159a2b1416d8081230e02ec0a3857f023a2b4a1cfc6b7237e0354195832903da1ab43db876712f20f9c1f08207077a0dbc1b88acd15162b1c19d826301760b0c0c4831910820e7a3b3c6b30f660f241f09089070624b448f47638ba21da44b642678e3a0f6c05d9133108a24244758319261e1cfc3b1876704ce18ac8b245ef8e0a2fba290c71d093e327c2f784270ff5147e2ce858719bd0e9624d9294873b08b41ea43458d661aaa08ec58903162442028c6b9191a04748df86b9170a047435c834500a20dec63e40518d6e1ae408e8345073a03449198395050a321463e8c83093601444c9439d8d6a1adc35987c303da1ab44768285157a27744ef8c8518fa128c1ce8627016a530446d88d700ae147c29043458f86089406a834522260ef41e486b7190a31fc0c48c830936497a1a2c6b50d6e1acc3e181ed0f6e23b41c18e3f07ce0f8410383c906de274c55e8c8518fe128c05a83d70312310c0df8c88823b1ae464686b9068a04740f685531922089435a86b70d6608dc1f283bd0f66)) (q (ReplayFast.packedGroup 6 0x18dc36593490eaa3fa4a2b83229fd30ac49164ba9a3821e6c8df8fdf231247043cb8f6f25d643147e681b918fa11a45d44fdfa3820f447f780aa9f93190438a4fc7825e04dc91f431781760c5a7d8c7230e42189a7c9d2410e421c043ab4f8f84720f9a7bcc4b522b13d4622684949dd70f4c8894e6b8972030c962476d8eda1ef43b791929cab1adc25c80c32246500441844e189c215fa724c6f319ad391e20a89351c3b196c3de4b9da53e0c9c3618934832f04c4095923f0432065c5ce4c85990a13fc70e4e4582aa0602721c25522aa048271fc6dd09c5382685c84fb1f8927064e089c3004937fe30b85ee98fb31f486284ff1f9134be2c686f3244933fe20d8041106133c610f83c3011207ca675c69908a1339e33e86792341338e33d867f234102de05b8006998f18d427a80fd26f9330e1f38cc18412453265fcf6d05d641da65ecf6d08c242ca45dc583117527c60f089f0996f1dbca5f4cb386f6533a508c6b1142132c63948e468b731dbc2dc4caf8e6252ca26fc65f27fd056e0ad84de995b0f3498945e38bae178a655c65928d5329611c85f6994711a42328f78993b1a542284c9b8b56326646788769927117c7c94c8b8c6a4f9a644cf3f08b63cf2643cf3105da3fa2642d10d09ea3f9a4ddc63109fe492437f4477937611dc8604c7d89f613e47e64c7b818203a2637c65904f927367f989cc98bf11849834c13a1360a5c8234bc9885a426a5bcc4f907f520fe41f94bd085a2de25e3c42d084643b25dfc2f505d23d225c9c39923b12e36230901e970b4524a244b79a07e3ec48e5901496df3d141458f5096a73d1414b8f3095af0fc431a8ad6969318c481f49d5853627525a2c0fd09ea488a5a0c4f322d12cde151828b20b5281632c827e93e3009c2858a00939b27349378fea939b0a8c1459054937713fc86049a1801a50824bec6d10df9111644384448ebb10ac3ae4979a65215424abc42b085a42ea45cc92f0f3e03c45b285ee913310b499b48918aa615240ab853290df10b486a486ba2ee095242ec4ff22d1211e01b8035209520fe2118f3a902f1ba45bc480180ce0bac9ca475d8846429a214c75d0852107c855475da14e108485d46f1823e2d62200c37b08011a1e007801d015917b62798fde89bb18d498344d79eda1cec7b7447588ea153223bc4f31f8d11d655d85c488d7108c7c74403a46241a4902439f8aa6135c2a841c383861e1a1a5c46b1122236218cc4d90b9907ee2ce85ec837f1a5423e84508097340c02541958de61664938404b802e3aec025406d89ba153a025c04b0d4e005a025c06d0096065498f91c1077a005c1e28b31161a1adc1ed8b4901da1ab43df8b3d16762cd459b85d70b521c743b081890d0e4c0a036c06d032b06540df81c180ae2e3a0dfc9f1002e012c0ca80ed037e47041e2931f0d6e07ec1ed80b30382175c3df82230d5a0c640c48761231a015c653431980ae32e20e0c057199506fe02b8cd6832b27c435b804b263e03b48c48375159a2b1455e89cd01760d2a0c3c0d91ef106162198f9282030924122830e8097012c5a2804b0d6e04040c28ced093a33820c2c04b1736012c08086b7182634240768223002e1ab43db818506ea0dec1f083e719da323465983bd078a081c2eb83db030d061602581011a121adc60980ed0446005c67685d70f7e1ab43db8c8d07b606141c183e107ce0ef41e28207030f330c1b781890ec20cec49083a110d621bc101847702920ff49948cfa830b32341ed85d70f661ab46598147140a0f141f28205076e0cec8c394cf10ba21bc1018475031610c42bf8d008203012c4f88ad480971adc00b804b00da2d2408084a909462d4a080c6b7161a338c46d885b0b421f0411387b30d5a1edc59e8d0b016a39ac59b83fd078a0f841f28375070608141038b35076e0cec8c392f30a662d02036c9f114fd012e35b831901da07045e480170d6e012c11294f511ae224c3e185d10d5a2e145c983db016622e423b83fd02022e2c1bd806c82031ab43db838307c20f9c1e28207171a0dbc9ae89210e364ca45cb406d92fa0894a7a88db120a216c46b87c30ba22e2c5df871d028e5304a67930f072e239c39f87d30c961b4c080875f0eba1bc40368195102d012e11294f511ae224c43287c3002e1adc3d986ad0f6e012c1ba837b07c20f9c1e28205040e26841ed80b3178e22e423b843107fa06140c3836e830b342c652404b844a53d446b889310ca1f0c00b87b30d5a1edc1cf80b5117211dc21883fd009606141c183e107ce0f14102820713420dbc1ed81878676248478f93290afe32fc4bc81be830b1ab43e188b908621ecc6548d0b0866329465883c5034a0612025c22529ea236c482885b11ae1f0c2e883d90e3a051ca6094cf26ba1cfc3e9804b047e1b4c0808341030e4b0a1cfc8db10b61adc3d98d0b197a0f141f083e50706081465589bb076d070618c86b7073e07045cf439f8952128c6a741c181da0c6400b822529ea235c44987c30d6e1ab43db889919e232441fe80b507b607041ba837b07c20f9c65b83c5040e331c1b78189124206fc9948cfe83831ab43e186b719e222e421880b5044a53d446b85d10f663394045859f0866070468281670fa6060c959857f26be33fa18cc9f101da2b645458285002e0b8419c884d0fbe211c3e38833044a) (q (ReplayFast.packedGroup 6 0x17543ed8e370c6a10ac0498ee1006e10243e3887307ee119c232845b1bae3c6477a8e89004e078403b829b1005024e3ed8e370856024c800911a9ca7077c93c40938fb638dc0498e53008e0fa4123863508ce119422d8dd71e323bd401381e100ee4e8c93c80250ac60b84186830502163c447668e6917263a7a88dc5d70ba2439443b84aea22b08dc077510989664226451881ea0c3175c2e890608fb7422478e87db05523a22844d0891bae00ac18591ad050a1f6a844c4670056175c2e8842b0fb6036c14284af114e1fac12c82e105fe4ed473447db805610ac2eb85d120021f6c02f8001006a394c8448dd708ce12bc45388a10fd621d404a8edf05c23c7415791aca113400421587db00be00d472985d70ba2422425788a110ea3b7c78e82af24294226015846508b642223edc02b0bae17443ed88a3095e119c232845b1bae422678c8ef50616078493c500181c23a22049ce890c6a10ac145803501c24e0c04991af09da0b8417884651bae4a9478c4ff78dae0cfa68dc2ff262d2b7e31a941c900702b405382e101a245e2238c64b006a21cc238912b261503de07c80f701f6200a251c7af15be348c2518d1a9fe31c9c3de435d8e321edc1ae8263064d33be3508cee9fbf0204a234fc7897203048a68f5f808e446a5ccc67d0cf2189a426c6b70bee082424941ed83da448a41fd00105e20b8c7af4835801a505a198d11505050b4e11d85d906221ae48c491c126aa21341988ff10d9a12d4844883f050a340c1c1838f22f63f7c41a8ebb223e4a0c20c82b90be2098c1698447064a2e6485985351fee3f1c841c61f0c221aaa7fbd0b30a2e12fc667c0ed199e2ce25ccc89916da18cca5882e3131710b484148358d723fc436685f103e7470435c8ff10d9a12ec9608fdf231220fc681838f22f60a1425a88352112213419883bd062203b40f98b9907aa0c0c191911b13152e667fb82c925324a0c20c8b99221244368188aab011e2a2a818c08b011a2dea5ccd03117323fda884cfa9084e3e320f9cb3919ae33245648b8f04461efc2d4808b03e6248c668929919712dfe0468b7e9fbf1ae47f886cd096a20d48e083c907a2176411d91890f360b4c2238325041e32dc41f8d03071e45ec34f9069223646fc7ef8285211212ec42683310622262c6158cc91592332c5c78cd1011a164ca68498b9132262c5b6c42d16d9262e31994c3296120fe35c8ff10d9a12d48e091890476176441f83c907a21e6c3c8869f05a61ef4834865d06ce442241fc6b91fe21b3425a91892382422425d884d0662176488682c91d760c341818323064a032488d898b224e0e442a190b3228617c40be8899053620fa8a1cbdb15322fa45eb8b7101da022c899c5a9043e3042893c6b91fe21b3425d910fa21e449c8a1498ba56e262a88dc65f083144367f89189221a0e1488d86b90d9a12ec89991439672015456451338d721b3425d912780b6016453f511b8d721b3425d910f97b22c5402b8a98a21b1ae49419189238208ec2ec903f22120c8ca2690ff0c1e1ef43a683950a7a1cca884c2812762032410c83250752111a87fc3ab261141a635c914d20d20c8a876c6150c1a1a0a875d2b70699430614083670f7942ce66b903d199942ae319936ca11b286481e8a06a10b1b2c9a45067a286453281fc013018a0a048a6503d8de603b281cc08d151535066a083ff1b012e662d48591173140c66828ce50b262e7a7fbcb3b1992015c5654fad8dca1b843de4da18e521ef43728532974313e42799038909b176435c9037238246243a991d090930c349964835a89244fc0628324866b3e6c7d58da11f4d0cc635c8ff10d9a12d42ec823b231247042f882d3289220d41888849109a02141788331221e43fc9b3806908c60cd43f2809486630bc42ac829d06610b4e35c801300360314192914d227e01f4169821902ee0d940b185270a5a15e43de8791238a5132426c5d92312470441a8ff10d721b3425a84bb0be22124188823b109a004c00d80c51d1a0c948a68fab227e01f47cd821902ee0d940b185350a4e3e9c2bc8da0909b3eb4a248ba110993eb6170830d1f5a18bc7fb4ba1878e0f2494c92c11f5a3eac7cd842d08be349c69085951741213622390310c5e213484582e31fed40c684682e320cd2136317829d088e3fdc171908508be10b46454849a1121ae4188903f207a21347a38e8d289240c42168848a1131ae4304863f229a0c8c349944d07920bfc834c0c505b9213681f903d0552036419b884d10f611a476f50678c6a3fda830d0e520b721dc256484988be33223f2c8490fc940568fe86530bde011c8a64ff7853652c20a1c2b302853fce32a8280969b2d3456e805517e52ea63aa928490ef228c43b4835a382462435c83110bb23fc436684b509762ea41918325007e083c10980c528923fdc41a8797202a40dc3878c171fe60a0281bc6db0db21ef280ac23b0bb20e1c1b3870f0db60c7a7f9c6170e1e150438a4835a18e42d483c8ff305c20c344708f6f106a118443d8ede9fef18f43528ff697531ae47f886cd097612d48e08303227e2ea431e8ff7a18e42d47f9c42d1992117c23090c5265a3dba5d4c6b91fe21b3425a913f0d26470418184bb28ae51341e491bf1fbe2ea43cb82dd1ede14d485a90c50026105c231889923d53fc68e091890d72) (ReplayFast.packedGroup 6 0x21e43b6846707f51db631885cf0432226c295841f1b811b8634884250126158c2b4856b0c621b8445085350be616c429e85b30eda22c4786476d87d607dc2e788bd012618c41f581f70b9e1db42338a0111fa13fc1fc84a70d6e1ef4296889f16ca2512500c873115228047668dfc940321f44128873115213fc43b8dcb0d560b841858f131c551db61f581f70126173c3b684ff22c234745248873083e227c45488771daa121c3de476d8b9e37f42798a49113e1db247ec5cf08ce36948af8529113e3bcc58c48a18126228431888b18856226a450c6e10ad2158c348842503ee3c341f588a10ba214a444f8ed5083e2902370c09303ee1094348856907d6173c22a91990dc2007423388b11ba522f635b87bd113e003c010813a8ed3002c3b448b1913e457a450c5cf0ed9227e32887290c4d21c62e88ce08edb1adc3de46e18bae17446a585350b6214ec6a28d4f0de63532251caf909451aa629185030ac63b2c30e84e28cd3221c224465b91a216b2259c68f0d2215da256c6910c4d109621780930c56196c37084b3095a119c232876d10e2227c27f862b0dc212cc185807710e21a44170866927361aa48bb8e2b1cfa009c0f080a701a21092334ce810cd238ba44fc30b05c2227c9ce8e2e913f0c2c34882e127364e7471548718c56226a3b6c6e109661a443158dcf0eda226c6e5476d8ac63b2c005801b00f601fc2e785032292139427f85271b4a08640bd8a008dc318ac2eb85d120b51a2e8a1888707ed12ce315868b1b8a119c88484b28d2f13e48ad44b3896639ca345c2e10616388c3348e728cb7024c31581f70b9e125c256846708ca116c34b865b1dda1b8430e868f0d1a1a4c34588711d7a226c3b68ee909da13fc6fa87bd0a4a481a438c5d70ba2468c424468b8c56227c45087c710ea101c1fc84ff09e61a2a3b6c62b11363ba43b683f910e6140c3e384e7080e148c767476d877a396c747913d0732140c68a46e18c56173c355877f0f363af437086cf0eda3eb44588ee88edb1ae47818e7311fa396a370c5d70dc21ae435b86b51e0622f473982e51cb51b8633186cc8cb718ac2e783eb0d224e8c8cc86ab0d6e39ac0078029004e226c3b690610dc24e6c7d68e2f0c4e196c43846e18baa17447848dfd0b6216d427f8d888d2f173c6e28dcf0d221aac3bf879b0f1e36fc6db8b930dc21ef435c86971b6636c447ec2e501a91b8636786e11b9622c627988770dfa22c447e4db78b9e17542e886b50f7a196c3968db7092601ec22b8ecb0b6216d46e584f31b1136de2eb85d50ba211442d88d7697270fac90c86271b620074122824b1d9636a46db8dcb05d22e4a256c0930bae1744256862b2213228443a83f69cd749e403b91991cd602a2345c61d0d223ba47678f171be912ce2eb85d101be12ca224c5d70ba601bc3458448a1131adc24850618d561adc3b787bd0e52512a729c6d110ee22a447c916e9743148c76e48a78a463ba2334c5d70ba2038488484c2895f005409d413f821604fa212c5d70ba20a7417784b32112094a1f9c0271ca507de04984af084a10ac307860d0c52125c31f83f308ce119422d8e2f1dda373c8cc889b1e1221c478b8e0109fe19a40fb8e8090e33b6483884071e062214731882510e23a021f9c63f085618a41f988730f8e101c45343f3a1ca0fcc27c8e2e914f18fc21588a720c2387a453c629085618fc4539061174238ac43b927707e5229e29185d51a3d109625780930856183c3148425114e119c44d83f710e61f1c43f8407228618fc7158e1f1c46158c291850309c5229e049842b0c52226c049842b095e1094452860f0c1a18a431f8e2b2736388c22d8503114e387c8aac4070f8e21cc1fb48a78baa3c5c2918ddb09fe3542452c63f1b5110962578093085645ec21246a9861a3af49cd8ec2884b229c35482e120c2116c314889b0c1e18342eb85d107e24e7440d882309da13fc3e388a5080e45548bb81e10b9a17cc21291a381a212ca212c0270b9e029c9fb807100e6109409d48a7a0c2116c314889b0c1a229c8d180ab03c245dc27f83f910fa2094a1c51a38c52226c307860d1b96371476585630036140c27448a78c52226c30785d70ba20344259889f114e22843e3882510ea101c1fc84ff22aa18a444d860d04aa0a74739939b1cf945ee215846720c1450e2eb85d3228512be0498637095d45de6fa939b1bf945960f092e6a2ab372c6d28f171b81453e27f8128895f10ac314914f1e2a119427c84af01c23a128a7c6290856226c786860f229e3c4470284ff0a0645228a7c5d70ba2158c778905b88b6416a8a4c5d31a653c4628592109d9b13cc43b4e0b8a16506a44dc4f307f249dc43bc5d30baa1b4426444af8bae1744257887707e509a6134889a9403075c500409388563b340498e0b0ba61754233846508b6375c78c8ef50d224e6c78880fd09ea132c457887907f218d471bd38f1c6d449e03880771061101e2eb85d5080d416e82d83f69d9b024c705842b0bae174c2e891271e3213ec1fa887910ea234445085ad095e06a40dc81bb01a2375c9608ecca24f10ac2eb85d120b6449a8a1c0690885449e0498e0b0856449c78883f70c5a3c742e985cf0baa348468f85650a4a457a893c4f507ea446e93b8e9ea00306e42d64e9f8ba6175407e84ca8fb700dc20440938bae)))) (q (q (ReplayFast.packedGroup 6 0x173e2eb81f7046a174c21285d51aea14ec29a8093092e173a3b6c6530829173e953871083ef07dc24b9349084907de21282350bae17540fb853b085634aa0fbc4250b6216bc58141a3834607da269cd030d05109611a8424895b32642d6449190ce1e12245c63d0e19121e5278492846b024c57b848b129a280411a80930ba2125c24884ad0a1e29942438a151726112c313872d19da2bf2256c3ed07d60fa447e44918916280411a80930ba617442878d8a8917174c2e88a011a02253424b848b1162148c489448b929a2804248820f091633b43d885250af51246225894d1402024c2e8849715fa134c36d876f095a0924123861314a6124453b928713de1aac8fa898f0b5229ba256c4ad0125134e2e78093129a1db424b8afd140208d42e884ad09a629923b6c6dd0af608343b644d3929a173c24b84d30af6083445e8944929b2534500c09316ca143c58082350baa125c5008afb018608e40784a018baa08d45808d5101a22802580cb650126143c5b280930be614ec59183e4846b2c1424b8b0117421cd42768b210bee08d42a74b2196421e5404947ff823e2c1c3ff83bd06ea470a68ac1a50ef60eda622c39107bd2e86580894c960b2c044a68b0109da024c2e78497188a2e842a78b050d6e456481b86390b621c32622cb010ba617546c78ba1892e2e840494b019602311410484ed0126125c68a853b0bee16c43884d15988a1adc67685250d6e311467687250f62173c0499037041e13b49e5857a99db030c10985cf092e1ef467683e90822024c2e884910c7a1dca676c5330ade123266ac6dd095931165808b210ede173c24b86b7128b25142494b21892e024c5908ba18e9e4562590c6b709da024c2e7863d206e1c32583c5a725d23112581c71101252c062e9842b19a12bfe31c870c95fb1afc208849295ef173c35b90368edb22f481b44ad87d618f425644878c7a024a0fbc19f0049024e24b84870126175c2e985d103ee35f469f876d1062030c58384a71ac1123e246848f0f6e293e10985329493083c2bf4a418ede15fa3b6c6b70ed925362ea85d119f5244e246848f0f664b8a458c5770af21ecc977489b834a33523b6c093084b17442eb8cec83ef024c2eb85d119da125c0fb8487012610942e886b71062123406183e917261246520894d094e294a212c5d50ba2024c24b84870bae35dc69c84251062030c58084a71ab510962ea85d10bae1adc6bb4093890e175c2ea8425092215040498d6d12263542049c4910126151c21284870baa2bf466e4491884a121c04985d70baa1db444d85b10b5e22c42488d6d1227422450044918922024c37989128923175c2ea8d791a761adc25384911605244e04985d70baa34f46bd84a70d6e124452448b19aba357c3798d509137174c2ea8d371ab217542e985d71aea129c8448afe8edb10942e985d50eda34dc6ac84a722962bfa3b6c487092e244c44d8425916214f424381f7092e2bdc68a84250d8a1db42d88b21196d1db62eb85d30b9e29446a48a4f091a14a420891bc884b14f44588af71a2a109404985d30eda16c42798d211e1a107c5d04d15890e024c57ec46509e6119c22d84ff1dda37146fa89f11dd12bde458853b01262bdc57e903d1ad52e4e24688310a46104410787730afd2bf63798ce495ef2bdc1f788b095ef024c29d8a3b8a6a42ca4a2c5290f7923f655d848c916314d424381f70bae174c2e7849711fa34a46998a3914761adc2468529082222c247ec53519b614d4243950b03ee125c25386b70a6a174c2e7848d09220fa4294841115fa2514458c7bd0ee71dcc3bb862690e31adc4184487892e121c9a48487084a17444388f1508ca3382438c87108ca22c21f9c30d07e513c631984f10f0225f2458c487012618c42338dcf11624e8c24388fd0b9e3c24292856f22bd29be7318e4b06263a0247ecb930ba2175447e8d891ab60fbc69c48fd95ee174c2e885d5172636342258a6f1ab6121c1f5842503ee125c69c88fd094e2c0468a86270ca6119478a4d158f3e46425c9c48716cb125c9a44b05892e08d42fb4af7890e226e2eb85d51a8e34ac2ea85d10bae35dc253914b15ed1db627c8f148dc318c444d44878dc2175c2e985d5090e23f43b68d591aea34dc2538ef315fd23f62eb85d50ba2356c6bb8d39094e3bcc580476d8dc2175c2ea85af0eda23f46b68af987de34aa47ec6e1090e158c2d788fd012615a42d8876d0d6e173c2ea84970926030c3de8749140229242538d3d0de634ea524cb050de62c0a500cd31094e2bea47ec425012617547868edd09e6107c698476d8baa3372243c6e10ba617542e8876d1ab6121c6ac476d8dc21db424385d10baa10ac69c44878ad615a437085cf0be623f4244848714024fc410c4a018b9e387247ec5cf1c8d1db637085d30baa34dc2538aff0d2217542e985d71aea12242e88d8d2326230a370c6e10d2223f43b6807f08ad23f62e886e10be6174c68048bd8f6e121c299476d8eda149c34885cf043201ec765476d8dc21a4404985d30b9e1db4288919308a223f42798d5308ce34cc20f88bd1b8123f62e985cf1b9622f42338ed5083e348245ec52b091208623b6c0930dc21a443b648a18bae174c2e88d7d0a6a35ba3b6c5d30ba2464c22b807b0eda37f46e584ff08ce358429a8d528edb18c42798877115e) (q (ReplayFast.packedGroup 6 0x29843f4c7611d6507160c4808b043e0fac4b68a790b5207143b08f97100a10cc4328a730fd24bda4b6c08b043e25b286ed0dd138e476431180230c22007c30f86ab069e478416e906924aa08241f382b10f5a498a818c9ff1302283c50580ed206210e28efc20924a9437635390dd0606188c011861100220fb41698d0324aa04e4104933f0e1e145c84690c523be286286ed1c10046188c308801107d60fb41f283e1040a0824105838f25ee45043878517211a437419a90c5037a477c5cf51e1879226cc90251df9302168450750c59f56036486241c5811607128edc3c124fd476636183e907d6033424a51c3885a435a8d3c3e907d61adc24a51a58d6e12328d1c7b11121260e503916113060fbc4c2517b8e9e4e228bbc19b25ed458611783e4a2b7168c2c58a74a293033489b4cf5870e0f82639c3870e4e0dbc1039196987f1d7c67a87bf0de62314639485f844a30fc42f8cb2a27739341f2510984524c72384c7090649440e119838507cd42263de856f1fed41863c787bc86b70f041ad505b846e465a814c47b28913fde7d684e89e374fec1d691c69e173c2c36647a189061e82785c653246d3bfe27685529ddf0e549194edb8f224a0a05bc71d016d07de0c4859f077e023c0fb4ecd9fba13d48814ec989761b32077c0c3097203ba759c5a10442284a74cc5650ef935fe1438d7e9d1f15bc28b4e83875e0e9c1874e6b8d1a1a3c3de40bb81761ac494d4327864e0f926eac6351ba9399634686932521391e97a88451c8d393687f87bc9c8f44fc1914e318dba13a2227c0c7089d380e1e791f29bab4d641fc4dd1a5ea44fa6dcc0c500fe08623ccc7991f9136de23383f69b370f449224d8fa4921bf26c6c51526c535363498d4c9b030c0c98b4d7f85223d12193c209064d35f624e8c0e9af7030c05e84549adf1b4c1a04d5f8c5a192c9254d5d802e1b326a8c6b90095353e3db86cc9a9b111c16c8079064d113e22788309a8b18d49dd4d3d81820c9a69dc0c30d6e12e44184d378d260c14464406f8da601ba695d221025133b66768d2b152a016c53e4d2b80b2015c5894ced97822abc02a8b26993f1cc4a7145e5885a179476f4b938ef20eea263c0370f8e1f14263938096ff2dfc55745098a122e4a64cc6990ad2115a62fc47b1ebd316633e8fb0976b15a4675456b8ad6073c2e24bab8f8e50da5d0c46d286d2e4e36e856309d12d961c683de838b06241e081c496c71adc2098492969313e4a464b218ac63bda58dc5dd257d2c1630b860f0d052c0e1e883e4960313b409e8c7c95fb18fc15f4afb8da203f49c844db833e136c2bc4af7845607aa53bc3d9028e203a537c4bd0d99280619580b301c527be14982970e81263e1e883e092cf18b421693e092cb0a7c823494d8aca138a4a2c4771999244e941868291fb3dbc23390bc917b205c99448b192ce259401248a1820a3fda42ac46708c240aa2fdc69108ad157689d821888f3188430986aa867f1ec429942958c5a2d2212bc2572716024204ac0d9012909b600d800b027109a63a7928c83eb1ac458d40b78f8619ac1bc8265261e327c48181f5294501be3258355052a19cc477912b10a209b4001833e807b23f42ae82691c6217ec003862d07f211e4439887911ea00f472680b71e3622c48b78eb3055a27bc1348e3108c248546e8403d8f76085c2ed85df04c600f403284531dde11840378dd11b7239922aec2691c6217ec39b84ed131e13d442a8f1a807b09a471885fb0e6e228411f87c50aba00f476d42418482019c3e244798bf6001c31683f710ea1f2401788bd08f202da45ecf1b116221e447a82691c6217ec39b88a1000e18b42ec85dd2446366c37d45fb84d238c447e94711dde4e3c6e88461117a0fd443e87e112260b842fd48bda8e23bbc1348e31271e37440348461117a18c478d85d90bba13b43a78548922709a4718938f1ba21fac4898a00917b09a4718938f1ba223f41fb887d0fc217ec17088bc8bf709a4718863b04b64ad470185fb04d238c414282b300c205b475948bd9226253242ad47d1e151f9e2ee85df0ed909a642a82690c6a23f43f3894514de1b2c77f47e791fa18d41348007117a00bc3f34945928a4c1a537c5db0bbe116c8d38eee940302549da80691cca526477749efa8e23bba4c7c4ff09e62eac701494da5c20fda4a2c29b1d05244e06c8e8290ab3744741829b28e23bbc134863511fa317a2fdc5dd0bbe00d401b85fa84d32154134863d1d060bbc6ea8ec891fb17742ef842d0846001c3b68eda84d309a442ace6505c63a0a222c45b088a4392134c26918b23742134c07511fa0b8413494591d3109a64898f1b114222c417084ff0c66111c1cb834110aa214c428887b104223e41fc82550dfa1bec13482850efe1cd49419237000d244e47e82e11c063a0c1788912923718cc48d897c9227374403a802727c923f676482ef1d05228607e80fb114122f6003829d1d0522c636986d111433a64a488f0a90cf1f04a3347ff81fa13dc36884ce8f5b0b4c25e470989be03347af47038b42088493846c18166204a2e7c20707cd109638487030c4d08d636087bc840348ac36641f784424a3a049c4970baa1e9410081f903fe174c2eb87ab0f5a024c3768235084a07dc6ba88a10a7a14ec5b18d7f0b9e2ed4814837526921ffc8e187991b01) (ReplayFast.packedGroup 6 0x286c51b8a35120a224c1bd871d00aa5304a5d912d0e7e18ac413442987d203443538d5d08521d8e4b193ef11ae224c46d89050f86258c50d8a3706f61c74a6094bb13de264c9a18a108ebf0fa41f583ed0f621ecc48c45c1a7de2e1c495451b844a4d5a201c62d22ae192440a43e38aa20f7e0c281490c46184430f86190a8614d451e896b0746015c4a4418b8b820f340c5418587be150c50783e3030a100c25584a51281100e3e181850a364d1446e87ed0806089c4ff808d14023e2a28dc3e31271100e1f1851b080624c228dc14907be146c3cd92448a371f0c0c283e302920f7c2a18741003e004420189d1138a497c2c289c923b2469c4da80b1041e0f6c05483e907da4a744bb808b144a24447d2851b1f19100e3538148830b0f8c1ef8149080624fc5c388dd0fda089c3a08a3f0a86007c00883eb146a366c4e180a9011a28044f291d9097a061451b4403927e12a451a43e387c60f7c2a18a0e87c71f0c1ef82310e3605243a0814f14660f8c3af91bf141626044fb89df24e21d8a1f1c6230046187c1e4840307c60e141a743df87be25723afc3d707b6278a3a0c5b512d90f7ea2d814913fa015c1d189388317007c008877103321e7428986a703de2bdc0544149943203b40a48f8b13fa150c5078cc10f7e0f7c3af8981031627fc2528ab511b624143a0866b071a266a3afccc10f7e1684110926b11b624143a0866b1a06266a1efc539141217542a18a0f0ebe33043df916d07d60fb41ba818b13021684110926b11ae239c93889391a1627fc4fb808b11360f7c21c8a0a831714e450485d513fa1d7c8b683e907d608a40999259141627fc2528ab511ae224c473912d0d5a280c65a849482931d7c0768cc10f7e420c31186110e1e0fa41f6895d029e277c0a4890306f625e44f9414992ba45b4011801107da14d450485d502923aec09c89810a2e08743e985af1406282c0c59250920725740768903141d1d7e1f583ed0ec21d7a481c5d119821efc8b683eb07da27f402b8939120649c4473935d0ebf1d7c4fb889b141549c61f486b11de6280a481c8d712064fbc217874099830fa41f6871b0e3a3302937c37d01d9134e308861909a5497e1f483eb08da10cc1ff84bd21c149662db9176a4230fa41f692109adf1c746598d6f0e7d27861f483ed13c24ca44f552518d62502a924ca6d2652288a3c1c78311b148d60a78958a4531d941ea52218186125290dc7610ebe28b28edc3ff142145b61ed8f8b829e277a787c2110f7933064f99329141132b631a845f283e3c3a624c63504a92dbe393836c923713cc48d4b538baa174c26843df877a0f7a144c735051129c631a948e823b1f0408e49cf8f82273a520c32d029e2792517c64d1891289e2118f8a93630f641ed89e092e716143d34919949e1252463c3eb07da2902402c3e907d646923e9c3e907d61adc25a848c829f053c3e98805046e0f944638237003218644b9933f232e0a0448c92dc92e703b41de86230c221c3c008802312e604e446382c907da260450c89f712ba1d843df8189043a26c428b9185010a160449149b1843a28648468b07140d25ce46380190c32440c681828125ba2586889891986024612402c805029d231e60c9184900b444c1e4801f0c3e28cc402486d8b6225b23e9c7d3029d203e1a78cac8fa7231c00f861f0fa60f1c402c2dd250d1f4e11583e4829f053c8b68980863f0d9c14041c5845a4cfa0a7c1c512720c7c0a787d313e6271c02a899a8fa7053c84182c91272476450c89f7028e0f6410f858103120f0450185d7016a1f4c402930313fd053e49c91d9029e02d4501414fa10624e42c0814f12ba440c4f9414fa3b2203c164814f031227da407c5d10baa175c52f89690a7a29720a7c2c9029e2574a3189f714322464076824f8f7e476a0a7c3d906a60b2410f86230032184430f861907d20fb4436880f028a053c513828112e626c44b0896b049e14cc16087b7064526c600c83530c320a04a3186110022097c30c86830f2525ce3088619002226c44b9946304be1a0c4e64a279a062572512c3eb07da062c0c489d1113626fa4b8c3eb07da289c44d8a3e863f0714353831e8f2727344cd431f83520c7a312cb5305462dba18fc01f0c3e0c7c1f383e104120f2416e9254863f188c011801f0c3e0c7c4e3834f23c20b7492a879b258d0c7e00f861f07d60fb431283e507921e4c16e831f14924952312c6b90412082c660914d0f7a0d9c3124811843e297c517897114ce175c05a83d70312289440892c8944b0fa41f68147029228949948a70a4330f448e04a5988662962908c93b265225220e2c1c5127147d6a31892a838b45b40e251f19d761aaa8efc22d07a60f8a8b6cebb237e420a0e2c01f0022029c0e250dd93e6280c4ae80b514ed43064d992f69983007c30f87b30ee20b7419241c5a1ba27fc0e2896d0032186435390c1063e0f248f083e107ca50d4660431f8046006400f861f0c3241a416e81a705024954104821704260f9c1b3831ea1831a9c00f861f0ee21e4416e8a79a3be0f924b6c3eb07da514a0e2c6110c3e1aac16486b905a625b41de81c5130125b635c82c90c46006430f861907ca0f84102820904164bdc8a6877d2181071610f91d914f207145188a2f22da25b4516818325ed29e6254849d14bd07168ec81c514be))) (q (ReplayFast.packedGroup 6 0x29d43798c1f22160dd491980b683e702bc51680f70c46008c0f985c4816f03b44a580b713a202bc516819301ee188c308801f0022169c05386a709e61c3486245a784520f2c1f2458f94e610cc52f456181ee154a0f9c80f0b8505261f68148838f07cc2d181c71321146e8688f7a89a70fac1f690f708c23e92260d3290a9105068df8140893703dc31186110e2512462cb858b14e5123e389879c88eb07940ed83e483170f5c2e640af815e062c4c083d78c22187c8f8424f87d20fb499480f70a91071e2c0917722b506562eb9250831706a4311861101ee02bc38680ed004600441f681f30316172c1eb87610782071c5288a4b032a34bc61f813b0a7a29320e3c3d707821d8405781a901ee062c2e581f30c46184438680ed003e00440e38a63049e123c2488475014d12461f58f970fa62962247c08b2296251a127c3d7078203b43df80f714ce088450641c78f7e0fac1f686f321fa442c3c2846109ea071c48b418b83161d841eb41f383e616a42d28a6883e7295c2d38a4a8317062c1f583ed03e61ec42bf8577040a1604247824e83e7062c0f992f7049e160411c848f8c0e0f5c23ac0ed0f7e02bc07b8f8f211a0dd43c28915120a330439f43d7815e2862127c1a90c46184407b80af0e1a03b400f801107d20fac05383d70fa6093c4a3895112861bcc2f88f9108c2119c87a424f8fa617c404585810312188c30880f7015e1c3407685f30c0e4c0c405891708ea093c534447587d60fa41f6878914c212747c884f31f390f5e2c081890c46184407b80af0e1a03b40118019003e00441f483ed14ae292c4a087bf07821bcc3c2821f122a2c1c2488809120a22c408d853d08ee29342f880df0e36439c51a84210e7907ce0c580af07d20fb4102820d0a6611d42fb86110c3e1aac36584d3035207cc8608d0306120f5a23ac01f002206a424780a707d20fb410685330316176c311861101ee02bc38685810ada1ef435685f108ea457c8468e0d11fa354449f8a411345123e107818b015e184430f86ab150e230a23ac0af01da03dc52b8a4b149a1efc37985d50ecd0f5e91e8792831702bc07b83e907da062a0cac0ed01ee295452b8a4b04420652057c0af07da394421483d7015e4a0446343d7815e0fb4728898113fe0f5c07b83ed015e39440c9896d0b02231c107818310da0e5c07683e907d611d42a684952652123c2e887c30442489c47190dd1271123e4a7808b10210f5e057886d01da0f5c3e18a0e87af02bc4368a0f03ee366c4dc419381ee281a057c0af1416123c0c983d70976126c07b8a4b0b1e0fa41f68a350a3614f452684c107fe17c4874451b946a25040118019003e004402b88b08937064c24d80ae89a703dc2a7449b930a0f4c8b043d7832602bc3e98a448327007c1cb8023093606a40d38a0b0b26123c24b81930ba602bc2ec83d700321f4c25d82d30476033c5818219028a134c2b087a7119624cc4da880d077e4c0a269c94313d2272410f808b06561b0224dca0b01ee126c2c58a068937123c24b8a0b015e053c8df897b0f4e1f4c4c3448f815e4d24057879b238105260a48f9c8853007c00880ad1466029a057c0ed015e29cc21486a713a110a652887c303ee2634775894b016f127c0a789ec815f03b421487c30d4e02bc77589ff137207dc4c040af885203b407b87c3029e126c45d801f0d4e004405484d30a3602bc24780b68a3703dc311861107d20fb488e8d030b8a0f9438982070f3a0cfc2a644d3877a0f4c8188938816f008c00c801f002227144da893116aa265425489bd016e2702247d23d003e0e5c30f82df07d20fb424789e7149a2694161932909a62872247d23d003e0e5c30f82df0a36278449989970e3a123c4f2451b8586127c496921109a709948218bbf190d127e2548227170e023446e87ed1401126e3538a4b139607dc8df8988885303dc5338a5507c70fbc52143df893625ca0c7c3e907da1c6c38e92488317468c1f583ed0afe51042bb4185a26a50c20a4c4f31f4503de0768149220603da0a4c18507be283c07b8539147a05241f584ab093e252469d8a5c8293061407b8539144228f41ef8a0f07d2134c6e6814923b227ac05b8d03135505261ef84bd01ee14e40c28a5d02920f7c50787c304621d045368a4d0b0a179c46b8893118a44b42b089eb1456030435c92650316306407440f787be283c0c281490e820fa41f583ed07c64ca4214849712ba4fbc46b889301ee034469d87630b824fbc46d89050f8610b4a5d40f7892e4fbc46d890510b6238c11283e907da4ca43e185d10efe13b4335814706f6530428d823f006a12f465994bb06f60fa41f693290bba47648d386b70ebe26c405887bd0e3229dc39f80f70da618ac37e88f910a21f140c78d6e8cd7240c50d45c19446287c50e912d029e2782247c66b06f22d1a214c14907d20f8c1f583ed091e4ca41ef8a0f0f8606143a088ed0852198c2e080d10ec620549f788db120a52ec5118a1f143a10cc488c42321c120563e180230032007c008896f12d222c42c285e711ae224c48c45c18f86008c00c801f0022170446d88d7120a224c40a891112de25a44588919a25a48d2488d4bb1207015c49d481592c652ec50d442987be0fa41f183eb07da123c0a488ed2652283c3e181850e8210a42e08dcd11b6235c4b1893f147e) (q (ReplayFast.packedGroup 6 0x4448e415f8022057a012c0110049189e00886268c47188c1718f5a8c473ff41738f3e8c3f1b4c85546138f661b3221bc6130c361a0a110c221086d186611089ce8c2313bc656460788c21a2a238c29308e110d626a84348bd31b944a645e381962d8a2e7c63116910a5631a829489c312d4426419f833e138205bc075016d113e35d844e8b83024c6fc45bf812639e22d3c0931e0116960498efc8b1f024c748458b81263aaa2b0c0931cbd157e0498e2689a7024c6e444c781263b92260c0931df1126e0498f048923024c769448f80220c441f1923e87b30f648c644378f82283221ac617188510ce2ea925288530f648d843c3853e2cda1dfc6590bd10b160c58feb05264012117cf5305d23cd200ec01d237e08bc4db824b0492007491883bf0d0e0b12052c0931d8100768898a17223a02944bf89b707860072080c38f07c1029675d8100803b0b8400e800f223a029416243bf936e27d41df897e881b091412389cc87db08241f343eba1220e6483a43e9848e092449243e38492091c49289dc858b091412482c5067a0f5e79c82e71ff10cf617182f11ead0b161228249200d08be122824922262c64187418d996621a478f416f93660eca0b4c22f0b7a07a205ac6d3084619343188035047e0d54517882f105a20a444187df10f6214c472855f278e017c1fb82c5067a1abc21a849d016a05bc0b4818d0bc50f36291929e879718c48ea40c381864e4a1c8c7450f790d663639036862f03f452d83f8856f1d54366426584ca119422d90b084cb42b422f90b8829f00443ba87791731040658c8100809f15fc2bc876f0b99007e31883f880330e448ef4011809e007c1c7814f003e013c34080110032186414182bc84c30e3c34082b683e71ac41ac404f83e6013a07bc3912465013e130923304c2006400886190502007c1f487530eaa0f2c4d18963143648e402789e504ca03dc82f82a9209503de91c89e507d23bcc51b8a350022286c1328929079a004450d8265003e1cd41f6863101ee41ac3688b4081ef099407b801f0e6a192433682a911de0c5c3e38843273210321e6c01f0e6a0fac1f6906320da41bc21a84370c9218b433688ef098e20621e5c01f0eaa0064008861905020fa42158ef3247236f41e589a7133a265c4d281f5135614dc1f789a88797016c4ac826512bd004600f8387002109861e5895304c2258a1e5c3cb127e01544d143cb80b6015c496426180b224aa05bc30121fd008e211842d219d004600f8727002202dc011868104c1008e1f083c5004502de00f814f247a173c05b42618eae098415f424f8d96226207bc01f01ee0dd491991f5003e518c1e5824f01ee01644a943cb803e0f2c12783e90d0222621e5c0f706ea007c31186110c3e18640a7923328c60f844958959065a0cac4a989550d020f1415e8023222d093e07b896303e7518c00f41c78d021d5a07bc0f706ea48ca0c9c08905863d4a0c5c28b12c9008e00f862300460d4463940f79272015c4fe40b78e4e0dc2057c7c124d5007e4ff80af07d60fb405b8497100a007c2aa889b145212644b8401f803e03dc0c980b70c46184438681c703160f5c2e5418b88b6093a00fc0b7092e201400f88ec8293119c0f9401f803e02dc0c980f70c460fac1f6814908ce062c7ca93cb03e713cc7cd418b8852007a0a4c45b016d007e0a480b7092e007c00883eb08ce062c953914b014e063e22d8f96831702dc24b880511d905260c985810b2e162c1f1896d14e502de0c980f702920f2c0a480b7032603dc3118611031e1c340c5824e831f1a9c0c980b70c22188c07b8713049e063c1f781f2831f0b841f583ed079a43e427f8fd9031e3e543cd90af05e643621e6c2e107d613cc27a8fdb031e3e6c3cd90b505e6436a127c3eb07da43dc27990fc83e7008c00c801f002227020c7c1e11831052605b819301ee188c30883e3031e1c4c0a4418f87d60fb40c785f109e643da0c7c3eb07da13cc877414987d643d42f890fc816f064c057818f016e0f8c3e9819301da03dc3118611049e1c341e686f30292184400f861f00221aac18681f32296458405341f387da172c2f881e11d9905260f985f108c205221e6ca7508662982127c0af016e1f4c1e6819301ee188c12785bf0852124435393cb0866263424789d0885316fc21444918fa616fc4c3819301ee188c35393cb1392123e04785f102910f3651684331451093e8a583e30326007c00883cd014e134c2478797049d123e3b8849b0f390f361e6916087c7064c05780f70b02162c2d281c7130625b451683cd131902de0c980f7016e0f2e2c0849112da071a05bc193015e02dc0c7c555031d02de0c980af016e063e1f78970816f064c1f185d3016e469c10780b107d23bcc8ec8193015e03b407b86230c22007c30f801107da1f0c2f388d711ba1fb40c7870d0b8622442a487190f624ca44d89083091e021405383cb1462486c49e82df13c61bcc473822701c60c5484543cb8c46008c1e590ca891f134c127c4f303e711847d5418fa34e083c1f491d901ee188c011801f0c3e0fb40c787710d4e0b6c1dd84c1069d063e1f48ef323b202bc076893d13c6127c35389be816f163c5018561015e03dc3118611086628b412781f3016e1dc41e4848e816f03b40c787c30bce236c482819301ee188c30883ed0e1a) (ReplayFast.packedGroup 6 0xbc46f38019007a140c2ed85df28de39d473f806925bd017600c803d119637cc27f84f51dc61a2476b4053847a006401e85d90bba10b421185490aa2001c276850f0a0605943f388831dae37cc07e88f7198e0494a1580530fe6021c3e64039805e00e42168423000e1f9c6e14039805e1cdc01c8da71bb2351414d8db4809b1cd43aa88c48073006401e85d90bba05f4288854a805f013439b80eb01a6001c017803900ba38a421682a328723514958882309da1cd43ef9173241d01760758737009a034c003805d0816222c6ce8583803200f42ec85db0c5a10b42c184ed0a1e140c8f48e391c5a21f443c828d01fa1fdc47a86fd0f52049a2c1c019007a17642ee85db0a9a170c39a87530efe26ec71c440b8032227401e405d800e00e439b80eb0bb2177c0b2817d1116085c151943910461f7c02e80d10979085e00c803d0c5a10b45a28e2d0d12524471c88b71c2d034e06986cb1c51034e3aa814b0fce006401e85d90bba034c21185830a9237cc0b285031dae39c414d8cc681a718d43aa814b042e034c06886671bf6102c0b28055241e11162768d44829700640a5803c8817006401e8b451df61a24a488f07116e3a4a10bc7550fce17642ee8003006e160c2c3854902ca37cc276922281a71b2c31a886b053639ea026ccf901d60134712842b0c6a085c0698006842f013467c80eb1c4a006401e842b092e085c10587e71da200dc0788e75109203844ea82ef1d7d013624b87bb0d9a03ac3f788e301c21f9c73880eb0e6e1fbc47180e11c2a10ac22d90e510fa20941f882e10fee21cc3e38c8b009a015431a8019007a11bc20585ff088a001403291651bce049432284ff0fd9238e22d87e70bbe238c9d58e2091c710ac22d8c8b05361f9c471846f1ce1238e2ef8aea8fdf125c3f748dd903a1f249f548db803200f4716843d1bb9235e62d86350515232e6a2829b1ce11cde10582151196046c0c08019007a17642ee854b0a1e1cda465c0eb1c36006401e85d90bba37b428888cb0a910a2e1458d989197006401e8ded087a3abc39a88c50e9e1f9c75c8ea50da2231e2118b40918b001c01782a3085a4ac245bc631243d1cde75c8019007a17642ee87b90a0614442a88eaf1bda1cd43ab86d10fce21742118ea4885318c491140eb81d62d821c9c20b042a06042ec85dd116e152a075c42901d617642ee854b072648ba075c429050a0acc39b82ad01d62314003862d005e13b414848c5800e18b4017842d0c8a3a2c27f945f003d191600c803d0d12143c3a98e7f241e03f427a93dc8853371ca424291852219120c8c1910851230e9f68a2e9177006401e8b67111522de00c850f007922c601a828b00c119162168644913f143c2e148978012225a449c1e300d5220e2118ee290db002413f48698e9e4c42429d49d08b11fb6745829b19151ed61af83948e47049c8e483f48b0f05f42c1c5d90bba1d542a8428d8da21b4c71694911c2d084631683fa83d7312431a8cfd07f506ce36786d10da6483474a41338b32160c63b40e391ba1fb40714019851a176467087230266006414685db03d606cc42982110b0e349c02b8af52682016c436421183d6176c1468019036604cc4298d2100ae2bc402d9341180d07ae00c85810f6a082c10883d30f3a07ac2898b6a8267524c00cc5db051a04cc3918869003217642ee8549026704cc39148539ac635aa099c5810416084409981eb07a6214a436cc0b0b0e301a434c8690b32160c6b248699aae161c6a941b383662d622c4c5891762161c5d645898b1216846b24853851a17642ed88158a3e3392391c28d0bb2176c921428d8e461eec366845f0bbe176c14684511cea1c8c003802f0bb218b425e80d1085a0aa433888f30fbe017c01cc035006e00e2391c45f0bbe176c146845108ca1b2c7734621902a3422146c45f0d220a342328ee6851b1a4430a861d0c421ab422f828d1da21c8c2ee85db0bbe16742c28d411b21213600493f88e471b2c30a86210c3a1ab400385d90bb6108469f85911a851c8639187210e35210e2b48e8e905f1a94100867b0e3516c62d88ca48ddf4984377827e86030c040ec9146900b18ec4024185a7020aac0c2482d82da2bea414c0fd09ea133240cc63509e6363a28fc51f19c21644680481591d62e6a21bc01d079e26da071c22701c509861228247126e27ec21b826100b2266221bc8151a06266421b840c902b27ec49b805712b5204631e88b6901f18e438a4045808a390234ec59519e10b6e040869d05b52036065802490174c8407441af80ea06ba402c2b323651d4631c850d0dba1d4438942a18c660a848b7936904a51f4e00181248f270a7c9d48c48839703f4267407380e6072a3c4c7b70ead19de34d86268ceb19dc2fc86748caf195c70e401180224be23c2c01118b1109600884248ee700443b947798022227a0d1c0110345080600882008ecf004467147638022339a3afc0111f251d060088fb0832f00440cb473f8022323a39ec01117311c6e0088cee868700441a1409b8022026a360c0111429148600885208c9f004432742cb80220b2a35ec01126990b3600882cc825b004409646b180221af2357c01122fd1ab600892408d170044915466d802247ba04ec011013919ae00891bc83e300440f84659802246820acc01102b1054600881508c9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4532177c05d0d7224b434982f105de007417089370c6e1954313840b087a3e247c186ab0efe0a6c48d493785de0bc47c3829d00ba1ae44968693003a24dc3bf926311ee3e2449d82730d5a10f448d8f8292771a8c02e86b905e20bbc00e893b084e3dfc49ed29f0cbe2d7458d86ac92770bbc178801d00ba24b434984970d460a7413186b917e60b4c1f0911d248a2ff45b98b170b3e3e142ef874106ce2ffca638bea9273042c46b48f78d460d643c588f6926f0bbc1788f870c5e0a74496869305c210b4355860f0c7a3e24a1c8d45103a13fc27987c91e4e3e0c9f58f171efd24c63a0814a925b29e402e48ed86c6235a02ec3e5040a23b400e82e10c6e1b1402e869305b2082c3138651047a1aaa02ed113223a017417080ab07ad23b688988ec9253182c30b820088df407c237901c923b14ac20b49198c5a492a1ebc3d705ca0bcc79948ed923224a402e83e105c22474496849712620b941798f33262e1a4c154801300360b6447689369263017448e91c107c23ce415480d9126e2b941c7838316ca0ae45738adb1502098ca63492d9252017448e83e105c20aa44988936925301744948f0312560b942168ffe925710b4812492980ba10b448ed02505e63d12476c383057224a449543b7806a192c154862d12390176889805c867b1b2c079405d80ba0b8448a91c105e20bbc170833d05b64c5c1db80791e9e0a1c36586c511da3e0441884ab126d23b636293170d26353403e88ec80bb444c48c911305de0bc449682e1067a4c5c005869305b201f403c801b1f0e0a741f0842d223a1b1c1058937071e0e0c494805d261a235c7938f891ee222dc3ea811f1a8924de54f832b17a124ce14182b8925b444c48c82f105de0f84170833d1f0e4c5c14e8079125a24c61c78d5c925b3e0488a80e1085e2a7a494c38f0706005c494492ba5060a0a494c8d723c124764138671065647fa48cc2e1122b4474055490586be4e92481c6c511d90ede32a801d262e1a4c31b801300fa0b6431390df0eea0eda47ec1b3050523de0d9862691db007433d86370416189a475c10b0049239e3c8828a91cb402c7b482f5214115de3b9857691c7069c02644cf8c66095222cc6050d0a133c2aa8458821f043c02648dba01241cc1758f648c474abc042862320160bac83a48d7842e0d3a465c5750d3211622b9c5731e1d231e3b9857c918b1dbc0d348bba9ba536244ec14f00a51c7e7078c2a833b067401244ab8e3e12842558c0e9117117c23284f921e9220e45c875c90d708c4060804c8eef112c3bb8a490929206631a83fa8087010c01f804c81af18ac27f80d68ffb045c374942c8fdf10b41518d448fdb1b4441447e7806e0aac21393b68fab13fc8c091c9003d1c26655870909bd1f4628a91108bdb17b427784f91fc117b62f68fe48f7708dc8899233018248e43dd804d27621f36305861503661ef63c886aa8f774a1c88987b9875201f4223470386ce0d942ee807d00991b6e393945c8db31d841e0870283cf08b40cc83c703cd19de6398393042e19da022c70d0db21b6c3648052800f001c0224657800e195a1acc00706b10e4600383908f53001c8754737800e4d2a37bc0071b711a260038e6a8cd7001c8444667800e3fda322c0072211177e00390608bbb001c72645db800e44ea2aec0070ab91766003914482ff001c0bf4235800e08d22c4c0071b41161e0038b68832f001c0cb4583800e419a222c0070ff910f60038fac8817001c81b4331800e0cc21c9c0071fe10e060038dae851b001c71a428b800e3b1211ec00722e108660039442842f001c95b4215800e4c72088c0070221082e00392b88367001c905409d800e02720c0c007236d052e003866a81d7001c8a940d3800e457a043c007231d0176003914080a7001c3de404d800e086201ec0071f5a4c9a01ccbf517e62f445fe8bf107be2fea017c007008a106200ccbb90b11001e003802f06ea006401e82150bb2177410587b9053e00e4026805309da144428181810aa21cd43ab87e7110618cc02e936a80a7013401c802f000e0a7c1ba85d90bba1ee42a4854b0e6a1d5c0b287e7110618cc12a882111ea218c1c0835300a5017636884231dad014e0038633005e0dd49098019007a17642ed85c30b8a1dfc09586f70d9e0d3c0d9404d80a600e40178007053e312441187df009a2dac0b293c711ad01360178007053e35142ed85d9003200f402985c30efe177402684ff285e312441187df0c6a006401e828b278e1f5421e8e111be5014e0178007053e1112026c6d1103100e601c811b003200f445d803b8f2a1d3c8e64039805e0dd41c9400781d600bc01d803902da1cd410b80070fce1d3c7108e390846014a01cc03b0e6a03ac6ee88db0072001c3f3874f1c4238e414688c6807703ac00c803d0bb21ee401d80070fce01346ee843d0a222242026c02f06ea1f4201dc0eb005e00e46ee816d042d00e60758663023600ec2058daa805f00bc07580391b561cdc02687350eaa1d4c003803b1c7210b4029c28d10b9013691780eb00721cdc02680070fce3884211814b1bba006401e85d90bba143c2818e391c5a18c45a18b44809b052c6ee821702ca160a01cc02f0e6e006401e804d0072052c029805d000e0a8c6a284ed28d90176026814b047a1f9c02e8037245e13b49998ad710e6) (ReplayFast.packedGroup 6 0x3b6c20c49a5934a03cc25d928105c2017406289db1396091431f9129001600346c092332682340c1c188d713a21e44029894d0d5a1cb42a849d187aa4a0c4e7c9850775272e4d2928105c2017406282b9046e4cec19889c9a5061e444d449a585c24c84062805d271e0ae415f89bd0f22269447e49bd85724a0c99d82828f8732444de876118fd07de3e181f685af0b5c16c800b0c1a44a24e2c2bd036627024e1c38f1235270615f82bd0c7e4f5a4cac3e7040e26540298369077526fe003841a937b32346418b31187232424ddc00927b6010a4dcc04304f507a611581e8936f031415c93a5136b2db4178846a93671e449d389a8934b017417089a4936303145b682e31e06262a4d5c36906c60af24d2c791134926a60d98330934f1e6c4c449a586ce0e2c00b8052930f08244c3499381ce039402649878cca185419840c5818a201c35c928713250b9e4c582e708d525264c382f11292109c4c843e38d720c441f1869f0d461e444d1c72f00a526563d883a706dd24ae1918325007e265a41cc03f050111ae216846a8eb7001c20b46478b9a1724281889a875720e402940c5925601741708693018a1e441e484470026265217cc9a11bed0316170805d0f7224ac94186b90d9a1eec06283d505f20eac881823307024bd43d640c58d721ee411683c707ce111c6a693b101890be6170892b0d721b343dd84970d261aac31f82d300ba0b041ea83ab00a61c6417c832f0eb60e4c56c832f05c202ac02e83bd15962b5453f8a8b158a16743e0808f06ee35fc323475b92561d6c41cc7310aa11d6e1ca8b1c85f30b8435c892b0d9a1eec24b82d300ba0ef417c873517d22a6458a8be516e22f6c9e0859d1d66023c48f88670eb6047c02b916885f30b8435c892b0d9a1eec24b82d300ba0ef45f48a99162a2f945b880ed17b64fbca6d808f11b240f441c82f900ae3512062c0c50099267635c831107c61d04029499586220f8c35c86a3132a41a24cdcd451e7d265e0d98280932b014c0d9872f0501264e1698a6e92870f542e4877b2566250a4c8cf3b05ce3fea495c6b912561b341699287100e12f22f6c4fb0bd926362f684ff24492626104820f292d261ea5782e3281225224c2c68f13071dd4313497b96361cb431349738b422e4234ec7bf0d3924ae02e82e112e618fc4bd83c9125644a24c0d43b0a2e14942a8497b8c7e51324b9c2e100ba1ae43dc82b906360afc1ee804d0d9a09cc4b983c723ee34dc8c2897b0f5925ce17086b900ba1ee415c831b057e0f74026838f05a6340c4b9894700a525fe35c831107c61a8c498497ba7e244da1abca81151a2b9c5708adb06ae2ba24bbc54f0bea14b402649738f220eac1ea4971887a145a0c2c73b030914063b9850092df00a495e496d8a0a040a4b5c4f509fe3e9a4b4c43d0223044490149659e5e13cc79643a58ec208941d249638cae10624afc42d08463f4a397c72f0e56189a4aec773034615f24adc69900a525661cf811892ab1d1c02949538f2213324a8cd4d0645253e3498626929b2c6c2a8494b8036058a4a4cfff05ce3d122aec04d0a9e15740b181110a2d251e29685509287014c1dd82170e6524ae00584468f970c943dc817e8ceb1e4402944cd8e9a014a237c63f1cca1aaa172c63f0d55017602e82e505c2249a172c05d05ca0acc1f042e58cea0174170863f2252002c68d894305ca24ac21683b7099a0bce15683e085cb19d402e82e10c7e44a40058d1b28ea250c17282f31eba3c8c21687cb055a11bc0b68b65167119d61f0805d05c218fc894800d055a1ae4492914d0d26353410786ab0cea08f24a1d38f00b921ae0a8886a928314a4399493f8a46105249dc42b20f924ae7c382e720fd1dae355876b0c4d246e3a0875691e7023c0468a8c914705d40bd804c909f10b47be406f8e7618ac03745df8d12177c35547cb85ca0bcc7a483b71eb919d647692048b8b03647c0455780fe5122266d04305ce3d3a18fc65d063d11be23782e505e63d52258c21706d21a24313446f9ee60b9c83d43d78b9217343b994f2866f013c2e2431d809a0564198405d80ba0b84889891485df1ec43ab40d78a46107202ed11300ba1b2c177833705e63cfc070842b1591017619b82f305de3d1421682ef066e0bcc7a2805d076e3cc202ec2ef066e0bcc7a2862d003a01741eb846f05521a4c170831d126e3d1c2588f3b01ae4faa258d39f253e3d7c79e8519096a0f347a086d109e647a4439887d10ea22a43f087c91052133426486751e42000c2ab873500c23d0c0b28c4681af23cc06b887b087a47a42798f4081af23bc47987c710f64e048f480d70a3213b42798f21240e3d02237d26300b90cde19b891b00b90cde19b846f0d960bbc215902088df0bbc495833688bb196458d4337866e1b2c17783d70d260cdc31b801d0caa189c02e82e108ba3d7c94f92f10ef21dd4069445d85de408402e907105de407401b8f3901b20f5c3498637003a1954313805d063a085c21e9013204644fc1218105203e11bc034845d0962228c3e5433785de0f5c02e8f3901b240941548311066e4084427901d273e2e3456e484f8c5a00dc02f91af0fae2e343e38ba1227d0cde31680d9055236dc43e884f066d17ae31e85ea926f18f447b86aa85df444c170891505dd24b6114913085df0174177891ba58e)) (q (ReplayFast.packedGroup 6 0x5c601c86c50c6e0a3402e82e102e23a3430186f513660c0411a823322060f9c3e580c91fe625441e392c0846b1b2c89c9015136621249a482350d8a18dc13082e3135e495449283e7041e084c06488c71fe60c7c1f1898301a61a24133877c846b194432a823485c71a4c05b8627163625c42a64235933e08d2133c9710b1215320b8c2e10072017414689b505f218dc37a86cb10924d24781826102e2099c329839c84cf00e436286cb051a0b8c24684ab065e0ca41338ac2873b1b1431b92370eaa1d241f3814b113a0e724dacd03266a26ce365884926921a0468185530cf61b1431b826112e2189c34491d1130126c63b98b1a933f02dc492430186020f9c8cb899f13763fca4d7c22d25811bd634886f52581269614694dc8bbb01f49bc40118bba002c009801b1fe6004216ec2dd20d2195481f4677a38e4c8c29943018412098433e86790d7249548a68677060200247f9499f830202dc19149958a721ccc4b8c40b12e126262978052873f0f541cf89810e2926160be82b48e9701f416e415182a2264a1a4c62706921af21dbc70f00b90c6618c85c8851b48cc170803900ba18dc362828d0e960edc0c04983930a1c541b183ba851b00e4146805d12eb0b8438748e7933e26bc4d6822112e91c3e31b90ed0d06239c35542f98c7646a2146c70f051a0e34919428d80ba0a340ef82e105f10a36146870f867a00e2146cd0305190e7e31c840b0e1d0a361709341002e00e402e867b0cfe260c8df809903ca074404f914b0d9611e4355892f0c3a0a341cf4983807219fc1709341002e48cc1588d3d070601744c484bb22961e7c781879b1305262602e82e12682005c4c483d513231e5c3cd87910655262601c92330cfe0b849a08017056234f41c1805d07921b2c781879f1307268434388d713a1252e03b8494905718ec95a42e3a70a0b8c4154073804e01ca4a0c16d198d1f0e31d91dc873f154c01286ad073e073428b471580a6021c4c144e1930a034c3bc873105060b54943441f930a2c6a1dbc6890f790bc6178841f0c4502f698b87b9017a01321a2c34500a50d5e3bd9404866b1a243be42f193220b8c1788f588657260402942e78c7a0d6438a41cd88164c32062c013129500e60e680c5007253720e6c03904c2031402e82e1039a1e5c3c886a30d3e270c00b80530e5e271402e83dd007209840e6869f0d461e4417087971386005c02983c9018a0b648df80ab066a44a4004834505ce2b241958c80868b195c20d87290d590cd601c8261039a1a7c351805d0f220b843cb89c3002e014c39791bf07921e6c68180c505724e940d989090d5a13844a641cd818a017417083450d8e0cd41c782e100ba03141a286c7066a07341ac930c866b4a0c4c441cd85c20d14363805d018a0f741c1894900a64a0c01c8357039a5134355861d0d221ccc4a087c3096a309429a8995271e51dc89482ad05ce003485984e926a60edc19a832b011a32524cac0c500ba0ae44d481d1136e42cc41f47c380ba0f1c1c183dd05c20d1436384972506340c01c80c5077a12f424a820f06620ae49c782e70f860cac564494185c24a0c1a286c700ba03141ee83831292014c0e686ab0c3a25020e6c05d06ae0f1c17083450d8e03141ee83831292014c9418d030c1a183c31f82d90e660ae44d481d1039a074c4db883f147626021abc2e100ba2654a268345134a340c1c186c7018a0f744a480530d561a44941861d06ae1cca4d5c009134f44a415c4357896a0b8402e83d5007202ac06285350a5214949a982e7113642cc1ab833506562e224d2c2e125060d14363805d018a0f741c1894900a62654355861d0e66340c01c84bd0d561a44294943b0a4a12543bb80cb0b9226f495a8516932b0b8402e803901560d1436380c507ba0e0c4a4805325061834307863f0e660ae44db89bd274a26a4009803f27f61ee422b883f092a42cc29a84bc92131a7c35180530e5e06cc4d486ad050610f40098015289224224c4c2bf07ce0af44e0863f040a08b4a26899507a90ede01c8acf190a0edc7db4949a5061a3c355863f05720cc41d693fb238924a68b1929e83d310f49014039807208ac06180c500ba0ef4170892901e60d1c94089db243a12ec14680bd1b02272c0f4863f134e2624173825b22521aac2ef800d0d1e1c7c1dd8d0319ae0e966698cb91992332c1d28b388e3f26ac46b41e985c2017401c822b018624a49408347051a272c062921d017a36040f489490e3d07a6062805d007224a49408347051a03cc25d822b01860b8415c82bf1ebe07a44e4828283d30e2c1c483670aa251442a985330a0e07a2494c0390456030c062805d077a0b8404c938f013e07440f2914b125226940728993078e46fc9418479063a00bc0a889cd13622c5c5fa8bfd17e630041d28bf0934b00e417091bf068924a602e803903a2027c062938f013208ac17082b9057e091c49480e513260c7460189b3250524a612380c51252258e1c1833080732694062805d13aa03cc94089db097212ec11b923301d2371c05f80bd1b0251244da879b0f220f242be805312c60c7c4a489cd007126d606282e1250610644da871e93ab2694062805d05c246e411b80c313ba1e44990896313a9277611b80c3018a01744d291b905c24c84941841913ab26c438f43458d9a07b41a249cb92c6) (q (ReplayFast.packedGroup 6 0x27341428926907f416c3e640ad817e004c0048def008603a4056833583360cd241ec70f222520eea77825c8f9b0a1477792330eaa1ef614291130f761ef43e5c7cd04f91ef68898665850a371c4e645ef8aca170a2cdc40b27110cd678781990669163639786608b0706cc13e457d993e137c99440878c2a187439980868a6f195c4df43e380a619ac21e884307c501d62c68c7480e70b8403a892700e6444a24cc931246d0f7e0d185788757210c9d1419f804a51240cf40c5818a013207bc5c90a82172a072c45b1f3101ce0398237232e48cc2c1807501ca1a7c351879b0f220f244a9899d22961adc3638c6f01e21e7c4e68d7b0afa0f7a072c2e11caa01cc9198237232e03dc2c1807500724a0c6f7849907aa166c25d86c70f7609f44e680e50a6e10541d540e581ca04f42e68c7d17bd166e11b92630d9a184c07880f30f3e1acc33289a10ec9126617092831caa01cc11b91970b0601d401c87bb04fa273423c83aa83e707cc5ec44798bde00bc0e880e883ef1f0493a40e58c7a0392073cd4f040218f43ab40e584e22552039c0e70b0601d401c9233070a01cc366919d18de273404cc95717b101ce17081f701ce39549198385250611e42c1807500721b1c3dd827d00e6014c24c80e501320f541d6817e80e737bc986928308f21ccc0ab84990132264c99080730832149429c88991289126695685ef139a0eae44c8bd883ef039c11880c307a60f2491983850f36452c3c8869f0b0601d401c82e10f760eac05e9321139a272c44c8bf317fa2ffc5f881f716e50eae11892ad250235ec1c0857d139a0f7a1b2cbed17a63054607849903e901460288b750b2e2dda028c59b00a1039e17080e7097608e47f7914b0f364a0c2c180750072255c1b240e7846e160c03a803905c21eec07389570d9a1ad41b2d261139a2f62073c2e100ea1eec11b80c30f7a48cc2c180390d8e039c4e6836706ca137c02988990f963322073c0c300ea00e417083ab25062f6444c8419005e002407343ab8f220eaa3e5c2e104e2182c7af827f0012004ca2487cb274e264a3e5c03928a2479a386c40b0e191ef603a8eee87bf2f6c5eb8bdd17ca2f3c1ef8be28f5f1cb433046f590aa322234ccca321a6119c7bd46599ede404417590788c433da485e8fc52122472c85c45838b061b1431b82e104e21762301c6371225160e03a897489c310ac43744ab8c16185c386441f846e49821f1c6990ef90ede34d82d8874b1a6c02941f397c22f545e78be503e62f721cfc01304f50e76003891d00990d768dc911282a3428c14b90488133026404f81d102a10cbe3288732865309dc178431d9d9611da03ac07522250bd601c900b05d241d2176c03911c908be01c831d045e0bd41768ff4845f00e4117431d8072401a178c69f0d4619644d142718f221a3c35540e7a74e4a0203ad3411a0601d205ec8fd278626a203ac271271e01d4943831d057e0ae405e879f0c2606cc0a240bd863a0ae4123827100ea4a1c17084bb01ca039c36380bd25060bc499089bc863b09c4365879f246619fc03a82e1063a1aac30e868f0d120e0c8e882dd03ca077c96c8980863b09c4365867b00721e6c11b80c311064f34180c26519910bde0b08731193e264c11e8bb285e302640e8809f06390b764d0922884e3340c03a83bd00720b84079928113b61b2c25c84bb04e251dc31f89910d561a3c34485510a5222648948cd7001a1c7c1dd83a484e303cc25d86cb13b64a0403a928705c20ae415f80bd2506051611b8962817b091c3c881b3051902de233845b1ecd01d61de803905c20b043dc80bd010a3c0c05b82f7018248e4137883b107a216c46f8075056205fc1ba8039233a1ae47f780c1092e264c7e38053028a22641ae8b4b1a1a4fbc6874075817a3c0c060807505c21ee41248271249e21ac365932e84e30b8405e8271057e18fc8e94271817a3c0c91c8fef04e209cc69b82490cfe13842a840bd85c2461405e428d929a1ab205ec347046e02f20b8c0190c41017633d86c50d9618dc130862709461a44418403980ba00e41708d0328c60eda02ec171051a017417080390eaa1c3a146c17105ba0f9c1049255134908d610b873c82e30b740b880390d9618dc02e82e10602050c1c1862301c208d49a4879b282220fca44805d00721b2c9a4879b0cf61a0416e81710d8a18dc17085df0e6614d429482f1216508d60b882dd00721b2c31186810d8a18dc146805d05c21544194861d04690ca633d86c50d9618dc13086270f5e1a44344852909190c0601c867b0d020b740b886c50d9618dc146826123120f9c103820924aa154419482af0c46038418086270ef2085c2c4836f27490ca601c8681231215441f38205240219ec3628637051a098402e82e1056a0ca411a8626865351dc340867b0d8a18dc34f869107ae0e7a180c69110621eba16ec0390c6e017417082dd06521ee41ee858300f20c0422342dd86521a4c01c86c50c6e0a3413083e7040e08248a686550c4e085c16e82e38e5e0dba16ec32907ce08cc01c82e100ba0a341308209229a195410386370d26189c171830105b90b8e01c914d0caa0b4c362828d04c20b8434082e30b121542194c2e100ba00e431b8cc506030f24a2642f98e5e48ea171c6c50d9618dc80a80cd25e2107c5ce42678c6e1aaa11ac7bd1635) (ReplayFast.packedGroup 6 0x460088a330032452c25d82390022063c76486130d6e1ad435986a513b603c43cf892f033e22e405180a1060a02fc074801d1b9a080405e80f70b96150c290833b0136013a0c7c0190456470200cc2d70022063c00c41598d923c3a077c36f1bd6056200cc1f700221a8400c834703ca1a9407989db0d4e12e419e8231230a444c75d9183078a0ef405f80ef081a239a077c72f06e63d7c077827e85c70b8c123836a85bb051487884611f3d0516232814485af416c00c428d8536405a11bc01304fd08d612586c504690796008818f03ca07de881801883cb48cc19e911300220064352824b0d421cbc118835f078a24841e78dc7077a1a9c079928113b627348c1849700a6085c6bd87590efa15e42c08be917ca07940fb4231988200620d0c551086a154a0c6cdeb0e7d006600c923282ef006c0d0876481df154404f87b10ced030ea118c12818342542338f60803300445198011031e49f400c404f81da335c59c8ca7197206345c74019a22603040088309071a030407986cb250208c463d80ef003226e40bb89cd051a14fc29c804e8183444c07984b9068e030400886cb13b60c2415c82471ebe0e3c06140c1a2260e543aa80c1250200640088309046e26e44e68be4851b30241b28bfc81830304008422b80220c3419e41f38ee61baa0bbc247139a26b200cc01114660064889407da74a0ae200cc011061a0cf407984b9068e01f400c85e10022276c18482b9048e3d7c1c680c38d4a1a842a88589013e1c6c3d8853326460f148e340c186064a1a03ec38f00330044519911300220c3419e801880a301f416f401980a20064889830d0021006617b80190462030c060853918f64a044dc85e1139a07ca060c5e101820064008818f009f05f40bb823100224ab402783092225013e0088c7b250226e43508d7b13b61524061802d0d7a32c438d872d0cc2014c29181191d76013c74191c6833f4a2400840c1a8c600661ca80190eaa01461228247139a266200cc011003225849434019a226004435086a50e82067c36386cb0182125c1de830d1b8e4a040298759230608dc6bd89b9139a08ac2c0801900a215e43268507005908ae11581e517d108ae67281f783ee3acc1128b1083cb1f049398ab4833f0044079818f861a444a0a2c467031d030675d8010817b24040cf4011802248ca05dc55101231a8c22e86ac80e71a04039946101220af2039c0730d990246351869f11ee246a039c6b50f121d7c3cb801c802f2c9c6288c53116a30f2008c017002212e4889823700e61e441e48091250e34dc8c24091879246fc12386c70f362422039c073185602441a4801705620ab499d823722264a0c4a48145017a4a02056c2470651027e4bd805281230c4400b834905620ab400884b91ebe02b403980d11cca1aac44c8b6d0c5252841994011802e08dc0488011055a0ac499d919b0f3e0efc36640918f3e010a008c2372226005c1238091063e4a1c35c80c124c61c0c0084091a4c24aac30981b2802f005c0568073163d005e1ba80910692027c8898405222646fc340866300e6005c24b86c9186e02ec38c8674817702ec112936f01d902ee59788951615005e11b867b01e646fc34080730d0e1d9c6158883002e0a3204fc349070602441a486810cfe19ec0399113046e027c25d914b01e61e7c0f28c2b1106005c34389a111ae51344e8409f81220d24340866306ea01cc04f8497186e2c940768225278a4dba04fc09106921a0411b867f0cf622e449789d7013e01cc615911307aa1e7c07982370d0e220c35780170aa22c6ca2682dc813f24bc11b80f3088a1e7c8898073223e077c04f8437185600944418959002e1ea2048c3a301220d2415c80bb097608ac88987910d8e51d43cb879b065508ae1c7834881774e3c0794091a47202b403983d3097212ec05d82b90122444c11b8073097602b425c80bb071e1b1c6f792830c7e4e3ca3a86ab289a47444a4805325021a444a1898081230f4c03980ad247212e425d80bb0572444c88f8c2b05ae08ac0d480ad00e60344941938f08f211ac44c898b00ce02443f2833881772eec5898bcd17962f145e18bc10f8208942ce842301750f4e11b83d2883f0f0411043d381e60f4c9c782b887a701cc36686b501aa02b4039888317810e8e1c18349815a01cc5de418b831640141478fec81d30d2412583ba815b02b40748285107902b605691030f790bde6e3911284b71ae4637418b8536062a12cc3a7069903a6a3180ad850a02b407486b904b2281405f9113046e0f4c4054259874603a436480ad097620fc3e68285139a154412c825b193e444c006860f26a103a60748247015a1f3417881b30f22444a074c3a3097620fc05687cd01d20bdc2a840e9874612ec25c883f015a1f34142841f160a444c11b83c901d202fc2a8855323fa327c9369328883f02b414289cd0d46096a1d1c0ad107e1f34142892f083e1edc35a86b908de08e42d883a324c222e42a788bd06e511be14280f3083e475c03980d50d721ad441f92a30dde20ea20fc83f050a444c1aec70f0d9902b603980ad0d6a03541ae84bb0472220c615435d815a1b1c05686b700e6035435c86b5050a03cc20f835d107502b614280ad107e180a056c8550f9a0a14941846f1c76406c1b39283046e1eec056827e88df11bc436825890ab)))) (q (q (ReplayFast.packedGroup 6 0x1d9628f8d08895f066c2bc41a78a02069a1bbc009095d087e10f83768e8733945c883c1197509e63d887b7013d065e13c8155032e482239fc27d03661dc413e827b137206cc009801511891c663b9857e8dff25ac4b246bb841e14da359c52500a5161e55b808b1701082e105873f0b0d00be241802e802f46d400b469b800e013401780c70049171607085c48cdb3d8c06d90a08cd7129c0458a2683fb1cbc0fe458784161aea25dc44525cd12a60858586894b0ad48f544378a521aca1bbc08b18210c7e20a84170c2a509a18bc46923850b367b0846921310ad64798b7e81971db420d8013019617ec41842258a4a19aa00bd189002d053e2878742802f08940a7801707ce08248a682bd002222ea00bc017044b053c35382bd07c20f1475d83091c7a11e200bc14f057a249c71e801707ce08b45de8735002202ac0478f6d1e963cd4216864b062d088623f804c831720c433680cb083502be3e08783015d061e1d7869a811f023c5ba80891541053e00b831f07c2005c340801107ce0824116914d030e1b140c58039054a053c45d86a708f1053e340801104c2053c1e2837683171b1400b8681030e0f9c11683e10e9e19f433c801104c21d242ec8437113a088423c82c5236608920c3c01707ce08248a6822d07c21a0400886cb031622ec18681870ec9062e36286cb002e19f433c86810022098437f8749086e22745ec83d50612062a112c293059903a625d9192802f089400b83e101d20c2415a4225802e089415e80e8887310b47b643f580e2252a112c2250cf63aa415a801104c20f8466183e7240208143629129001600346c08551195e024446b89cf07a90de606c8057165a2cbc58584391655089600b80e98aa232bc1bc40c1a0161fbc85d4017802e0af406080e9044a2f2416a884f01b2005c1128551195e0af406180c101d200443538a9b15522a9c53d8aa515421c742ce842d1b45089600b82bd01862f62074c01119d9030600b80c3057a004401c8bc9208e426c54f8bfd17fe192c3168919093e03a200bc0110cc61b2c00b8187044a030437f8551195e1294492893b09520fd454d8aa714f62a9454b8313120d12a60c382850ec9129600882ff03160ad454c40c1844a1b2c00b818700222b740608719153e0fd63af82b4844b1b2c00b81870cc600441fa8551195e1bfc01c8ab914fa2adc55682250e3a4dbc2528ab087eb1b2c00b81870d8a00445578039208e03042a98551006a13b428c83f510e621f43e387e122fa017c84982851e15005e00b82d5861a0f8200bc6c50d9600442548039002e33b415a867b005202a4009912708323784840401780721b140088aaf002e249460e832d17820ad43e183e0802f18dc1308f031a6e4bd416a8de1002e33b2254c6c50d96004484a842b0946449c054802903160ad454f8bfd09522d3238cc76708ce1c623b3c28f1e991d96353801107c23aec1e2830903162a945428aa9083e2a72206c08108190e961d288c88dff10ac84a436d88161e2c32b818e85ab0b544d1872f075e0db2050c6ff01411d7e18483e08093083c024470b8e0a1c2c3134747888a029a3a1c40b15fd1cfe16886268e5b00a492b4719851e4162381ccff0ed91bfe3fc8d7d1549010e00a80428d371a6c3be410f821e0d3a37cd2d109291bbe00884bc8dd7124c06592aa8d93402c14f9094858b0b14152818a830f47940c390948d7b0a2c31343718e5e0dc2047c08f011a2a1235dcbe70c4d1ace02986570e65010e00981a700851abe0ae91fa883b1bfc2fe86f8817b02f420e46ada1aa0a8c80b46958c9617920a5c7430296102c407468797b249bc59c467f801a13aa1bbc393164a2ef41bb8c2686a3043c1a8466d8d82123216ec50f0b9905160a2866d05b9180e30185ca8cef116c233896b1e51039623380e48cdb11a4649464d83ba074c02641a3834615fa1bdc1d903a201321bcc0ed06f203b45ea837b162918a601c8bbc8c071dcc02945ed9f8642943ea908e8a3717b44c6447997ae11e45f2437da1a2146c22f8f7686f30df41bc45b1879e07ba089c039053a3752087c113021d14e625d84568a430f741e288e289b300e414c84dc89771a544ad44b98ac6139223ccbe9083e2dc2237d0f508c23e8a202c40521e511761c98996886f052c33a801c863f1c9c18f437986f22cd221ac59f174d10961048494881b391c1d1440588c23e821e9cd1523c2447c2e443cb900e47dc8a442cda08a3ed41669056877f3f1427e90bc87473f7c68a93b286e713642bb436ba13a13fc7e043659f8213d484b43498cea08ba1a3d13526f50d0e3ea9002831b1cbc0c6433da16a11847b743398072479a199c62f053a03c2195c32b08be11847a1432b9e7a11a481643298e8e1a24212431f870e2b0218dc0a30d990c5e15192b085fb13dc41642f789ea0c5a0cbc229032d0bae34f897e85af0c6c4c342cd89fe0f2a12cc3e9059908e61f4866c846300e419c422b80720cca110c6e704b107de17e896e83cb1aec3bb419f80722b7a0cac3030f71063e351869f00220984313414988b6052207bc3db032903c601c94b081d30a5c41340d584960d0a05fc505272d02f689c84de816f3ebc7de82eb1e49028e01c80d481431fe4604409b8d4a0044130871b0d161982027cce5197633841108b90803302dc85684611ed1) (ReplayFast.packedGroup 6 0x12ea0c0c9dd01460b5c41c839503021a3c133483985ae518c387924485af277449389cd13be491441c82d7032a05fa41cc9dd124e27344ef924501464a0c41c87ca93bf004401c8c2093bb440c00889db807233b24ebc19512551af631c874f0a1e1af457f450ba186142c85441f180a60e4496781f0891f1b7c247813e8d7b1e3435e428185c60a0400b49a9856626a24ead22d002d14de294853693a331f41a149cb8baa174c6ac4111822201324c9c2bf17b1041e083899293931d4c988493380222aac6158d0300ae2c9237ccaab185601645de421384261be23d4c89712650d46664808d1591043e1a8810e8c1f183c30587a928591c363ca870c938b18e43c5869f0d8a1af620586bc90b310ac12ec85904b91d8e1c987630db527063698ba2937f0e3c03948bf917e476a4dec50726e126ee28392ea936f454428994ac936b13fc0f549b380222a624d7c01129ed26b6277881893530abc00b49a58be21bba022c74f00891f969d287e50505238e6f088e2934722641a1433fa2921254107820904260cfc4d44855894a266222dc45b01210e7e42a839f08ad268622d877286cf0d9c13e499f896605c24cccf3505463db24cbc2cf1a2a17ea16fc2a905bd264621690c683eb07d4664498d80a60d9c47e41f59952336466e81f51905262604f8550930f167c2c849838be231f24bfc535082d149e8e085528223149c0884187842e061c029497b913233224bcc75329592166147885892ef0f1423c477795121dda4b2c47d12c925d624a896580fe2594787491d923a3f2a4b1c74d092a133403f896292e740f461d496f8f1a3c3a012c247008e00924b5c07f08a925962ba845692c715d429c49618ede532a4adc2790a65247e824803512ce428a2c9c95b123e164a4adcce512e63382285c50b23d1256631887ce90a704544294955985630bc6198c2703ea306a429c07f0ae2214a4a9c29b205d164e5cf859f1a11164663a859318b9068e6258c4f0b223152024c57f0092068a4a7c715095125362db81ee807b00f4a7684ea929702ac996911c92930a5c86344538ae2114a2c6ccbf201d0bc6351869f0b1a0bc2423c84727c1251625791c481c7023407149438c7e4f523d3cc2f185a306c61a87a718510d0e6a2834320211ace2b286b29073495441c8322886f1a3c21b868892771a4489f845128921dec0bb470d8c7a1c3240ac29720a11d9614b8f4a868735141a18fae880b08141eb40e581ca101228fc51f0ec90be62e885d50bae35da0fec2f903f91b26364828d854a0a322d0c5a10b3e2bd22f3c32d190516165488a8f0b3a2a4a18cc31916f90a4631682908a3f205428f85851a090b7e147905c833b46642f340c5876650940ce407985360aa406c8f4480a30b7c0288079018924de3218670923f16742d48b9a920f014c3308772912b022c48f4319825e02720f9c5c9063207ca2d1c89501c2241a17cc4b105f1166613b84b084d70c4c13545978b2e33cc68485a319c1165e2cb8cdb0b3233922cbc5970b3a33da356c6ad05560a7c81a40b7807202da497c63327e924961e391f888b71afc22d47bb8d1e1eea490c51516450b5e10782d6919701fc46548eb849623aa395c249129d1c5e008826089331b1424c46bb92ee50ea358c247126d0176008805c8963092c25840458c720112148c64b0521064e01c81928643141c1904083841a084c04145938b262e02322cd451e690bd617a90a08c4b02ac5de8aab185a18945bd4089811230b216dcdd105b50e261c48e44891f3a7438b81550c89057630b872b02b90c9624786b106490fae1f590a08a172eac43940b5852602d21d8c50b07610d8e10486ba869b0d341b18688923b0a5c7da47f9a24245243fc43bf877e42e248cc7430d8220c2489d0bd0f0242e2484cf5301b641d2483c0db1ed52406283897891ef1d0c24948f39baa403a473c40d061d23964718fc509ea42da471ca712015237e9d1830e9193007404f48c78a5615423bad3a50473201c11c40c9973a0324066841682df05bc1dc8775069d19b621690c2847308e47af860b28e5107e56a8ad91516107c56345c58b8a19b2462d1e705360caa45ec26311711fa65b88be517d21fa45eb48bba09e0a5c85d48b999a62ce407694c7194d22d600c8cc8913b3cac2308fd680fb0e0c03e45e7a27e0c3a071c0e30bcd225685c80d91f3d220e2f8851a90df17c48f343b1887a0ec2436c0d90dfd21ae7b18461213d216e66b8cc90b522e3a42ac8071fbe452241fc2b907164e921bbc1d706ed0c8629184e68473201c7af82391bfe0c8241ec2ad235520ee0be813e8d2b42ec34a904e905b375479a446588ca49ec85c446588d211947b44827a7fa3f8a40bd4c920160a8c85d480fa01a0a8c861480d80f65122405d465284a115a1b0cb9701162b421a8c36106c60d44787804c8ff3137c13d8c6f007e12523a1c0c71019013e3a1804e8fcb00fc24947cd8d82116a3e1cdd520651ef624980c70bf51ebe5c2946e88b710443d7422191d208820a4c46708b60522312c08b0c49075e0eb81cf00991eee3c786e51d310ec6788856513121e7a041c08302bd05260a48f9486a301341d883508f73325c2bc47a9802a50d23cfc43d240d01565a78bf700aa2b823c1d465102e0ed41d986e529691dde7d4846121f51d9e88084f3220d)) (q (ReplayFast.packedGroup 6 0xa140088075087a102c37f8a711e6a0384565412d810201744d486810c6e1b2c096812f1e7e3cac09b947b239e3e8a040c05d135218dc36286cb050a00441308081025a062c417843d11ca0364565418b8c6e04b46164137861e30b2097c6cb0c6e01744d4812d0b021a0433d86c50e56515c205821701da332461686a719ca1efc0978cdd026e05142468cd907fe439c813947b1fa1051620683a3227e09bc3f241378e064a7c206412f8d4e339400882c104c21ca438a8cbb06b63aec5c8412d8c46515c17640818022036c565407580ba19ec31b86c50d960044130882f0c4e177c5588c4b0d22315c0c5852923490176096801b0026002c84286810cf61b14365801104c226a402e86a1059601d409784a3224e031c47b883101020c3c03f93f10036002c00882610d360f7400b412f80220984362867b0d024214096801300ba1a8400d800b059601d4365882f0d4e18dc4d480cb0816085c09789710b2d04be0088261130a154439485011d7605c203ac6371fd20a0c0fe82430aa10176096800b0c6e26a400990850d0219ec36582850022098402e80cb025e189c395818f0d22113c4ae91fd02e204dc344814500ea188c17a807103b2077c197837a80eb01d44714145807251a209bc69104ca00e40d1845f122104be362801104c219ec6f790850d020244328405d8022098431b867b0ed604b4005801b0026421436286cb0946017447b83451bdd04b6842867b0c6e1b14365801104c204b4097876b135212c409b861d1bde12cc0a284570452128c2d18831234a09e41b142299bde004405586c50d96032c1148623042e4784223422996f616444c3919e828b18dc33d81370c3a12c44d490850d021b14365801104c20dcc4b84137802204bc09682610c6e19ec3b590850d021b2c0c7805d019605c41bc8d03264504be09690850d0219ec31b86c50d960044130876b025e1524048809f1636017434880cb2542147a097c9a90022098431b867b025a4214365841f0c4e1cac348822905ae04dc09781451232128c3118c2c845319ec20f818f0c6e0044130812d0ed6421434080d3071208a42964389a10a004413086370cf604b43b5841f01a6063c34086c5071214b6933898087130e244ca432f8a5a251c1c4832e80bb034c00882610cf618dc31386910d960174251820f041214dc8d2441f825a46fc6f7412d9d7612c4365801104c220bc362812d255225c2096c9a90d960044130882f0d421b1435390850d0219ec31b897106e605c422b86f901961c0c25185e302590dce283877306e615ec20f820f04f2124c2a8929f13091be635086cb0d8a1a9c008817108ae032c24684a2825b1b2c36286a70022098431b8627025a15443bc8715083e115c0a2804e8ca3340c2a845a38d8a19d225dc67507a912ce00882610e161e72258d0850d021e8a105c67b0c6e1b14365801104c21a84417820b1352027c2c48773087620c48fe901500262afc9ef443b9fbe237a20fc7731e1e46421bcc67b0c6e00441308627031e267a121d163096232ba065c0cb21720de43aa86371fd241941478039048648dc4d49033189218d440d8821106623d420f8def0d561cac3489087296e43c220fc6c5002209843bf89c5031e441c367843d0ece1bf2121c039002219ec37c40cb802242e41bc87550c6e3fa4832828f0d8a032c78590e308462a7c2d18305210e0c8c25d40cb802242e41bc87550c6e3fa4832828f0d8a0984417840b220e26a481986330072094c411887b103622a410b90c9087a440433d86a1006a1d9c3e182430846503413c90e30aaa032a1bcc37901a61d6485c803900220f848c483e7077a1e44116843b078a0c342d1841e88772dec61b8eb318750de621d8d032172434c3a483790e6246242a8437980721d2431b801104c2513c90083e123120ef42a8852504f212cc3508379185510ee3288749246d090e45486370d8a0044130868901a6189c3b9843d22021d9c121940d1032019421d853921e10dce30b91910aae0dca4adc51302fa25e409e491582be256a16bc9f305ae24524f9d3e313e51d1e92a890d0e8e0a0a4f9d1f30155090e12193d292ef14443b4469591761a5247dc1e10a224fdc88841498a2204ea099cc8b0292351203ac13300ea31e246cc01115a9178609f8a470bc24c42346c6390dba1a2a2f0c3c71889043e10b810e893f004454c808d01162ef475d8b7087530e141d4854317c90ea69228bdb00222a642538be90f7e178455a88d911f60ea45e7849f177a3aec4bb43a997b616740088a99044e178492283bd04661ae436686ef142649fc40392f50eb22f5c1d4838086cf1ec40d983668bd71e5428785eb1bde4a0c34693cb13df18f43b583908fcb4a7c83887e48f7b032c3de946e8f3b1dac3ce86aa8ed71a3c3b54909858624223c2c63700220984069828b0f0a1a0a3a3c67b057d0b1671e8655058905d6008817b02ea1d1a4f6c4ff003d27ae01c829b22f105860b0877492830a7c4a049e785460e6c0b689e693d318cc12ac29f04a9279e8ba806286670c4419942878c96067c40e87c90c6a0a1c216867084570afc115831100f9017e01b842300bd279631782a311bb130c21388dc93c71d5491b49e1802221224eec5631fbd20e631d82b3175112ee1898bd0805f0764017837a85af4cd40ef817902e6) (q (ReplayFast.packedGroup 6 0x1747f38fcd0072004406f8fb3028a3f7421794a8828b3f9c7e680390986208c43d80911dbd037e016938f1e5d00b60168fcd01b2037c7dd8035028a017415c8fe705fe192c1358fbe81bf037c0a2cfcd01b226ca09bc0911fb9037e7e6802d05c201747f380df1f6627942618fd5103e212c06c822a81bf0c24179402d802200b47f38fcd00720364a53402d810a004401686cb1f9a3f7401c80df152904ce3178039053a2372096c62d055250dc89a8aa281233f347f3803913ca130c0968fd5104621ec32f86c71fce004413091e909da317c7af929f1fb612d4048846108be3cbc7f284750b99036e06d8adc81c3004421580e11e5e119c0998adc81c30b84215801106163ecc7e6863501c227ac14d8a9f006e094c02e8fd5103e212c115413381be3f32096cfbb025a0a5c239881d0f9218bc2169480825f11ec9e6412d80723f32095c6910ac63b2c0df801b0ccd046655d943d092a1ec452740cb8d96032a056c0ad0b5216745d240ad886a350a041c58d0842236a03ac9a1013d01ce039879b07c201cc2da85bb0f1e01d4351869f0d4e01740088261071e340c04186c71311020e3668d5d0d6e32744ab88b480e7340c8df805d050a1a9c03a807301061b3400880ad097a0464008826108b5046602e82850d4e01d40398083002202b4351869f02320db413089c30aa10466353805d050a01d40398083002202b4351869f04c2046405dc7410aa102b602e82850d4e01d403980830d9a125c351801104c212d405680390a6a02ec17882d312a90466351869f0d4e08f425d8661096502ee4d58416815b017414286a700ea01cc04186cd096a1a8c056944923ce0ae48948009199225fc44c40ad8016269a041c0110d8e1adc051895708ca020c9a484a2810742ec6af904e80e701d4353805d00e61b1c051895708ca3322039c073055a01d4351869f00ba004413080ad0106063c498809112e205f48df855105a61ea2041c6a7055a06cc32e82730ee233141a4893280e701cc363869f0d46020c00882611a060f848c48791131101ce34f86a301061a9c02e8d5d12ae01ca041c01104c21d0438381c680e701d404186a30d4e0174008826100e608046ae870508ca349404084d68107017427086990d4e004462580391ec202068df84a480eb004435387fa80bb004402e802d00ea02043539346810300b402e8011109219ec31b86c50d96098404086a11d762afc0418205040e08242f983d70416466420d84928107004442483e4810301740168011129501d6016805d002221243408d030a4d00b602e802d0a2226a434086370d8a1b2c008826100ea085c085882f0bbe235c3988369130a153a03ac05d005a144433d86370d9600441308075105e189c395818f0d22020402481e307a9020689e835722cd01d6340805d005a144403a8d030a9d01d600882610cf61a0402e802d0d8a10f439480910a221c3431b8075010602048e040838a22311c2e3889102ae04ac098817b039e1a6a040c05d005a1e6c0f1806b0a2246242e640758e521402016c0bb0d8a020c016805d1352085c00882610d9618dc33d807501021a0468183e11fd2239c61040bb805a0174340867b0c6e1b1400882611a06470405d80488107004413086370cf60174016818f0c4e1a44024d11d238210141f2402d8022098436586c50c6e19ec02e89a900ea02042c0868128ae1e6c08c882f0c4e1dac2ef8691025a04bc5c983d5240208b47f483830a6e00b4191873318561234041852500922aac25387a6825f017431b81190022098433d8627025e07740f3834d07cd04be340805d0c6e515c3cd86c502321b2c0088261105e19ec313876b0d2204b42ef83d70be614dc24683d523124c7c16988ed021e05dca75412d83a60f5432381a50b9614d498f808682331a04362805d0f36053c31b812d00220984365867b135201d4040861d087a085c08c8205041a23a40e9812f026e1ec414286f507e2207c4258681002209841f38fe9005a01242e585c909da150c099413782321b1436586370cf61a0402e879b029e085c30e88e903a604bc096801104c226a403a808103e6180c27685430dea0fc440f884b050a04ce1188137161a19ac59c412f841e20c400882610e0647f43948cb100261c540d3411980ba1e6c3628217087a1a040a7863728ae04b400882610d9619ec4d48075010204bc099814527e20464016869b03ba17cc1eb414584c216240168082826719ec381848d050a1bd41f8881f109619ec00882610e321a0409985cb1a0613b41188137161a2ce459e808b0942289a09bc1c10116038402b899a826704cc0b2854f02d21542099c1a90dea04dc2de83f110461fd40a286772a1604ca0a2c46f229e227209bc6f50b86128c27683f110461fd4094889c825f18dc097412d80ea0174340867b0c6e1b14365801104c2006434888e90c4e04b4097c79b025e1ef4681854f0b5e1542097c217081610f43948b1b0a0233ac64c84870016006c06393f10d3619342f981f2825b1b1400882610cf618dc03a805d0d96006434886271352085c4748081120604b47ef89b1028904b61878c2b155630a425383ea81030b8401c876b00321a4431386ab013e085c3cd8145045d01d602e89a9050a0044130808100ea0b8401c85eb1e4a3cd44da8f6e80eb04b404089a90d8a) (ReplayFast.packedGroup 6 0x37c77043498936175c3658f1d025a3a22147c503025501fe230831e80f740a423d807b00fe0a3c377433f8bae175401b842308110c9e14d8252863f016c74440b98072175c2ea829b006e108c12980b908110b7e994833e85a3106c244913085930dd490042b19aa204da14bc797003a2712147c5f50739097e6948ae1093a34720e3c76f0515063e5828afe8313511433740918562024202dc04b05a1013e4f787568097012c164805b079e0f44027414784120c0c92a404f80960b4c027405b80b62d9459d91c100b6040402589c70d7204dc193849704c632a467094c701d9047635c813681ef015c59d405b80b62f6a025c039185a1a9c6728013002200e408e818f159630b46418b3b19c23aec1118c1723824c7c5c8804b01da0f1465481370f7e32ec38e8147096a1d840c480f719b1047608e818f80222b2c2f38bda823b04740c7810101d9063e08e8717007203b40e2838f185a2e4439083c5038e32ec37686d8823b004401c8735009604dc24b811d159630b475d83c51722465465d411d8e6a012c09b8497002600441f0911d07062b2c5c88c83167632a405983db232a217c0a38cbb0676047468a8cde82a311ec18f40c392a611840c74005800a0aa414789cd018603640a88fb9050a371c16f81b7124e3aec0088a8a82a30a14a4340c3800a2734142921523c500164e6800501864e3c7b640c3800a0a144e680850cca054431f892704d60bfc12f800b00b6119c65e88bb205217ec44c94651d764d6a02dc0110026016a002c285139a0014a43891c800b273414b8005271e3d2a002c285139a0d3c06180051b8e0542002d1e910fa1fac216862d036e1c8c69580051bc5030e0618349050a27341a791e910fa1fdc14b846108d24134829863f1b8e1a4412f815100165154765835681870a144e6834f23d221f43fb82970c824b3490b87650186414407e83090daa0542061c9cd06b6030c1b1c6dd12d90d3e276835b018627341b1891d09fe13d41a4834f06ad0d8e4e6835b01860a140159269069213cc1a6835686b70aac149905486af205485f434f8dba040a1a6c17d13790d264a49056868b0044683418d855a183c12f40d581aa09d40c6433782161f4219ac6b720e21baa168c03918590b3e0458b72834f1adc0d391a4831b0b44167818c865f42ec32490a6864b05b40dc812886471b7478b431d8be2143c18e8549253e1d4c00b431d934a120c24080df0be2143c291852b0a52104418e833706464c643268391003a1e342e1863d0e310c8e28785f101be148c4d284810a520c7419b848312590c764b7944085e71edc2f889a509022242178c5f10a1e15244d286b707210bb632a86ae84b7091c34586b902ba096a165c63d0d160e42139c52327d109be0b6842880b70a1402d426b8d4e249a11ec50f139108ce3c08b9e80bf367c02f405b969a016402d8a828453148c114422f814a3b1c06f8ebc845713fc10642298a0612e400d86a88407062493f892306b6245c12080310405089621682971abd087e27f863101f61b4ca0c4217953e12745fa421382a2247a106c959003d082e18e8c7c829322fca624107804e078410581490212041c9fb420b83c2009c0ba41fd8c5a2a8a0f4c7b70425031e0638f5083cf01fc22941af802206ba0a5c639029507763db871e80fb01f415f41d9844a07a20e9c83f057d073e09b8f0a83830fa419241bfa27a202a0d3c6530e0505de8e083d2807f2f64640832d1591004e9228d030026518c87687850f221b2c31b922d007e371c00881a7078a3aec42c8176834f4914681801328c61c3a0c5ccd715922e3c615869d19a1004e009803f9a062f64a3181a7037e1b2c01f81cd1a064914076818b177a00e48da8d0317d2518c0768991075254120c5c3c51d76062a0dfc1a7236a4914681837528c6440c00886cd0cc62c1487687851e1647440be8bd90eba06fc54c93490a7a150c42485e910da2f7a0dfc0ed15322f545af8be4834f340c3628013007e49140d383c517b23aec35b86c7077a373449a853d034a1fa20d3c6c70d8a028c04c41a58d6e054e00884a2807f1a9c92283c90f221a7c01f8cc51a0646fc88182330e7e00449608dc70026054a0c9c08f16f6525454a41538c4a2a645eb8b7103262f3a009d2451a06371c009403f9a06491488182330d7224ac83485dd0701004e6819245220608cc4e6825b00261e448df873f13ae0e02009d1031a06273412d86cd092e491489091b50466069413d827d13720d9c2c18013002a00fc0a986150c2e0cd478d8521061a15cc2b6857512ea1ee446281f4834b440c68189cd04b61b3489091b5248a00440d181811132069488f80ab10a906968818d03139a448412d86cd248a068c16983cb0ddd068e0088303100e1eb20c7c99905363d120c5c01117b62a645f48bd716e2127c899417781da2e3c6648ac91972335c42d821e82d314a4064415783d6402a0a7d0df0c4e09dc1a740bb84f202ea0a2c693049218dc353805d0d8a12643c286550ee225441db413780ba1b32070c9cd05722f0206fc47b134900b67e6802d050a0a3c15482a51f763f9c7e780918caa278a016cfcd01be18a40168f2f01be48547d98fcd007203841288fdd10461b2c048887b1dbe3f9a06fcfcd007200b4797805d1fce037c1858fb301c210b409b84dc81bf))))) (q (q (q (ReplayFast.packedGroup 6 0x514269863102a2131c12b85a70c6e016c02f84c110ee1b4445488f90df61cd402e89d480bf02142c584d303b208a402f849084af0514033808509a601fc3188151098e04b42c58097064e124402d81d91ca6092611484c082a311848a18887294905160968067012e01fc0a886cb00b611840a28ef11d4e0a9c10cc73b085a070e318801f22d221d430088f0828b051403f80670d9604b40e18eb5064e08620e1c14502a21b2c04b81c300be037c76e41c3828a01fc0338097054e1cec0e180df1ca60a3c76a414582a2025c03f8067028a016c2308469003a1b2c09680851e2a3ac477682a70e761a440e18ed9273e11ec187863f1236175c2ea85d11af235cc29a8d82828b0c243658151025a019c04b805b08d211840a28eb11c323a9c75a81130842086606f8ea2828b054404b805b08c211a418486cb00ce0b8403f82191e2a3bc47198145103622a443b828f1e1908660a8809700b61184234830306120ef403382e100fe0a9c39d81c30432388c71780df1c3d0866153873b0386016c23084690f5607fc3d281450542187c40d88210c0a1b4441988f5083a1e1c4878865074247b47318e611cb608a472c41518d9602146e9812d1b76025c153807f0e76070c6e0806700221a9435086c704c2016c48d82191b9e117c0a88dc48433174c2ea85d10be226946cb80751b25070e2108347080d05462eb847b02a21bbc29a8d72825b019c04b808500fe1a9402d86a10386076436386cb0432373c6e9845f1b8a175c09682911b82317c6d642198022098402d863108d23c5421686e1003e3c2443a843d0f92189c154893683b3134c23485a483871a8404b805b010a01fc0e184d308c2131c0ec85690ac61304370842d0b4e07de02e878483b30044130845108ae1adc005801b11ee0adc0e741c383861b2c2f8808503ed01d604f80750ad21dcc2b281d883ef374c2e8842d19a5070e04b80670385076632f82de8387036400885d30ba22b3c46c85af15a5019e04b808500ce01fa0a2c6330532094a033c4f900ce373c02d84f909e63c240a2810d0b4a13b42308eed0d8e076202fc2a501b2017c19f419d8a460542033c4f309da0b8403384d31b9617c4095805b1b8a0fbc0ce8db10892223c4448837110223841898dad079a0cfc6e0419d8ba617542e882490d26095a033c4f309fe13b403381c303ee016c1f78461033a39840958e5a833b007434982ff053e37f4774819d087623a498d85f108fe15a44518218853f1a4c2e985d50ba217c412bc9af1a7e34e43528565013d07de2b084c100b611844ee84c683870c0c160856080cf13cc27f84f90c6213b417080930f5607fc0fc87a500ce07dc14f83090f360b042af85c111260a3407980d904ae20040e183ef15d10b063cd805b08c20cb409582c11bf90cb63cd8df50583078c9c6429f814a3b0c095805b08c23af20fbc2c109e613fc1de830f00220ef416081f70982174c02d83ef08c2131c2b180d915c507de31f801d09da174c2ea85d100b60fbc23081f70d2204ac6fe802b0be2269406f8d3f1a72113448a41f7803a17542e88ee90be21e0c4d78d390f761a8404f409785c2021403f801104c207dc17f83091b6616fc72b8e6d012e13b427c84ff09e63a046f28e7d0be22694015810d025626bc3a183b10929025e31880670b7e0a7c73980971d02037c73786cb1d0a0c9e210801f037b45ac2034097837a11a404b429f8cd252920fbc011010a01fc6d98e1303ee0a7c2348e80853f16fc6d981f708c239cc34882610bae17542e886a50d961b1c14f809f19f612d4674429f8ba617445da85691ef234020fbc63305c21a5c74083f10b7e206c411887f10f6450c1fd8e7309da13cc0958e7c83330a7c1558e32828b13e427f8e00810b051403f81990d96021472b8e8503ee0c2c1868e131cda235440d87c710fe1124739812f1cde0946210840683ef0664042801100fe02ac88e80110156077c6f288491d021b2c74281f7271e384a0fbc4fd0fdd02162e8803903ee30dc0a2819903ee1bbc02d86cb0d8e02140fc87a50baa174418686a50d421a9c1289465064e34646ca93391d762eda193c01104c2027c13c80750ee6197c18fc3f500220f9475d820704124fdc954853307c61252128c5d30ba234020fbc039150e066425a93cd002201fc2eb85d30baa02ac6328c630b7214d429d8c6b18c21bcc6344199828a01fc2b085bf007218c40fb82510146066409b84c7242a11242af888f104a0c9a128ca8703ef16fc0a2856100fe07dc185830d0abe029446a881b10fe112426393cd0d6e04dc9e686b7274601dc350830d00221b340098ebb07c21e1495482b71086154a0fbc0390022175c2e880a318ce2adc4038c23065a04dc5e5419980224e8c75080aa828b01fc0a285bf028a004436581af03ee384c74280271bca13fc3f7414580723c0c69b83050022175c2e981450156066425a93cd063e31920ccc199014600e42eb85d30baa17446338c7118ea0334496877b2316397439286ba828b0c1405186931e06498c89181450d5501fe2eb85d30ba2126c03f8dd71d1200e43658f1d085a04b4770812f04a20c1469b834518a2313c18fc77b1849094603f8dd71cd238dc24d807f1bae3a2401c8635053602e41288ee1103604bc43f84491de901fe18f807f1dea126c2348f190692) (ReplayFast.packedGroup 6 0xf0440440df80022c8428a8085036a079c06f932883cf175c2ea8d6d15f2351a0dac0011642145404285d30baa11ec99481b503ce272c1f78d8683e317542e88d5b07de36220f3cb2108f64ca42b482f0836b0004590808508f64ca42ea85d10be234e2075c513000102fe31e8000814b123c5234085810a02942604085817e02140f8801d00021e5431e85c10a2a1b7477b8257272e159407585a6814b02fc04281f1014a00042e081b50b1e14542e985d5020a1b5c26888b310ae20949c380010e9e1d4c2d3858b06820e6c1cc81e683e300043ca85c10a2a1bb43d581ff03f21e942ea85d1077a363449081e30a7e151c6ca8bb7101236220f3c5611d0e157a0ecc50d0dba2042042c1d9010902fe13385a7000218f40f884c103ce0a5c05f426783e2130403485d30ba218b412b81d90b4a13ec0dc84ad2919095e316800100d2006c263842d0c0d006e3488ecb003614220f8c00109ea3a7c457887903e200ec8f485a683e313d474f88ad119e01a42e985d103b240042d241e78e9e0002075c64f01d505e634787950a1e0e4424541458dae04145a941118002174c2e88d3f188e15a41c84069828a00040348da50a26134c1738111000218f40348da50a261e543c587971b9e007422f84ef1b8a372c3488cd5277e3bdc04f86bf0ae2203422a88a3237e1da2088c0010c7a01a46d2851309a6175c2e88179277e1b7429282570f2a1e2c3cb81f11b9e014c00e845f0d8237144068d7103ce17d4088425780d2369400093bf0a46370428984d30ba201149cb8dd30a76108469a41f182f201a46d28001277e148c6e085d30ba21dfc3ca8dcf0b5601fc4664179828a000431e80691b4a144c26981791b8a1a4412482570f161e5c3d7801d08fa07c212bc00100d2369428982e709a50926000863d0bae17542e885f10f2a1b1c3658a650b8635c403a8d8882f3000431e80691b4a144c26985d70baa1744218845f1b9e17c43ca943f0d8e1b2c53285c31ae23624347807480d305e4276800100d222bc74f85051b9501a641082491b6618d4269803904a60a74034424982f213b400085051b963a7c45987f701fa09246e286910c7a095c6e784d31b5236cc09683091b7e06ec093425782f2143c000424982f20004124850f1b9d092622f814482f3134c00081791ba607de14b804482f305e46e782491b8213ec0fb424982f2373c27d81791b9e10b426985d71a3a34a422f847b1b8905e60bc84f51b96134c000822f8be21b743ca93cb0bde1b1c1c8417989a600040bc8dc10f2a01146e981f7884206f60de915682f3134c0b9c31d0001051602d8db2814f029c0b98179088902562eb85d50fb502060038df480ff1f1c19f40678baa17446ad40078a4611ec20b82f910a617d4003405f8a2210f43cf86b31e210006040807f0c620004230815109f2017c02d8e8080bf01fc318808100020544279860708c202542ea85d100be17046fe85f11ab61b2c2918e05084237c202fc0810002118402f85bf0072019a042c05b0b7d017e03f8631010200040a884f30c0e118402d86cb0d8e3a1473e83b1084239ba000c08509a61b2c04284d300fe017c04080951b4a000427c8dcf0be217446e9842d028a3142000c4d30ba200046e785f10a2231b40a2c0391b6500062eb85d30baa174422f81f710e621e43e3887f11522344221844110ee16ac00085ff1b961dfc20781451b8107de22f863107f5020604a808100be021403f8dc51bea08bc76784c703ee3bb42f886cb1de210b42ea85d10dc2229c69c422f8102131c03f805f010a371404a8df503ee3bb42e885f10d963bc42108d2318a202340088ae483ef173c43987c703ee0cfc76741f784ae13e42e78873115221dc774877f028b37bc78b40958102017c042807f0ba617440fb8267012a051427f83271d9e08bc77685cf08d20922117c581023617c4148822f036e0a6401c8e728533174c2e88c7518da25345bd4291934a120c2f885d10f3600449418e7327e200e402d864d0b0d051603f808500be0204133862b028a025204bc5d30ba2118c800409584ce07dc6e28095104222342248db10d2636cc01c812d1e26229204ac4ff064e37042e985d50ba222bc3ff8dcb0d8e36cc01c805b012a117c6e7856500a6195c29780970829099e0fb806909fe099c147c6cb1de10926124887884cf18c40a842498372196a0fbc4d3098e18c40a2c4ff02a104ae3658e048103017c042807f0102134c348812b0b4e05143bf82570b4a07dc27982490982158c21e86b708a107de193849103ee21e48f441458d2205142d286ab1bde18fc2af8249064e12442df81f710421562124c4ff09e6170470584c083ef22bc43b8248828b174c2e885cf08d213e412b887d10f21e0441288d1014a16b40dc85c128ee157c2ac85be82571a4413386910efe095c2d2878f03ed020602f808500fe1b2c0a28081285204aa12bc5d30ba2173c23484f9193504ae7428e6f08420c9c37084ed09f239f40958e8081031a443558db300221b2c742842d0101051602f80390ba230dc008805f0072175c2ea84b50bea2acc6268c630aae20348988057165104b605180390bae17542e886ab0e2e02543b7809f18c6025e25a8c70812b175c2e985d118ca12d463a40698d96374a033c06922861f8c04a405f812e021403f8067025a)) (q (ReplayFast.packedGroup 6 0x2763e98060808b00042e985d523d221cc89588a90996051407a8de913b20d4c1af8044812f4e3c00140958c5a0fe443a87c910e622a42e985d50546044c73e84c90c0219c2042c017004e0434954809d015100ee211803a80ff06a49fb403b810a00ec03f8e2b1cfa18d405c407f8076021473e807f012a3ba400180010c821a44185812c812b091401d80851cfa000c000830b00b617ac22f8f08810b021405f80010a0a1b7400187130ea61d3c75a8095110a1f8404b93c727720594702802726e1025e0018285242e0662042c0bf0002141436e86630c5a192412887c711de1c4c04287350ea619cc0cc8e071c31021600180010e26485c39a82850ce501fe000863d000200ec260850500fe503c2d3407f867e1f1c4778423000200ec26085050dba19249ec800105460aac2af83630b15019e02e8268808b3f8c6ef403b80ce13bc27a84ed097e011401d8144808b0ff40018423067e1f1c477804500fe37a4700824b010a00a46ed82a303f902162e085f108460ff40018085014a03ac04b89a481d7174c2e88d3e814b17042f880ea812f07940ed8119044201dc0af40858b8217c40f8407f800600042eb85d30baa009c03481071d2e092c88c810b1d6e0294994934f0e8635d2034c0030002163c19b85a4808b000c022802700d2041c0f08a470b1d01a60008f151d2e18e443440458002174c2e885c11c0a37a470080450c721d3c12585f1134a1e3417981f11a7e079404f406780ce01fc43940678ba6175401d84c90bfa108c1fc403b9156220419f4003810a00ec2f88111012e021403485d30ba204c4234800300ce06e42d688d110f2084403d86cb1db9019e042809700ce01ec6f8400380d211a4033808502a204ac03484690bae174c2ea85d1037216b446688d311a21f1c3fb8879291a17e42078003024d04c60338e010222025c0428001026238bc0ac83631e123a7c4558881067e01ec76c41598222025c0428eb102b23c5421691e9037a11c476c8c5f1c95056600081311c5e19043a789a913a904c631a815902620954758415980ce38040888097010a206c3e388a9067e3a7c76c819d1e1104c6000875302623c5431c8fe91d02067c7254131833601a2088c13109f613d478481591db2044478a8421080e2214412806902f238bc0cdc5591d0105e609884fb09ea3c24000803b06c64622088c13109f613d47848111000104c603380691c0211a42778dfd02b237c40a881311c09056604b800701090546316842122a904c600080671c0213bc6fe81118dba13b48bd409782220764033808500d2174c2e880971dda37d40dc84fb0b5a234443c8211051d025e08881d9010a01a48a1888d11a204c4365806902a218b40338f15012e3812098c069022207648a1887f10e6019c276813102b23b7c7024159810a07dc000413189da04440ec803b010a00042e984fb09ea3c240ac8f15008a04c48df8e3f0a7a1bc45d641598222076476f41318dba011465b876f12c214940ac411183ce00ea06fc4f51d3d00ee06f803b01d700043ca82dc81bf00ec04280690ba2044406f8baf01d62e92088c08500d200442e88af315ca03ae234842d0d963c5206fc0690116016c07580690116037a075c1b91d01037e02d80671bc900ee033803b03de00042e985d10c7a1e5c06f86ab04e21a44950825681bf019c2d8803b80021e5444f80010c7a037c04285b703e20d6435b803b0e2e05e403a40df8dde0212033c08502221bbc075811101be019c0ec80010f2a51042e68249010a07c40f1801d0c7a08bc38c84110231019e03382490222037c04281d7026249744d7820f0bae17446a580010dba3c5c24a41318222174412480df03ae4a6468b80eb1aaa046c00086ed0f5607fc0fc87a51ad206d400080670dba03ac0eb81110ba2294c2eb8d4b021a481c12480df2542066c09887b316b6099c9108af300ae348a133c0010646019a0ebc1110ba2294c2eb8d4b0002019c36e80eb240e092406f80850aca099c2e6829103ae14c431e868b09290a462428391239904c649681310e85099e03382490ace04442e885d71a9603ac06f80850b72017c24288a30279019e07582490222037c08d80850002175c2e880671a96355413382910f1a15fc107831d15761252148c11b01be044412485d101d6355413385d71a96019c04280010b9a0c7408c42679136174468b80010dda1eac0ff81f90f4a514c2578d69036b06d45d742498222037c00085d30ba2092428a825783b23582124c5d30ba204446c58d3f07de3582088c0130002144c08841d980d211842348eec8223037c04280690222118423485f11dd9044608885d31a4217541248d1e8223037c04280010bae17540888257096e07646a34257810a044406f80010baa095c0ec8b5684af021408880570baa2bbc124c0df0002076609e85b90a761c42088c5d70ba635245ac84b700ae2bc206fc0010a260004348863d01be1b749038ef703b215bc00e868b013d037e042800101be092423e811103e21a4431e82570f2e1e2c46441f18baa17440f88d3884af0214173800084931ebc1734111896a021206fc0850be2021400085150ad6095c23f847d01be046c45182670d2209241f7811084cf000437685d303f21e942e88d6116b634442b484010722359a12bc0850dde079e2f88084836b) (q (ReplayFast.packedGroup 6 0xa1401c80a303da0adc366918907ce1d2433c8de1040e1a241468235235a0024140404380b60a14377823b2382465c6e386cb05a6001c00289b90f9609ec2c183ad11963aec0618043053a15b4195411f873e1fe2073c7270eae0044130861301ce267436f815c8233139c6579186822f047c59c4115823e2e3a089c2ab2175043e01581411f91041e3aa801681df017415c40eba12a3f144a090b681d3014c3b98538814f009c0538b7c81c33d0c06c900c81bf16142d08bef161103468c486ee8197128c0b880ca817f18c45bc40a98152004c58a40a980222a6402b8bd8814b06e47e240a1836609fa04bc01104c21a2a000c0010405025600083d8812700044094085a12a3f1419790a726fe367c9dc408191d603ba038c0390cb101a635c815d18de005a017c6910022098435386a30f3600bc05186b70d721ad4362913f12d646643d789d3139e11944ab8c4b15ba32544848d12805f1a8c35386910022098433a8741026e0d72003c01104c2001c01787010f160b2a024c50527d100be01780070c7a1d14022c6890d5500be16a8753000f0044003802f106a213436580ab0d8e4e3c02284cd010201242fa8547096a043c6398068809300bc377808100e2001c008802f009202a401386c70d9621349c78045099a1a3c3a680ab035220d436d911d237e08b42ed88d7121a0dec941800527e218a44d1820b092902060388007002200bc02480a9004e1b1c365884d271e02ac0d488350412020437780cd09061b6c1f288d704f62784002862918fa268a040c007002200bc024884d096a0b4c0674071800e00440e280aa80d31a3c4d293cd0dde14ec2fa91bf0a82058c10a8969128a1aaa024c011000e02ac0e28011000e00bc36386cb109a4e3c022807105ae3a3405581a900d200143148049010217d425a84191306043c4d140818dde0fd49f8822d088901a642680ab04fe01268df9282808b0bbc15f845d002d00be01780070022184c36687890d724e3c022838b0572213447e4045805e001c36680a312ae1ae46c28789271e184c8ac804500920d7c2c1404980224f3400280e10092099410b89e105e901260028bf2808b004401786cd000e028c4ab86b91b0a4e3c3099159279a1cd4022800501c22f4402482c317e20ed41dd89e1040a09942fb80a10d290126002801120ea41dc82082170449011601780070d9a1ae4008884d140900be36285d90022098433c86370ed6001e18683e1005e004413086a5061a1a9c3aa82b7000e456435a8957279a0124180402f861a00bc8e086ee805f0044365830d0d4e0c1418584b5100e011418692c70d8e12d400886a50d420984365891b0e82014c18686a7005d01160e984df000a1b6c1f2911d040a4fdc0b78478805f258c24a817f01d2462c483802f063e152a017c3190755001e00882610d4a0c3435386cd22b21ad49e680490022098435282010d9e45649e686cd0d6a016c185873500724d240d28007220e40cc88281332156438c49f8766800f222c22f90f5215640aa001c1d1005d00060018007000200ee3298066800f000c01d86cb0921000e04b803b000e387c76e8491000610b403480811be2009c0838ed9069a0112040c0970076001c70f8edd014a3b540408ed909f61fba040c0010a0a1b74034807f8ea64f2a034c03b000e3b742488003000201a476c850f020e03aa034c03b000e3a8c76e842d012e387c0348df109f62302034c03b000e01a476e842d012e387c15180030022322c22f8ecf00ee0212034c03b000e3b7421680971c3e011676a84ef0129001e04b8045000e157c2d3858b00d201fc08b84c080ff000419180810b8203d427d915c80d3001c2d3842d012e157c31780450b16024c3568003000201a426083230102170407a816d13ce390c068807e80d302942e08069189234b40a24007800e011404b80010bae05cc06f81131e2a3ad47868199128213bc7028513017e3bc423d8c5f0576303205fc0031d6a250470280270002184474d80bf0bc23ada089c0df02e6001c02280970006175c21682a3022a044c78480a51c02009c0d782bf1d021c241438e4a822710b4089811789de1fba089c1131d59045623d8c5f05762fd2089cee908be136473e40df82e6001c04b80030002175c2e985d51c6638ac717842d014a13bc6ed80270a2634a451c8d311a66104c23d83de800f011404b85d5000e38cc70c8523079a10b415580de800f025c0228115000e17540b98523079a044c78a4115879a0f0a003c045012e17540038eb50a460f34089c42d01bf0aec5fc40078002001c040c50504e5001e086811718920204410842d10c6381474d83cd000e05b41448e4e8103351464584fb08be0202003c17300021b74282852304e6001c2718015022a4974255841a808b025c00080450abe169c3a982a3085a037c2e080a509821b742828d4509f64f2c2d240df808a169c21680970abe000c000817d064602540d684c109de1692022c0010bae17543a9817312b6011478a8e0509f6037c78685050a4609cc6b6854f022a120c0bf40df812e38cc00180df115e21e44d6845f025e3bc2022c00112b605cc3a981190226029470084ef0089044e21680971bfa38ac78484fb022639f208cc0010a0a148c088c0130a9d03ae6f880a5045e3b5205cc0112825029627a911b23d1) (ReplayFast.packedGroup 6 0x194c08380c6817f0b8416d862280ef00d485e80771f8a42dc279800121762014a3b83e0811f42f431890b908ca244c3e780be80ef00d40758035217a42dc27b8001217500d685b807701ae00d40478e6728ee032c0809268806b035c84a90b720161b2401a874f0c724c448488c491036214445083550256413a06bc077216e256c047c4f51f8901de03b8285011e035412e812b102d03564ad8fc50c82485c0a2814a811f01dc84a86c902260a4c3a7904f011e1b7c9c4408f850a190412d811e80ef023c7e2895b013a1d3c03b900b1cce032e4c78710813b42ec0008034811f42dc07e8081212a05b409287f10fb2023c8dd90ba811f00ec031408180ee402c00090bb05662f7a03bc24d1a8a0304032c03b0eb901868058fc5217207ac07f846504ca06eca0190a0806b1ab48058635212a255c15f8081006a01847b480f30592023c167917880c300d4356806112ae02048058635004e0194401817500ee25dc132406583be47ca01ac6ad12ae020401a8037209e019485340819916402a032c2bf2242137c32f804700c20204032801102f6055447d80190d221bdc47482d1289102062328265004e4f340d7880680cb018492381e323e5018635681211f8900a61e680168003091433191e910e620cc0008fc5005600a4848810b00c242540898471209e086485e8e6724d2190436f91191d6e0b8406a81dd038209d40408397029e41d40328685058d018601591e910fa1f842168663031a413c0028159006a0d4c03092ff02ca04fc2ad938f0a222492014c0011f8a00a4015842d199a027485e86d3041a050428890b8813b256c84a402980023f142168663022633340ae85132179000608d80292122000407d91bb212900a68f4887d0fc21fdc216866300524254089816d013900a601491e910e622a43e3842d0cc642f409d90a7065e00dc9bf912f019642dc3ff86d113f203f423688a9098a100c032843f08b242b2065c663230e1ff41a9904f000a230a014c641047a040a000cfc523d221cc454866312ae035c7e2909101f647a443c88f510fa1fdc43988510cc6255c73b80290da6032c3ea88b7249a087c2c0822b0e72059c10e8000827747a443e87e110e622a489583750cc60cec41e813b209e001485b823f02b200d428e80fd0ffe1fb44b387c500c202cc1118190805342e43768fc5212218843698029028208aa09dd187107a0d4c7f1904e81af42f406b850f0207040c8508307028a0542081d0b903764e3c0a540d7a17a0d8c85b87530c5a040c36788290a324e1c1b190b72172035c0b282f70376051418390a081af1d4c9a4854c80df148c08684e50ace12e41909091217a198c84a806f209e035c3a188a3106204ec3c485b30a9900c60188355209d057639d81c282b3209c8f44151829642f408d90b9077e056485081ef0f0208cc13582b3217618ac4e088ff212242dc1c191868297052c0a8815988ca371c30482850566413c85d89571abd05460a5811b03de11945c8414b86c642dc3a9850f239a46fc27a8b94828b3da408d80a5036e42e4a0890a082871d74075874f0c72054485b40eb8c6e42dc85e8631028a03ac0a5875c81d742f485b8631028a03ac0a18151a01613d46a28285245a09720a1c0fd028618ec1598839242e1d748538f6913da00dc439887d04821fdc83a945505f64282075d0b709ea03f408d909501d609bc805875d0c76052e32980c6828b1cd43aa82fd212904868058c49104602f685d90950fbe402c08d82bf01d6255c060816d0fce22c470490a7209e148c11480bc80670dd4019809380ba0afa031c75d278e429a019c285028a413c15790bb02da424407d811b12ae18b48dd88b709ea13b470490bd216e1b7401883530066429c4858735279500ce06b8523274a4f2489c4031a12203ec8dd84ed023638240b688b7217a13d485b86dd0f32428473b803102421fc4430837e806305b40d881ab036e00c43ee886306fd00c60308063006200cc049414586ea098c02e82bc8233140c08c41418f02428418492ca826318dc063412f972240e45bd40b9805202e2096c161253d04ae32a8066823f1954123814b0b3502960528f68822f185430680c6822b176414580c681b710bc06d40e786124b2c0e4867e81bf18dc57e40c780ba1a0a03cc29d0c5e0622021c13d005900be008801313b5001e0178005048e010c14286b701ce1a94350874100f21fe4890811f000e031c074407981ce00bc1c38cf506122c72003c0e7005e010c0028285000e0bfc4039124800f00bc002865f000e1d4c162400780861adc142802f0d9a001407386a1023e031c12386a50e82014c3bd87f912ca001c1778079137244941ee93de80f3010c35b802f01ce1a8400282470d4a1d040298285023e1fe42b486a71d76001c7bc8011100e0bfc14d82a900f2037c81d40e7808600bc35b86cd000a091c14280e70c2a06cc32f92830d621d8c3b7811e81cf00bc002828501ce0e1c0c082eb04f9039e0178285124e2c72017c6cb01ce082402182850eaa0f8433e88710d2200bc3a48235289a005c40382ec81cf1d541f340cb8da62172061c115022e2c3a021c043050a030c35286a101961ae4362800518de0e1c07340cb8d4a004413086a10e821a9c75d86cd056e014c3a786790e7a08d48c4877303e6032a061c0110086)))) (q (q (ReplayFast.packedGroup 6 0x86024817d0082001c02a8d5100be003c353802b0572098c142802700163aec09b80210d4a1a8449c813d092e1bbc03088b900560a5401c802716da11ac129881f10960364118406180b60a5415c807d0cbe4a7c814848304b2135413c81f305720a1416f832b00fa0c44078405f80ba001a02ac007071e0122003c00700930104015800907c20f9c00b830304121d1a003c013072a1d540208013072a001c75d813d00b61a9c013800b137601ac2a08bd908f24d3c2fd8043885a1dda020c01313bd00ee67a8c7307260e9c2544037847652ac2fb403588fa03a2019c6b90d6a1adc11b88448063125c8d284a28053145c29280e6804b2ccc02140218d4e073200fc039185500564b98c308003005402e8001003e0152000c01f004a000401080330061007e00080250042140c02f801f005200cc01a803a8067140c29194790ace3c5c30b93f126ee010445183768053009401085030002007c85e805f212a005473b90a700520abc82780b502324242014d0a7004a00842818001003e42f4318805f212a043400a828521760cbc39d81850bca242c28c8165097227c400c40018052009401085031f8a005400090950066139c29190a70a3205b414280630eba1f5c04287c7055e45f48274029804a00842818fc5002a000484a803309ce148c853803702da402c3ae87928003005402e8fc5000200a485e8049018100a627f80c08003005401282b306c642ec85e84ff000100860148021002a382403b4029802a024c0128029217a14140108015050a3824040402980423f1485c84fd002a01740604021a17200a4010405f80560d3200fc10d003d00860128507021a00c401d84f9004100c600a802505720f3402a402980ba0052010d0bd003f1b740874015803e00942768029002a008485e84ff1f8a13e485c86c500bd00863a780670122063a00ac0250062007c2768029002a0084086815b1f8a018408b8e0909fe42f434686bc8063009400f84ed00620434088806180521d3c0324031803e13b401284e70052480c3728b050bb21d5403440158ca6148c9bb8415002a480c3728b050d6e1762014c01f00523f140188061009342ec8058fc509da0094a1c88230dba02f403f8e088063007c27680250092148c273909100523f1485d806506c6255c84a83cd022600c2024c0292176009402a806506c60124155909480cb3f1400f806189fe42f2024c02900aa42ec8538427004a0d8c32080850a324d9402440298052205c04c4055a176402ca1c881d0f9218bc40b8aa3214d00a6012802b069a49a400f9095005200d685e802b048a42ec276802512ae13e403790b8805349a485e90bb0c5600ac012801f09da429c0c2851902d6481a00fc03b003e3f1401a925b004a0154014875c80ab402c3648d44806b007c7e280250a0e1d443aa90bd006a1d740be813d237e42ca01acb051e2d007e00f816d212a00ec3aa8035008f194c0984035803e05b484a803b02ca046c0128047006a18ec90b875d0a0603cc02a4047803e05b484a803b20161d740478d44807742ec00080c0803f00ec0608061004a007c3f9803b024a03ec84886e9049603d402386530a46189c275876d0896069a030c03b0c6e0302023d00b004a1d746a2918704ba0d7c364403b804a00ec28286dd06c61904389874f013900ee0128001217600ec85e806110e61f1c00090bb0c7600943ae90a7116e424402384e7169e146429f917d245a413a023c11b000242ec31d90bd003e1fcc47a80250a0642e405280f9006a42544ea87350a8a15040948325083a2d440dd8618806b1cb4023401f806a21e4805801f00ca42f2048c1c71c6101968f4933300ca42ea00fd00b10f2208401284cf04ba007c1e6875c806b21e401a90bd00c30094000801f21761d7401dc3cd1072005a01ac641004a0d8c04e874f13a9009601284ed006a42f401d8641000242ec3a7806101222752052cfc50246485c0524091804a13b401d80778002017485d4061804a13b401a90bd0076000485d82b301a900ee0128035217a144c28784ed216e402c31a803b102e018201dc025006a42f42898fc50076050a01ac077006a009427680c1201627a484a8c49011f024412e4077a16e1b44376802509da000485d80eb1f8a144437684ed28ee42849c7808e808f42e47e280a502a100d601a882310f61bb401284ed000218c41fd90bb01d63f14288882b0616119201ac82111ea208c43d86ed004a13b485b900b0c6600d407583fb1f8a144485c846504ca13c41f990a0806b009427691e92175009685b8035217a1b4403b900b0c6600947e280fd09ee011c40d8823104222a43fa88f50396049c4be8555035216543bf85cb2171011e0128fc500ee402c01a90bd099e03ac40b402580ee402c01290bb2872009485d8035217a42dc411887b0299009603b900b006a42f485b84f3004a42440828047209e0974497941510360d54454909526e61d549e74047a16e00d485e8077004a42442798105201602443648d45282a1d741a9805d2241009685b8035217a13cc03b80bf0caa00940238157050a1b243aa817d0f69011e12580190c6e1a4431386e30dce034a012c10b2016009c41d86c91a8a1d740238f5f004a017495586c3224d02fe85e84f3017e009c41d8016817f0974805863702ae006405f8dd50eba) (q (ReplayFast.packedGroup 6 0x17400c838f004a1adc3668497002200241c6813d09da225c003855b014e046c35382851592335c0568035078a05dc00e82ff1a8a038201acb8f19a64d6c44a402d80ee01740078019071e009435b86cd092e0024003838d027204f41c186a7006a00b445e92f4806b2264288807b09b605c4336402d805a0f740088261001e01dc1c78019004a1adc02e86cd0012001c1c68139021a0424136855b014e1a9435086a7199200d403e902905fe21ac1d9935a806b24542a8402d80ee01740078019071e009435b86cd092e00241c68383000e1cdc1f284830612226445e80ee804b1bbc0a982b1000100660078009000e01dc02e80111ef20e34169823b00f100260168019004a15041698008804b006403b838f0069006603b801900920ac200cc00f005a01dc02e861309da1a843538957006e0c2c15682ff0612332400c846511d20ee49ad8025042500de007802d000201dc02e895709da0b84008828501de23cc01d882d006e036a01dc01100ee2afc04240378002119c4164009801e00d400882610d8e00248e0830900ee00b42f889710e3606cc0774009806a17d401685350be201dc02e8f79001e1a9c36381cd00221ec4004875b0a2e15cc01e40098f6200d42f886c7005a003c03b805d00120ab44b8809a801300240778076801300d42fa800f00120c341f24009806a17c400786a70d8e0734016851700ee098c0768759006a17d401685350be201747bc8015001e1a9c36381cd092e1a840088261050a0dd425f843d007a0a5438d88430ef609dc02881f5199e0cac8f387770012262c235803701e21ce418a8361011610cc5c54037959a2af4568814914fd00d600786ef002a1a9c36381cd005a1a84352801104c201dc02e80bb0aa2014c01a871b006e104402a8517230e4c8c3be83c5007610941f2405580ea172201ac0530dce01544b8402d801e00d402b8049002a1a9c173807700ba3bfc441802d0a9e148c03f402d818642cc016405780ee0e3459f8011199a015c567403580ee0174008803500921b3415886b700ce0002024c38f00ed00d603b838f002a003c35386a50022098403b805d010208041588b0108ee01b42e54015871a01da007c073001e00d403b8383002a1b1c1c781cd071a18fca3a92831bde1bbc35586890e661a2402489810a4a07942e4400f80ee03bc131803507060054008838f071a02ac24b805d13be22e40078438802b01dc8e083d5006a1b1c1698011071e07341c68383015601bc01c801f002a022431f86ab0a6a021a044c05d002201f4007846a80df004401a807700ba37bc1c18f7923820f5449d80ab00de21bc664406f80ee017494182d31ef2226420c894300f900d603b806f071e04dc15886b7006902161c1808480df01dc09b80a300ba255c35a8d4f0d12498c008838f0706470411d806f05ca03ba037c33127f601ba042c137023a29aa040c6a70e2101fe5e384ff12bd00de30b8277006d01ce008807f04c201dc1c6838f23821e6c3c8934900e61b1c34f86a3013e153a03fc077071e0e34039855280f3225c39b826d019d01de0098011221d01be0c580ec80b3347402c8d03002203dc5764059980a347402c801115d900ce3af8e3c800b1b3435c80a90c26004400284df0d9a3aec0508033157e3734664801905520392012c0ef0612171200ac01500490106216804080d30694366406792ae097a007c12f221a003a032cf2509fe3dba031c1df03aa0f92030c05d066900de30d803680bf0c2c05c40558c2e07ca01ec43d0079012630e8436808300e42c6403b932e06fa00ec01d018900de30587cc8057091c0cb402789ae3d82010c01104c20e4448d400f81122b2a005c7c103f500267af8bc6800f3aec01086a10d4e1a9401592eb000e009c00580090a22003c29a90851ef2512420b91e712f5003e2888507026a13b40038027001e002c2a880bb006e1adc01d81310d96194c243403b88da00ec66491e708ca02b4814850a807719b44ab889902e240a4208857680570084003802b004e1a9c0be87551d76491c97585410076164c336403b871e2f644cc880f08d2332201bc0070dde00d60a98000806324a45b74021802e462401a8021006e1b142ec8637000e003c00580090caa3fcc008877304861b2c2fd93750062000201ac02b1c7a0afc01a80070016255c44c9029004e10b465e8bda806b00ac71e8992800f00ec00380410092016c36583851d7604f400883830056009c005800900d600d425a82d30a6a105ca24803f0eee2db4235829d093d00d601d80411d7601ac4dd800f0d42001c352872f00b6012436386cb070a04f41c383830056009c00586ef0aa224042088035129e1ddc19583330af9012601d80070082003c00486a500920e1c1c28ebb027a015436281cf1201015636682010d6e0682024c03b00823aec0359348807700ac01d8b1d0082263c701802100920f141f04049a31211e201dc021000e1b1401d80378c6e2752010c02b0125001e010918900aa01240108007050a010401c802b004e002c00480110476470475d9219006e0f1409e89b70d960c0c0d186c701de3de402d82950eea0a0c4c680cf2892190c3ac91c70b5e14d43bb832b0aba01e412980f10306207c40e884b0f9208c433880b3178e11ac4c5873901ba022c18a8b0d012a2e2a024cd03000d) (ReplayFast.packedGroup 5 0x6600180d0801f000c00e8003001e017415e801900061d7c00c863f253e14a400f804480330064007c6b7001e000c31b8115008e1a3c11a80312242005a007c003001e137c00b400f9ef21adc00f801104c2000c0b4823901924bd4349852b0a461044890836f22b201ec0298243030e0ebc352863f0c7a1d2c1d2802f009e38f42bc80ed001e064c0158b82803f004413080030d46007c35b893d002d007e001801d9ebe005a00ac011002a00fc0018015005e0f840a383e6802b00e46158015267e086c1c781c5182e01744df810104c21c843ab86ed077a016c0568cd310ce335a00ac2611aa2000c1f38207002a007c00186a10d4a0b8c2cc8370802b017400183e10562125c6818003231200e46158309194222e2002c01500061d7c00a80050033000c049401580020c6c000805d005d003e0018026801b1a64365800d062e213a006c2cd00720034007809307c24624900830918a20ad45bd859f1ef500361be8699059a00bc365801718be1d7c006400f86fa1a446bd9182801b00342348f371ec23dd40998f7c801b426480c90cd0266435a004ce3d057e02a2003d1890007001c00c8003002a1a4c88f82d8800700240018019001a005403b8c2b00ba01f444c4003809203b400391bf003237bc941800f0012003403b805d00220a14001806300e2010472480248007002400391bf003237bc00880770006007441a942d01dd00760018007237e00646f79283001e0024006801500ee0174008828500e202dc27f8025003a020a012c3510c89007648280ee8007001c8df801925060024006807700ba0074020805d223a03bc44c8957025a000a00ec04901da001c8df80191bde4a0c007800900ee00340d48011050a27441a183511c92019483c901113c20ba42f6400d803200b403b4009800e46fc00c8def25060044130863f28ea4e3c89486ab0ed6025c007800d0d22007402981ef254200a4274851b0011007603b838f00ee00640038015237e4a0c008863f1bde025c9c7801d092e16042ef912900ba00947bc802d0d561a440f4800f055a0a1488e864d01621e8444c8c2b19a6332466b833d197a1f0481e862b01c6211a016c01100720e346104025934a007600c8007237e37bc31f80970039005600a80110f5a009200ac077002a0e3c03b8807019a01747bc8019000e447411683c7032a013446383ca804b047403b401d826e01da00ccebb000d003e0088261261a0ca4a03400980b20ce46184007801201ac0078009000e00640088077071a04e4086801d005a012c02e838f004a1adc366826104da029c35286a10aa224548148042803b003c016804b00ee))) (q (ReplayFast.packedGroup 3 0x2fcc5fe808d044e16741a5800a80130b8400e80090002001400a86cb08da003c001909b212627943169437200a1f1c02f887307ee0fe4006836b00360d9200ec6a505c2001400a86cb001e000c004909b212627948d990048013004c34340058002003c001800500c2005a000c009001e000c000801900ba007415f80df271e11ac00f8023007226941648b7b004a06e495a895e804b10b4420401d801e006402e8dcc803300bc00f4001803200540004009803a009400a800100061b2c00440279c7a02a2012c01d0006024c00780250d96008c71d80a8804b000c04986c90151007e007824f00010076184800307c1) (q (ReplayFast.packedGroup 2 0xf82004c00100061adc007800907da1252004c0090006002c3af809280170024348800301be1aaa004c0050d96000c013800900061d7c00c40098d22000400284b50d961adc008800300161a94004802105de1d643768033153e30045f98bfd044e1674057400b8d2210c400186ab0c7e38f45e08a9f1802) (ReplayFast.packedGroup 1 0x424b800f0006001400b80612312054a002c001092e001c034400180260004002800900220984001869f0d4612d435b80bb0cea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36182 : (runProg 6 (evenMask 217) (s36182,get4 s36182 0) p36182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h4 h26 h34 h68 h88 h90 h96 h100 h102 h108 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36182 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,Z7201,(R u1 Z8 1)⟩,⟨(R u15 Z737 15),(R (R Z4390 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1771,(R Z5276 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2515 49),Z6155,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3644,Z7454,(R u65 Z239 65)⟩,⟨Z967,(R Z4741 u100 100),Z967,Z967⟩,⟨Z2009,(R (R (R Z5421 u26 26) u90 90) u100 100),Z2009,Z2009⟩,⟨(R u120 Z2691 120),(R Z6387 u88 88),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3854,Z7819,(R u1 Z423 1)⟩,⟨Z1110,Z4890,Z1110,Z1110⟩,⟨(R Z2159 u44 44),(R (R Z5577 u26 26) u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2992,Z6643,Z2992,Z2992⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4136 u26 26) u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1418 u26 26),Z5084,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2348,Z5831,Z2348,Z2348⟩,⟨Z3196,Z6985,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7241,(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4448,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u34 Z1821 34),Z5320,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2536 113),Z6200,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z285,Z3690,(R Z7515 u88 88),Z285⟩,⟨Z985,(R Z4775 u102 102),Z985,Z985⟩,⟨Z2037,(R Z5477 u102 102),Z2037,Z2037⟩,⟨(R u120 (R u118 Z2783 118) 120),Z6448,(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩⟩,⟨⟨(R (R Z480 u2 2) u26 26),Z3883,(R (R Z480 u2 2) u26 26),(R (R Z480 u2 2) u26 26)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4935,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2214 u44 44),(R (R Z5756 u100 100) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),Z6884,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4214 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R (R Z5148 u100 100) u102 102),Z1470,Z1470⟩,⟨Z2364,Z5930,Z2364,Z2364⟩,⟨(R u63 Z3233 63),Z7019,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,(R Z7293 u88 88),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4574 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u33 33),Z5344,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2576 113),Z6248,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3722,(R Z7556 u88 88),(R u79 Z334 79)⟩,⟨Z1023,Z4805,Z1023,Z1023⟩,⟨Z2084,(R (R Z5527 u26 26) u90 90),Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6507,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4016 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1260 u26 26),(R (R Z4973 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2280 108),(R Z5782 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3096 u44 44),Z6911,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z693,(R Z4274 u100 100),Z693,Z693⟩,⟨Z1510,(R Z5198 u100 100),Z1510,Z1510⟩,⟨Z2393,Z6067,Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R Z7083 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3582,Z7370,(R u4 (R Z165 u2 2) 4)⟩,⟨(R Z915 u90 90),Z4648,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u34 Z1931 34),Z5390,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2645,Z6327,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z372 4),Z3763,Z7769,(R u4 Z372 4)⟩,⟨Z1076,(R Z4861 u100 100),Z1076,Z1076⟩,⟨Z2128,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6599,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1370,Z5030,Z1370,Z1370⟩,⟨Z2319,(R Z5807 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z6947 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,Z4320,Z715,Z715⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R Z5229 u26 26) u90 90),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3359,Z7162,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R Z7206 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R Z4400 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u33 33),(R Z5281 u102 102),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6165,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩⟩,⟨⟨Z261,Z3663,Z7473,Z261⟩,⟨Z972,Z4753,Z972,Z972⟩,⟨Z2016,(R (R Z5425 u26 26) u90 90),Z2016,Z2016⟩,⟨(R u49 Z2717 49),(R Z6399 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,Z7831,(R u65 Z437 65)⟩,⟨(R u118 Z1120 118),Z4900,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2168,(R (R Z5583 u26 26) u90 90),Z2168,Z2168⟩,⟨Z3005,Z6659,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z621 15),Z4164,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1428,(R Z5093 u102 102),Z1428,Z1428⟩,⟨Z2352,Z5839,Z2352,Z2352⟩,⟨(R Z3203 u54 54),Z6991,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z7262,(R u65 Z67 65)⟩,⟨(R u79 Z785 79),Z4484,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u34 Z1830 34),(R (R Z5328 u26 26) u90 90),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2541,Z6208,Z2541,Z2541⟩⟩,⟨⟨(R Z296 u102 102),Z3697,(R Z7535 u88 88),(R Z296 u102 102)⟩,⟨(R u4 Z989 4),Z4783,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2045,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2045,Z2045⟩,⟨(R u118 Z2797 118),Z6464,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R (R Z485 u2 2) u26 26),(R Z3934 u100 100),(R (R Z485 u2 2) u26 26),(R (R Z485 u2 2) u26 26)⟩,⟨Z1183,Z4944,Z1183,Z1183⟩,⟨(R u108 Z2223 108),(R Z5761 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3056 127),Z6893,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,Z4228,Z671,Z671⟩,⟨Z1481,(R Z5158 u102 102),Z1481,Z1481⟩,⟨Z2368,Z6035,Z2368,Z2368⟩,⟨(R u63 Z3238 63),Z7031,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3546,(R Z7309 u88 88),(R Z139 u68 68)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4594 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1897 u33 33),Z5359,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2597 49),Z6272,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3737,Z7614,(R u79 Z343 79)⟩,⟨Z1051,(R (R (R Z4816 u26 26) u90 90) u100 100),Z1051,Z1051⟩,⟨(R Z2104 u33 33),(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u120 Z2891 120),Z6520,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u15 Z519 15),Z4028,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1280,(R (R Z4978 u26 26) u90 90),Z1280,Z1280⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5791 u102 102),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3105 108),Z6917,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z697,Z4284,Z697,Z697⟩,⟨(R u96 Z1530 96),Z5202,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2398 u102 102),Z6075,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3320,(R Z7091 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3593,Z7382,(R u1 Z201 1)⟩,⟨Z939,Z4672,Z939,Z939⟩,⟨(R u34 Z1942 34),Z5395,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2657,Z6347,Z2657,Z2657⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3771,Z7783,(R (R Z400 u68 68) u88 88)⟩,⟨Z1081,(R Z4867 u100 100),Z1081,Z1081⟩,⟨Z2134,(R (R Z5560 u26 26) u90 90),Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6607,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u4 Z573 4),Z4092,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1382,Z5042,Z1382,Z1382⟩,⟨Z2329,(R Z5813 u102 102),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6952 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z719,Z4340,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5234 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u44 44),Z6119,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3376,Z7173,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7214 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R (R Z4413 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z5291,Z1808,Z1808⟩,⟨(R u113 Z2528 113),Z6176,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z268 u2 2),Z3672,(R Z7494 u88 88),(R Z268 u2 2)⟩,⟨Z977,Z4764,Z977,Z977⟩,⟨Z2027,(R (R Z5430 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6423,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1129,(R Z4912 u102 102),Z1129,Z1129⟩,⟨(R u108 Z2175 108),(R Z5621 u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3014 u90 90),Z6671,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z633 15),Z4188,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u96 Z1439 96),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2356,Z5856,Z2356,Z2356⟩,⟨(R u118 Z3212 118),Z7008,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3506,Z7271,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u79 Z789 79),Z4512,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,(R (R Z5333 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6220,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨Z300,Z3704,(R Z7542 u88 88),Z300⟩,⟨Z1005,(R Z4790 u102 102),Z1005,Z1005⟩,⟨(R Z2053 u56 56),(R (R Z5516 u26 26) u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 Z2826 63),Z6479,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z496,Z3988,Z496,Z496⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z4952 u26 26) u90 90),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2230,(R Z5768 u100 100),Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z6901,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z683,Z4252,Z683,Z683⟩,⟨Z1492,(R Z5164 u102 102),Z1492,Z1492⟩,⟨Z2377,Z6043,Z2377,Z2377⟩,⟨(R u127 Z3253 127),Z7050,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3553,(R Z7314 u88 88),(R u4 Z150 4)⟩,⟨(R (R Z885 u2 2) u26 26),(R Z4604 u102 102),(R (R Z885 u2 2) u26 26),(R (R Z885 u2 2) u26 26)⟩,⟨(R Z1918 u102 102),(R Z5378 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2622 113),Z6284,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z353,Z3746,Z7663,Z353⟩,⟨Z1058,(R (R Z4820 u26 26) u90 90),Z1058,Z1058⟩,⟨(R Z2109 u33 33),(R (R (R Z5546 u26 26) u90 90) u100 100),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2920 49),Z6572,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4048,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1286 u90 90),(R Z5017 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5796 u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3112,Z6929,Z3112,Z3112⟩⟩,⟨⟨Z705,Z4296,Z705,Z705⟩,⟨(R u96 Z1541 96),(R Z5212 u100 100),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6088,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,Z7138,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3620,(R Z7400 u88 88),(R u65 Z221 65)⟩,⟨Z949,Z4680,Z949,Z949⟩,⟨Z1989,Z5404,Z1989,Z1989⟩,⟨(R Z2670 u56 56),(R Z6368 u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3794,Z7799,(R (R Z404 u68 68) u88 88)⟩,⟨Z1088,(R Z4871 u102 102),Z1088,Z1088⟩,⟨Z2142,(R (R Z5565 u26 26) u90 90),Z2142,Z2142⟩,⟨Z2976,Z6619,Z2976,Z2976⟩⟩,⟨⟨(R Z588 u44 44),Z4108,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1392 u95 95),(R (R Z5059 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,Z5819,Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6960,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z723,(R (R Z4370 u26 26) u90 90),Z723,Z723⟩,⟨(R u34 Z1724 34),(R Z5248 u100 100),(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨(R u108 Z2491 108),Z6135,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3413,Z7181,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7234,(R u65 Z27 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4420 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1814 u100 100),Z5309,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2532 113),Z6187,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z275,Z3684,(R Z7508 u88 88),Z275⟩,⟨Z981,(R (R Z4770 u26 26) u90 90),Z981,Z981⟩,⟨Z2031,(R Z5467 u100 100),Z2031,Z2031⟩,⟨(R u113 Z2743 113),Z6436,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨Z1155,(R Z4928 u102 102),Z1155,Z1155⟩,⟨Z2189,Z5694,Z2189,Z2189⟩,⟨Z3018,Z6699,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4198 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,(R (R Z5110 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2360,Z5882,Z2360,Z2360⟩,⟨Z3222,Z7013,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,Z7279,(R u1 Z100 1)⟩,⟨(R u79 Z793 79),(R Z4562 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1879,(R (R Z5338 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2569 113),Z6232,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3716,(R Z7548 u88 88),(R u15 Z318 15)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4797,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u120 Z2066 120),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6492,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z3996 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z4969 u26 26) u90 90) u100 100),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u108 Z2272 108),(R Z5775 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3082,Z6906,Z3082,Z3082⟩⟩,⟨⟨Z689,(R (R Z4260 u26 26) u90 90),Z689,Z689⟩,⟨(R Z1497 u95 95),Z5186,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2384,Z6052,Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7065,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3572,Z7336,(R u4 Z160 4)⟩,⟨(R Z911 u90 90),Z4624,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1923,(R Z5384 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2633 113),Z6315,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u4 Z365 4),Z3759,Z7706,(R u4 Z365 4)⟩,⟨Z1071,(R (R Z4825 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2115,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z6587,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4064,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1363,(R Z5024 u102 102),Z1363,Z1363⟩,⟨Z2302,(R Z5802 u102 102),Z2302,Z2302⟩,⟨Z3124,Z6937,Z3124,Z3124⟩⟩,⟨⟨Z711,Z4312,Z711,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6100,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,Z7146,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3637,(R Z7410 u88 88),(R u65 Z232 65)⟩,⟨Z960,Z4720,Z960,Z960⟩,⟨Z2003,Z5414,Z2003,Z2003⟩,⟨(R u120 Z2678 120),(R Z6375 u88 88),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3842,Z7807,(R u1 Z411 1)⟩,⟨(R Z1101 u54 54),Z4879,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u34 Z2153 34),(R (R Z5572 u26 26) u90 90),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2988 u26 26),Z6631,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z603,Z4130,Z603,Z603⟩,⟨Z1403,Z5073,Z1403,Z1403⟩,⟨Z2343,Z5826,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6975,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4381 u26 26) u90 90) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),(R Z5271 u100 100),(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,⟨(R u49 Z2509 49),Z6143,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,Z7191,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3449,(R Z7202 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R Z4392 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,(R Z5277 u102 102),Z1783,Z1783⟩,⟨(R u49 Z2517 49),Z6156,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z244,Z3649,Z7458,Z244⟩,⟨Z969,(R Z4742 u102 102),Z969,Z969⟩,⟨Z2010,(R (R (R Z5422 u26 26) u90 90) u102 102),Z2010,Z2010⟩,⟨(R Z2697 u100 100),(R Z6388 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z424 1),Z3858,Z7822,(R u1 Z424 1)⟩,⟨(R u118 Z1111 118),Z4892,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u108 Z2163 108),(R (R Z5579 u26 26) u90 90),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2994,Z6644,Z2994,Z2994⟩⟩,⟨⟨Z618,(R Z4152 u100 100),Z618,Z618⟩,⟨(R u96 Z1425 96),Z5087,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2349,Z5833,Z2349,Z2349⟩,⟨(R Z3198 u54 54),Z6986,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7242,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4452,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5323,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R u113 Z2537 113),Z6203,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z287,Z3691,(R Z7519 u88 88),Z287⟩,⟨(R u4 Z986 4),Z4776,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2039,Z5484,Z2039,Z2039⟩,⟨(R u120 (R u118 Z2790 118) 120),Z6459,(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩⟩,⟨⟨(R Z481 u2 2),Z3884,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4936,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2217 108),(R (R Z5757 u100 100) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3049 127),Z6886,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4216 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,(R Z5152 u100 100),Z1471,Z1471⟩,⟨Z2365,Z5942,Z2365,Z2365⟩,⟨(R u63 Z3234 63),Z7021,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,Z7296,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4576 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u33 33),Z5346,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2594,Z6252,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z335 79),Z3724,(R Z7561 u88 88),(R u79 Z335 79)⟩,⟨Z1025,Z4809,Z1025,Z1025⟩,⟨Z2095,(R (R Z5528 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6511,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z511 u90 90),Z4020,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1273,(R (R Z4974 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u108 Z2281 108),(R Z5785 u100 100),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3099,Z6913,Z3099,Z3099⟩⟩,⟨⟨Z694,(R Z4276 u100 100),Z694,Z694⟩,⟨Z1520,(R Z5199 u102 102),Z1520,Z1520⟩,⟨(R Z2395 u102 102),Z6068,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3270 63),(R Z7084 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u4 (R Z167 u2 2) 4),Z3585,Z7376,(R u4 (R Z167 u2 2) 4)⟩,⟨Z917,Z4656,Z917,Z917⟩,⟨Z1933,Z5391,Z1933,Z1933⟩,⟨Z2647,Z6335,Z2647,Z2647⟩⟩,⟨⟨Z377,Z3764,Z7778,Z377⟩,⟨Z1077,(R Z4863 u100 100),Z1077,Z1077⟩,⟨Z2130,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6600,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z562,(R Z4084 u100 100),Z562,Z562⟩,⟨Z1371,Z5031,Z1371,Z1371⟩,⟨Z2326,(R Z5809 u102 102),Z2326,Z2326⟩,⟨(R u63 Z3137 63),(R Z6948 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z716,Z4324,Z716,Z716⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5230 u26 26) u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2469,Z6112,Z2469,Z2469⟩,⟨Z3372,Z7167,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z7208 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R (R Z4404 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u33 33),(R Z5284 u102 102),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2525 113),Z6167,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z262,Z3665,Z7485,Z262⟩,⟨(R u4 Z973 4),(R (R Z4754 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2019,(R (R Z5426 u26 26) u90 90),Z2019,Z2019⟩,⟨(R u49 Z2719 49),(R Z6400 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z7839,(R u65 Z440 65)⟩,⟨(R u118 Z1121 118),Z4905,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2169,(R (R Z5586 u26 26) u90 90),Z2169,Z2169⟩,⟨Z3008,Z6660,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z622 15),Z4169,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1429,(R (R Z5102 u26 26) u90 90),Z1429,Z1429⟩,⟨Z2353,Z5843,Z2353,Z2353⟩,⟨(R u118 Z3208 118),Z7002,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z7265,(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4492,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u34 (R u4 Z1831 4) 34),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u34 (R u4 Z1831 4) 34),(R u34 (R u4 Z1831 4) 34)⟩,⟨(R u49 Z2543 49),Z6211,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3699,(R Z7536 u88 88),(R Z297 u102 102)⟩,⟨(R u4 Z990 4),(R (R Z4785 u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2048,(R (R Z5513 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6467,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z486,Z3976,Z486,Z486⟩,⟨Z1185,Z4947,Z1185,Z1185⟩,⟨(R u108 Z2224 108),(R Z5762 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3057 127),Z6894,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z677,Z4232,Z677,Z677⟩,⟨Z1482,(R Z5159 u102 102),Z1482,Z1482⟩,⟨Z2369,Z6036,Z2369,Z2369⟩,⟨(R u63 Z3239 63),Z7033,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3547,(R Z7311 u88 88),(R u4 Z146 4)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4596 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R (R Z5373 u100 100) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2598 49),Z6279,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3741,Z7653,(R u79 Z344 79)⟩,⟨Z1052,(R (R (R Z4817 u26 26) u90 90) u102 102),Z1052,Z1052⟩,⟨(R Z2105 u33 33),(R (R (R Z5543 u26 26) u90 90) u100 100),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u120 (R u118 Z2897 118) 120),Z6524,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R u15 Z524 15),Z4032,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1282 u90 90),(R Z4981 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z5792 u102 102),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3106,(R Z6918 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z702,Z4288,Z702,Z702⟩,⟨Z1534,Z5204,Z1534,Z1534⟩,⟨(R Z2399 u102 102),Z6079,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3321,(R Z7092 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3595,Z7385,(R u1 Z206 1)⟩,⟨Z940,Z4673,Z940,Z940⟩,⟨(R Z1948 u54 54),Z5396,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2667,(R Z6356 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z401 u68 68),Z3773,Z7791,(R Z401 u68 68)⟩,⟨Z1082,(R Z4868 u102 102),Z1082,Z1082⟩,⟨Z2135,(R (R Z5561 u26 26) u90 90),Z2135,Z2135⟩,⟨Z2961,Z6608,Z2961,Z2961⟩⟩,⟨⟨(R u4 Z576 4),Z4098,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R Z1388 u95 95),Z5050,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2330,(R Z5816 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z6955 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z720,Z4348,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5237 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2477 u44 44),Z6120,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3380,(R Z7174 u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7216,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R (R Z4414 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z5297,Z1809,Z1809⟩,⟨(R u113 Z2529 113),(R Z6179 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z269 u2 2),Z3680,(R Z7503 u88 88),(R Z269 u2 2)⟩,⟨(R u4 Z978 4),Z4767,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2028,(R Z5433 u100 100),Z2028,Z2028⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6424,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1130,Z4921,Z1130,Z1130⟩,⟨(R u108 Z2178 108),(R (R Z5663 u100 100) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3015 u90 90),Z6672,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4190,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1440,(R (R Z5107 u26 26) u90 90),Z1440,Z1440⟩,⟨Z2357,Z5858,Z2357,Z2357⟩,⟨Z3213,Z7009,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3517,Z7274,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4553 u100 100) u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1873,(R (R Z5334 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2550 49),Z6223,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R Z7543 u88 88),(R u15 Z308 15)⟩,⟨Z1011,Z4791,Z1011,Z1011⟩,⟨(R Z2055 u56 56),(R (R Z5517 u26 26) u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6480,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z498,Z3992,Z498,Z498⟩,⟨(R Z1205 u56 56),Z4965,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2241,(R Z5769 u100 100),Z2241,Z2241⟩,⟨Z3068,Z6902,Z3068,Z3068⟩⟩,⟨⟨Z684,Z4254,Z684,Z684⟩,⟨(R Z1494 u95 95),Z5166,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2378,(R Z6047 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z7052,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3559,(R Z7316 u88 88),(R u4 Z151 4)⟩,⟨(R Z887 u2 2),(R Z4606 u102 102),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R Z1919 u102 102),(R Z5380 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2623 113),Z6291,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u4 Z354 4),Z3749,Z7669,(R u4 Z354 4)⟩,⟨Z1063,(R (R Z4821 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2110,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z6575,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),Z4056,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1341,(R Z5021 u102 102),Z1341,Z1341⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5797 u102 102),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u108 Z3113 108),(R Z6932 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z707,Z4298,Z707,Z707⟩,⟨(R u96 Z1542 96),Z5218,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6091,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,Z7142,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3632,(R Z7402 u88 88),(R u65 Z225 65)⟩,⟨Z950,Z4696,Z950,Z950⟩,⟨Z1990,Z5407,Z1990,Z1990⟩,⟨Z2671,(R Z6371 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3799,Z7800,(R (R Z405 u68 68) u88 88)⟩,⟨Z1090,(R Z4872 u102 102),Z1090,Z1090⟩,⟨(R u34 Z2144 34),(R (R Z5568 u26 26) u90 90),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2977,Z6620,Z2977,Z2977⟩⟩,⟨⟨Z594,Z4120,Z594,Z594⟩,⟨(R Z1393 u95 95),(R Z5063 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2340,Z5821,Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4372 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z5268 u100 100) u102 102),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u108 Z2493 108),Z6136,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3417,Z7185,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,Z7235,(R u65 Z28 65)⟩,⟨Z758,(R Z4432 u100 100),Z758,Z758⟩,⟨(R Z1815 u100 100),(R (R Z5313 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2533 113),Z6188,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z276,Z3686,(R Z7509 u88 88),Z276⟩,⟨(R u4 Z982 4),Z4771,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2032,(R Z5469 u100 100),Z2032,Z2032⟩,⟨(R u113 Z2744 113),Z6439,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1167,Z4929,Z1167,Z1167⟩,⟨Z2204,(R (R Z5753 u100 100) u102 102),Z2204,Z2204⟩,⟨(R u63 Z3024 63),Z6700,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4200 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1456,(R (R Z5111 u26 26) u90 90),Z1456,Z1456⟩,⟨Z2361,Z5890,Z2361,Z2361⟩,⟨(R u118 Z3223 118),Z7015,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3530,Z7287,(R u1 Z103 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4564 u100 100),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1880,(R (R Z5339 u26 26) u90 90),Z1880,Z1880⟩,⟨(R u113 Z2571 113),Z6236,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3718,(R Z7549 u88 88),(R u15 Z320 15)⟩,⟨(R Z1020 u68 68),Z4798,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R u120 Z2076 120),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u127 Z2846 127),Z6500,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z507,Z4000,Z507,Z507⟩,⟨Z1235,(R (R (R Z4970 u26 26) u90 90) u102 102),Z1235,Z1235⟩,⟨(R u108 Z2274 108),(R Z5777 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3086,Z6908,Z3086,Z3086⟩⟩,⟨⟨Z690,Z4262,Z690,Z690⟩,⟨(R Z1499 u95 95),Z5193,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2386,Z6055,Z2386,Z2386⟩,⟨(R u127 Z3260 127),Z7067,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3575,Z7340,(R u4 Z161 4)⟩,⟨(R Z912 u90 90),Z4625,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u34 Z1925 34),(R Z5385 u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2634 113),Z6319,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u4 Z366 4),Z3760,Z7711,(R u4 Z366 4)⟩,⟨Z1072,(R Z4828 u100 100),Z1072,Z1072⟩,⟨Z2116,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6588,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4066 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1364,(R Z5025 u102 102),Z1364,Z1364⟩,⟨Z2303,(R Z5803 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3125 63),Z6939,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z712,(R (R Z4313 u26 26) u90 90),Z712,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6103,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,Z7151,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3639,Z7423,(R u65 Z233 65)⟩,⟨Z964,Z4734,Z964,Z964⟩,⟨Z2004,Z5417,Z2004,Z2004⟩,⟨(R u120 Z2680 120),(R Z6376 u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7812,(R u1 Z414 1)⟩,⟨Z1107,Z4883,Z1107,Z1107⟩,⟨(R u34 Z2154 34),(R (R Z5573 u26 26) u90 90),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2989 u26 26),Z6632,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u108 Z604 108),Z4132,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1404,(R (R Z5074 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2344,Z5827,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6978,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u34 (R (R Z1737 u2 2) u33 33) 34),(R Z5272 u100 100),(R u34 (R (R Z1737 u2 2) u33 33) 34),(R u34 (R (R Z1737 u2 2) u33 33) 34)⟩,⟨(R u49 Z2510 49),Z6144,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3433,Z7193,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z7203 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R (R Z4393 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1784,(R Z5278 u102 102),Z1784,Z1784⟩,⟨(R u49 Z2518 49),Z6159,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z247,Z3651,Z7467,Z247⟩,⟨Z970,Z4751,Z970,Z970⟩,⟨Z2013,(R (R Z5423 u26 26) u90 90),Z2013,Z2013⟩,⟨Z2700,(R Z6391 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z426 1),Z3860,Z7827,(R u1 Z426 1)⟩,⟨(R u118 Z1112 118),Z4893,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 Z2165 108),(R (R Z5580 u26 26) u90 90),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2997,Z6651,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z619 15),(R Z4156 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 Z1426 96),(R (R Z5088 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2350,Z5834,Z2350,Z2350⟩,⟨Z3200,Z6988,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7245,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4456,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1825 4),Z5326,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2539 113),Z6204,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z294,Z3694,(R Z7521 u88 88),Z294⟩,⟨(R u4 Z987 4),Z4780,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2041,(R (R Z5509 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u120 (R u118 Z2792 118) 120),Z6460,(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),Z3885,(R (R Z483 u2 2) u26 26),(R (R Z483 u2 2) u26 26)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4938 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2218 108),(R (R Z5759 u100 100) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3050 127),(R Z6887 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4220 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,(R Z5153 u100 100),Z1478,Z1478⟩,⟨Z2366,Z6031,Z2366,Z2366⟩,⟨(R u63 Z3235 63),Z7023,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,(R Z7307 u88 88),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1894 u33 33),Z5348,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2595 49),Z6260,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3733,(R Z7563 u88 88),(R u79 Z340 79)⟩,⟨Z1046,(R (R Z4813 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2096,(R (R Z5530 u26 26) u90 90),Z2096,Z2096⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6512,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,⟨Z1274,(R (R Z4975 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u108 Z2284 108),(R Z5789 u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u108 Z3100 108),Z6914,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z695,(R Z4280 u102 102),Z695,Z695⟩,⟨(R u96 Z1528 96),Z5200,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2396 u102 102),Z6071,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3317,(R Z7088 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z194,Z3589,Z7379,Z194⟩,⟨Z922,Z4658,Z922,Z922⟩,⟨(R u34 Z1935 34),Z5392,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2655,Z6336,Z2655,Z2655⟩⟩,⟨⟨Z383,Z3765,Z7779,Z383⟩,⟨Z1078,(R Z4864 u100 100),Z1078,Z1078⟩,⟨Z2131,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6603,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z565,(R Z4086 u102 102),Z565,Z565⟩,⟨Z1375,Z5035,Z1375,Z1375⟩,⟨Z2327,(R Z5810 u102 102),Z2327,Z2327⟩,⟨(R u63 Z3138 63),(R Z6950 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z717,(R Z4332 u100 100),Z717,Z717⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z5231 u26 26) u90 90),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2470,(R Z6115 u88 88),Z2470,Z2470⟩,⟨Z3373,Z7169,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7211 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R (R Z4405 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u33 33),Z5285,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z263,Z3666,Z7487,Z263⟩,⟨Z974,(R Z4758 u100 100),Z974,Z974⟩,⟨Z2024,(R (R Z5427 u26 26) u90 90),Z2024,Z2024⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6416,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z7841,(R u65 Z441 65)⟩,⟨(R u118 Z1122 118),(R (R Z4907 u26 26) u90 90),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2172,(R Z5613 u100 100),Z2172,Z2172⟩,⟨Z3012,Z6663,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z630 15),Z4172,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 Z1437 96),(R (R Z5103 u26 26) u90 90),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2354,Z5853,Z2354,Z2354⟩,⟨Z3209,Z7005,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3503,Z7268,(R (R Z87 u68 68) u98 98)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4496,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u34 (R u4 Z1834 4) 34),(R (R (R Z5331 u26 26) u90 90) u102 102),(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6212,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3701,(R Z7539 u88 88),(R Z298 u102 102)⟩,⟨Z998,Z4786,Z998,Z998⟩,⟨(R Z2051 u56 56),(R (R Z5514 u26 26) u90 90),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2806,Z6471,Z2806,Z2806⟩⟩,⟨⟨Z489,Z3984,Z489,Z489⟩,⟨Z1188,Z4948,Z1188,Z1188⟩,⟨(R u108 Z2225 108),(R Z5764 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3061 127),Z6895,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z678,Z4238,Z678,Z678⟩,⟨Z1483,(R Z5160 u102 102),Z1483,Z1483⟩,⟨Z2370,Z6039,Z2370,Z2370⟩,⟨(R u63 Z3242 63),Z7035,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3550,(R Z7312 u88 88),(R u4 Z147 4)⟩,⟨Z864,(R Z4600 u102 102),Z864,Z864⟩,⟨Z1912,(R Z5374 u100 100),Z1912,Z1912⟩,⟨(R u49 Z2610 49),Z6280,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3742,Z7656,(R u79 Z346 79)⟩,⟨Z1053,(R (R Z4818 u26 26) u90 90),Z1053,Z1053⟩,⟨(R Z2107 u33 33),(R (R (R Z5544 u26 26) u90 90) u100 100),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6531,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u15 Z525 15),Z4034,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1283 u90 90),(R (R Z5012 u100 100) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2291 108),(R Z5794 u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3107 108),Z6920,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z703,Z4290,Z703,Z703⟩,⟨Z1536,Z5207,Z1536,Z1536⟩,⟨(R Z2400 u102 102),Z6080,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3323,(R Z7094 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3596,Z7387,(R u1 Z212 1)⟩,⟨Z941,Z4676,Z941,Z941⟩,⟨Z1977,Z5399,Z1977,Z1977⟩,⟨(R Z2668 u56 56),(R Z6359 u88 88),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3774,Z7795,(R (R Z402 u68 68) u88 88)⟩,⟨Z1084,(R Z4869 u102 102),Z1084,Z1084⟩,⟨Z2136,(R (R Z5562 u26 26) u90 90),Z2136,Z2136⟩,⟨Z2965,Z6615,Z2965,Z2965⟩⟩,⟨⟨(R u4 Z579 4),Z4100,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R Z1389 u95 95),Z5057,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2331,Z5817,Z2331,Z2331⟩,⟨(R u127 Z3152 127),(R Z6956 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z721,Z4352,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5243,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,Z6124,Z2478,Z2478⟩,⟨Z3395,Z7176,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,Z7224,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R (R Z4416 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),Z5299,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2530 113),(R Z6180 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z270 u2 2),Z3682,(R Z7505 u88 88),(R Z270 u2 2)⟩,⟨Z979,Z4768,Z979,Z979⟩,⟨Z2029,(R (R Z5464 u100 100) u102 102),Z2029,Z2029⟩,⟨(R u113 Z2738 113),Z6428,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1133,(R (R Z4923 u26 26) u90 90),Z1133,Z1133⟩,⟨Z2181,(R Z5665 u100 100),Z2181,Z2181⟩,⟨(R Z3016 u90 90),Z6691,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z643,Z4192,Z643,Z643⟩,⟨(R Z1444 u90 90),(R (R Z5108 u26 26) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2358,Z5859,Z2358,Z2358⟩,⟨(R u118 Z3220 118),Z7010,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3524,Z7275,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u79 Z791 79),(R (R Z4556 u100 100) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1874,(R (R Z5335 u26 26) u90 90),Z1874,Z1874⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6224,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3708,(R Z7545 u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4792,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u120 Z2064 120),(R (R Z5519 u26 26) u90 90),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6483,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z500,(R (R Z3993 u26 26) u90 90),Z500,Z500⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z4966 u26 26) u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u108 Z2269 108),(R Z5770 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3071,(R Z6903 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z686,Z4256,Z686,Z686⟩,⟨(R Z1495 u95 95),Z5167,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2380,(R Z6048 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3255 127),(R Z7054 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3560,(R Z7317 u88 88),(R u4 Z158 4)⟩,⟨(R (R Z888 u2 2) u26 26),(R Z4608 u102 102),(R (R Z888 u2 2) u26 26),(R (R Z888 u2 2) u26 26)⟩,⟨(R Z1920 u102 102),(R Z5381 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2624 113),Z6292,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u4 Z359 4),Z3756,Z7670,(R u4 Z359 4)⟩,⟨Z1064,(R (R Z4822 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2112,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2112,Z2112⟩,⟨(R u49 Z2930 49),Z6579,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z544 79),Z4058,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1343,(R Z5022 u102 102),Z1343,Z1343⟩,⟨Z2295,(R Z5798 u102 102),Z2295,Z2295⟩,⟨(R u108 Z3117 108),Z6934,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z708,Z4300,Z708,Z708⟩,⟨(R Z1551 u90 90),(R (R Z5222 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6092,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,Z7144,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3633,(R Z7404 u88 88),(R u65 Z226 65)⟩,⟨Z951,Z4708,Z951,Z951⟩,⟨Z2001,Z5408,Z2001,Z2001⟩,⟨(R Z2672 u56 56),(R Z6372 u88 88),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z406,Z3823,Z7802,Z406⟩,⟨Z1093,(R Z4875 u102 102),Z1093,Z1093⟩,⟨(R u34 Z2145 34),(R (R Z5570 u26 26) u90 90),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2986,Z6627,Z2986,Z2986⟩⟩,⟨⟨(R u108 Z595 108),Z4122,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1394,(R Z5064 u102 102),Z1394,Z1394⟩,⟨Z2341,Z5823,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z6973,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4374 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R Z5269 u100 100),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u108 Z2498 108),Z6139,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3418,(R Z7188 u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,Z7239,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R Z4436 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z5317 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z6192,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z281,Z3688,(R Z7511 u88 88),Z281⟩,⟨Z983,Z4772,Z983,Z983⟩,⟨Z2034,(R Z5471 u100 100),Z2034,Z2034⟩,⟨(R u113 Z2745 113),Z6440,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,⟨Z1168,Z4930,Z1168,Z1168⟩,⟨(R Z2210 u44 44),(R (R Z5754 u100 100) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3025 63),Z6707,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4204,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,(R (R Z5113 u26 26) u90 90),Z1465,Z1465⟩,⟨Z2362,Z5918,Z2362,Z2362⟩,⟨(R Z3226 u128 128),Z7016,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3533,Z7289,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4568 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R Z5342 u100 100),Z1885,Z1885⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6240 u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3719,(R Z7551 u88 88),(R u79 Z328 79)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4799 u26 26) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5524 u26 26) u90 90),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),Z6503,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z508 u90 90),Z4004,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R Z1257 u26 26),(R (R Z4971 u26 26) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2275 108),(R Z5778 u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3092 u44 44),Z6909,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z691,Z4264,Z691,Z691⟩,⟨Z1500,(R (R Z5194 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2387,Z6056,Z2387,Z2387⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7068 u88 88),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u2 2) 4),Z3578,Z7350,(R u4 (R Z162 u2 2) 4)⟩,⟨Z913,Z4628,Z913,Z913⟩,⟨Z1928,(R Z5386 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2635 113),Z6320,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z367,Z3761,Z7722,Z367⟩,⟨Z1074,(R (R Z4859 u100 100) u102 102),Z1074,Z1074⟩,⟨Z2121,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6591,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4068 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1366,(R Z5028 u102 102),Z1366,Z1366⟩,⟨Z2312,(R Z5805 u102 102),Z2312,Z2312⟩,⟨(R u63 Z3126 63),Z6943,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z713,(R (R Z4314 u26 26) u90 90),Z713,Z713⟩,⟨(R u96 Z1644 96),(R (R Z5227 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6104,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,Z7157,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3641,Z7427,(R u65 Z237 65)⟩,⟨Z965,Z4735,Z965,Z965⟩,⟨Z2006,(R (R Z5418 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u120 Z2684 120),(R Z6379 u88 88),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,Z7814,(R u1 Z415 1)⟩,⟨Z1108,Z4884,Z1108,Z1108⟩,⟨Z2155,(R (R Z5575 u26 26) u90 90),Z2155,Z2155⟩,⟨(R Z2990 u26 26),Z6639,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4133 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1414,Z5075,Z1414,Z1414⟩,⟨Z2345,Z5828,Z2345,Z2345⟩,⟨Z3175,Z6979,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5273 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2511 49),Z6147,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,Z7195,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3452,(R Z7204 u88 88),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u79 Z743 79),(R (R Z4396 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u33 33),(R Z5280 u102 102),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2520 49),Z6160,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z257,Z3661,Z7470,Z257⟩,⟨Z971,Z4752,Z971,Z971⟩,⟨Z2015,(R (R Z5424 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u49 Z2712 49),(R Z6392 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7829,(R u65 Z434 65)⟩,⟨Z1119,Z4894,Z1119,Z1119⟩,⟨(R u108 Z2166 108),(R (R Z5582 u26 26) u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3003,Z6652,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z620 15),Z4160,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 Z1427 96),(R Z5092 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2351,Z5838,Z2351,Z2351⟩,⟨(R Z3201 u54 54),Z6989,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z7258,(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R Z4476 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1828 4),(R (R Z5327 u26 26) u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2540 113),Z6207,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3696,(R Z7532 u88 88),(R Z295 u102 102)⟩,⟨Z988,Z4782,Z988,Z988⟩,⟨Z2043,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2043,Z2043⟩,⟨(R u120 (R u118 Z2794 118) 120),Z6463,(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),Z3886,(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4942 u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2219 108),(R (R Z5760 u100 100) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3051 127),Z6890,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,Z4224,Z669,Z669⟩,⟨Z1480,(R Z5156 u100 100),Z1480,Z1480⟩,⟨Z2367,Z6032,Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7026,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R Z7308 u88 88),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4593 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u33 33),Z5351,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2596 49),Z6264,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3735,(R Z7565 u88 88),(R u79 Z341 79)⟩,⟨Z1048,(R (R Z4814 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2099,(R (R Z5531 u26 26) u90 90),Z2099,Z2099⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6519,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R u15 Z518 15),Z4024,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1277,(R (R Z4977 u26 26) u90 90),Z1277,Z1277⟩,⟨(R u108 Z2287 108),(R Z5790 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3101,Z6916,Z3101,Z3101⟩⟩,⟨⟨Z696,Z4282,Z696,Z696⟩,⟨(R u96 Z1529 96),Z5201,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2397,Z6072,Z2397,Z2397⟩,⟨Z3318,(R Z7089 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3591,Z7380,(R u1 Z200 1)⟩,⟨Z935,Z4660,Z935,Z935⟩,⟨(R u34 Z1937 34),Z5393,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2656,Z6340,Z2656,Z2656⟩⟩,⟨⟨Z394,Z3767,Z7781,Z394⟩,⟨Z1079,(R Z4866 u100 100),Z1079,Z1079⟩,⟨Z2133,(R (R Z5559 u26 26) u90 90),Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6604,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4088 u102 102),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1376,Z5037,Z1376,Z1376⟩,⟨Z2328,(R Z5812 u102 102),Z2328,Z2328⟩,⟨(R u63 Z3139 63),(R Z6951 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z718,(R Z4336 u102 102),Z718,Z718⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R Z5233 u26 26) u90 90),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R Z2475 u44 44),(R Z6116 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3375,Z7171,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7212 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R (R Z4408 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1791 u33 33),Z5288,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2527 113),Z6172,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z267,Z3670,(R Z7490 u88 88),Z267⟩,⟨(R u4 Z976 4),(R Z4759 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2025,(R (R Z5429 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6419,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,Z7850,(R u65 Z446 65)⟩,⟨(R Z1123 u88 88),(R Z4911 u100 100),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2174 108),(R Z5615 u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3013 u90 90),Z6664,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z632 15),Z4174,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 Z1438 96),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2355,Z5855,Z2355,Z2355⟩,⟨(R u118 Z3211 118),Z7006,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7269,Z88⟩,⟨(R u79 Z788 79),Z4500,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u4 Z1837 4),(R (R Z5332 u26 26) u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u49 Z2545 49),Z6219,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3703,(R Z7540 u88 88),(R Z299 u102 102)⟩,⟨Z1000,(R Z4789 u100 100),Z1000,Z1000⟩,⟨Z2052,(R (R Z5515 u26 26) u90 90),Z2052,Z2052⟩,⟨(R u63 Z2820 63),Z6472,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z492,Z3986,Z492,Z492⟩,⟨Z1194,Z4950,Z1194,Z1194⟩,⟨Z2229,(R Z5767 u100 100),Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6900,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z680,Z4250,Z680,Z680⟩,⟨Z1491,(R Z5161 u102 102),Z1491,Z1491⟩,⟨Z2375,Z6040,Z2375,Z2375⟩,⟨(R u63 Z3247 63),(R Z7039 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3551,(R Z7313 u88 88),(R u4 Z149 4)⟩,⟨Z877,(R Z4602 u102 102),Z877,Z877⟩,⟨Z1913,(R Z5377 u100 100),Z1913,Z1913⟩,⟨(R u113 Z2621 113),Z6283,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z349,Z3745,Z7657,Z349⟩,⟨Z1057,(R (R Z4819 u26 26) u90 90),Z1057,Z1057⟩,⟨(R Z2108 u33 33),(R (R (R Z5545 u26 26) u90 90) u100 100),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2912,Z6571,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z4036,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1285 u90 90),(R Z5014 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5795 u102 102),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u108 Z3111 108),Z6921,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z704,Z4292,Z704,Z704⟩,⟨(R u96 Z1540 96),(R (R Z5208 u26 26) u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2401,Z6087,Z2401,Z2401⟩,⟨Z3324,Z7117,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3613,Z7396,(R u1 Z213 1)⟩,⟨Z948,Z4678,Z948,Z948⟩,⟨Z1978,Z5402,Z1978,Z1978⟩,⟨(R Z2669 u56 56),(R Z6367 u88 88),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R Z403 u88 88),Z3793,Z7797,(R Z403 u88 88)⟩,⟨Z1087,(R Z4870 u102 102),Z1087,Z1087⟩,⟨(R u34 Z2141 34),(R (R Z5564 u26 26) u90 90),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2966,Z6616,Z2966,Z2966⟩⟩,⟨⟨(R u4 Z582 4),Z4104,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R Z1390 u95 95),Z5058,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2338,Z5818,Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z6958 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z722,Z4354,Z722,Z722⟩,⟨(R u34 Z1723 34),Z5246,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R Z2479 u44 44),Z6128,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3412,Z7179,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7231,(R u65 Z26 65)⟩,⟨(R u79 Z755 79),(R (R Z4418 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),Z5302,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2531 113),Z6184,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z272 u2 2),Z3683,(R Z7506 u88 88),(R Z272 u2 2)⟩,⟨(R u4 Z980 4),Z4769,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2030,(R Z5465 u100 100),Z2030,Z2030⟩,⟨(R u113 Z2739 113),Z6435,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1154,(R Z4927 u100 100),Z1154,Z1154⟩,⟨(R Z2187 u98 98),(R Z5676 u102 102),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3017 u90 90),Z6692,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4196,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R (R Z5109 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2359,Z5864,Z2359,Z2359⟩,⟨(R u118 Z3221 118),Z7012,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3525,Z7277,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4560 u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1875,(R (R Z5336 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6231,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3715,(R Z7546 u88 88),(R u15 Z315 15)⟩,⟨(R Z1018 u88 88),Z4795,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2065,(R (R Z5520 u26 26) u90 90),Z2065,Z2065⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6484,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z503,(R (R Z3994 u26 26) u90 90),Z503,Z503⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4967 u26 26) u90 90),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u108 Z2271 108),(R Z5774 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3073,Z6905,Z3073,Z3073⟩⟩,⟨⟨Z688,(R (R Z4258 u26 26) u90 90),Z688,Z688⟩,⟨(R Z1496 u95 95),Z5179,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2381,Z6051,Z2381,Z2381⟩,⟨(R u127 Z3257 127),Z7062,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3561,(R Z7319 u88 88),(R u4 Z159 4)⟩,⟨(R (R Z889 u2 2) u26 26),(R Z4620 u102 102),(R (R Z889 u2 2) u26 26),(R (R Z889 u2 2) u26 26)⟩,⟨(R Z1922 u102 102),(R Z5382 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6295 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u4 Z364 4),Z3758,Z7682,(R u4 Z364 4)⟩,⟨Z1070,(R (R Z4824 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2113,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2113,Z2113⟩,⟨(R u49 Z2932 49),Z6580,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z545 79),Z4060,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1357,(R Z5023 u102 102),Z1357,Z1357⟩,⟨Z2300,(R Z5801 u102 102),Z2300,Z2300⟩,⟨(R Z3119 u128 128),Z6935,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z710,Z4310,Z710,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5223 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6099,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,Z7145,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3635,(R Z7408 u88 88),(R u65 Z227 65)⟩,⟨Z952,Z4718,Z952,Z952⟩,⟨Z2002,Z5411,Z2002,Z2002⟩,⟨(R Z2673 u56 56),(R Z6373 u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,Z7804,(R u1 Z408 1)⟩,⟨(R Z1100 u54 54),Z4877,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2146,(R (R Z5571 u26 26) u90 90),Z2146,Z2146⟩,⟨(R Z2987 u26 26),Z6628,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u108 Z601 108),Z4128,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1402,Z5066,Z1402,Z1402⟩,⟨Z2342,Z5824,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6974,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4376 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u34 (R (R Z1735 u2 2) u33 33) 34),(R Z5270 u100 100),(R u34 (R (R Z1735 u2 2) u33 33) 34),(R u34 (R (R Z1735 u2 2) u33 33) 34)⟩,⟨(R Z2504 u128 128),Z6140,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3420,Z7190,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,Z7240,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4440,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1819 34),(R Z5318 u102 102),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2535 113),Z6199,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z284,Z3689,(R Z7514 u88 88),Z284⟩,⟨(R u4 Z984 4),(R Z4774 u100 100),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2035,(R Z5475 u102 102),Z2035,Z2035⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6447,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,⟨Z1174,Z4932,Z1174,Z1174⟩,⟨(R Z2212 u44 44),(R (R Z5755 u100 100) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),Z6708,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4206,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1468,(R (R Z5114 u26 26) u90 90),Z1468,Z1468⟩,⟨Z2363,Z5922,Z2363,Z2363⟩,⟨(R u63 Z3232 63),Z7018,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7291,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4572 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,(R Z5343 u102 102),Z1886,Z1886⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6244,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3721,(R Z7554 u88 88),(R u79 Z331 79)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4803 u100 100),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2083,(R (R Z5526 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6504,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4012 u100 100),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1259 u26 26),(R (R Z4972 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2278 108),(R Z5779 u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3094 u44 44),Z6910,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z692,Z4268,Z692,Z692⟩,⟨Z1508,Z5195,Z1508,Z1508⟩,⟨Z2390,Z6059,Z2390,Z2390⟩,⟨(R u63 Z3265 63),Z7081,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u2 2) 4),Z3579,Z7367,(R u4 (R Z164 u2 2) 4)⟩,⟨(R Z914 u90 90),Z4636,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u34 Z1929 34),(R Z5389 u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2636 113),Z6323,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z369,Z3762,Z7729,Z369⟩,⟨Z1075,(R Z4860 u100 100),Z1075,Z1075⟩,⟨Z2125,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6592,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1369,Z5029,Z1369,Z1369⟩,⟨Z2318,(R Z5806 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6945,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,(R (R Z4316 u26 26) u90 90),Z714,Z714⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5228 u26 26) u90 90),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6107,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3642,Z7441,(R u65 Z238 65)⟩,⟨Z966,(R (R Z4737 u26 26) u90 90),Z966,Z966⟩,⟨Z2007,(R (R Z5419 u26 26) u90 90),Z2007,Z2007⟩,⟨(R u120 Z2686 120),(R Z6380 u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u1 Z421 1),Z3849,Z7816,(R u1 Z421 1)⟩,⟨(R u118 Z1109 118),Z4889,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u34 Z2156 34),(R (R Z5576 u26 26) u90 90),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z2991 u26 26),Z6640,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4134 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5078 u100 100),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2347,Z5830,Z2347,Z2347⟩,⟨Z3177,Z6983,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4388 u26 26) u90 90) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1770,(R Z5275 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2514 49),Z6148,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,Z7199,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36182 ok36182)
