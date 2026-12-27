import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s24436 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107214463991860) (lf 90117) (lf 90117)) (node (lf 6863008549520194945170) (lf 7379562419573154644020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138553499295962) (lf 107758515421244) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067245789) (lf 9003001997752602951730) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 702640716170477700) (lf 113262784577614) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35738221912093) (lf 117660629778496) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 1099005867393450088) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 9003002010946742485066) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 9150359765465805717532) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 122604941836296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399366828) (lf 1044946171204288520) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162451)) (node (node (lf 102815948431499) (lf 7379517379178834346028) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970752647314) (lf 6375833636) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 107756703383588) (lf 139104664576181) (lf 139104664576181)) (lf 3506559))) (node (node (node (lf 1597587) (lf 981891933365026870) (lf 1597587) (lf 1597587)) (node (lf 16443154611) (lf 138550545711156) (lf 16443154611) (lf 16443154611)) (node (lf 1585337444088922204) (lf 909834883244310596) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007711) (lf 1044943972181000248) (lf 1007711) (lf 1007711))) (node (node (lf 13892968591) (lf 1080987066810892384) (lf 13892968591) (lf 13892968591)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 120952453365768) (lf 66528037642313) (lf 66528037642313)) (lf 3326245)) (node (node (lf 1564815) (lf 9150404801462079504412) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 122608700391432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 1062926485121433612) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277149)) (node (node (lf 59927477723173) (lf 8043645201829859950636) (lf 59927477723173) (lf 59927477723173)) (node (lf 1843415) (lf 127550328922148) (lf 1843415) (lf 1843415)) (node (lf 16712130791) (lf 1098986069003108388) (lf 16712130791) (lf 16712130791)) (lf 878300893853155356))) (node (node (node (lf 11208351879) (lf 1080966176089964602) (lf 11208351879) (lf 11208351879)) (node (lf 8120639543) (lf 136351656640566) (lf 8120639543) (lf 8120639543)) (node (lf 1990885) (lf 1004423676470984774) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 1098987168514752572) (lf 2023615) (lf 2023615))) (node (node (lf 1286291) (lf 7379472327789397770256) (lf 1286291) (lf 1286291)) (node (lf 1728707) (lf 117661569302606) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449416) (lf 1062942977795899400) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3277117)) (node (node (lf 6778429477) (lf 900805693018800156) (lf 6778429477) (lf 6778429477)) (node (lf 16040714383) (lf 134148203995144) (lf 16040714383) (lf 16040714383)) (node (lf 1974509) (lf 1062926485121630220) (lf 1974509) (lf 1974509)) (lf 3178861)) (node (node (lf 16040452263) (lf 136350985551916) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439131) (lf 882798991828877354) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710125199416) (lf 990883183661088806) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1116982328255512604))) (node (node (node (lf 13624270987) (lf 1008916280780783688) (lf 13624270987) (lf 13624270987)) (node (lf 1126004372998078618) (lf 12482936890) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258149) (lf 1004423677276291154) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 8117513256112264724548) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361547) (lf 109960827043856) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 136354072559706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 127550328635400) (lf 68727060930605) (lf 68727060930605)) (lf 3211591)) (node (node (lf 7046897703) (lf 6641611587432091074604) (lf 7046897703) (lf 7046897703)) (node (lf 1080987069697294480) (lf 990868890211549196) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577880243) (lf 882796790993436708) (lf 16577880243) (lf 16577880243)) (lf 3408249)) (node (node (lf 131954281644176) (lf 109962840309806) (lf 131954281644176) (lf 131954281644176)) (node (lf 53332555816989) (lf 990889780932476978) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 1044928579018129450) (lf 16980598971) (lf 16980598971)) (lf 1135001675037114412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962877555081268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929061901273685835922) (lf 8043645206227906461748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138553297944732) (lf 122609103093820) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224653533) (lf 115454224334904) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3154255887) (lf 1080977173353726030) (lf 3154255887) (lf 3154255887)) (node (lf 68723570810925) (lf 136352327729216) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577798375) (lf 76969572139016) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 9003056058540317540434) (lf 3375377) (lf 3375377))) (node (node (lf 270359) (lf 7600842270470639566876) (lf 270359) (lf 270359)) (node (lf 15638012103) (lf 105014500835336) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 1044956066809085960) (lf 7584211023) (lf 7584211023)) (lf 3424597)) (node (node (lf 8633913991695816810658) (lf 9297978762848117375020) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158341) (lf 122608700391460) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 127550328602660) (lf 139104664461493) (lf 139104664461493)) (lf 878287698908119056))) (node (node (node (lf 2483101701) (lf 1080971125167358006) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796951) (lf 8265123228703135580212) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585337444088922144) (lf 990899676537126980) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 1044956066809086008) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224996691971784712) (lf 1135030262339436640) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 96718788228421268288241696) (lf 927851480038883400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820872) (lf 765703198936973320) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522857)) (node (node (lf 6509830173) (lf 837755298235498524) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 111063492804616) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723052) (lf 8560036924712169029644) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408225)) (node (node (lf 15906218155) (lf 109962706092076) (lf 15906218155) (lf 15906218155)) (node (lf 1843401) (lf 129757338239012) (lf 1843401) (lf 1843401)) (node (lf 16577880247) (lf 1098993765584617508) (lf 16577880247) (lf 16577880247)) (lf 878304192388087836))) (node (node (node (lf 1140924423) (lf 12886237248) (lf 1140924423) (lf 1140924423)) (node (lf 8120705081) (lf 9150593966940080570422) (lf 8120705081) (lf 8120705081)) (node (lf 1990887) (lf 1062958370959122502) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 1044950569250865212) (lf 8658067577) (lf 8658067577))) (node (node (lf 1482909) (lf 98965710602256) (lf 1482909) (lf 1482909)) (node (lf 11953940565910645915652) (lf 14630469716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 107756703383560) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 100617059360903) (lf 10469670940) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893181585) (lf 747674510333100044) (lf 13893181585) (lf 13893181585)) (node (lf 2105585) (lf 8707745985290935238668) (lf 2105585) (lf 2105585)) (lf 3285391)) (node (node (lf 16174669997) (lf 1116987273641623596) (lf 16174669997) (lf 16174669997)) (node (lf 138003407855819) (lf 990885382885965866) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 882796790993616934) (lf 141303956283625) (lf 141303956283625)) (lf 819749701120606252))) (node (node (node (lf 1155085) (lf 14362001443) (lf 1155085) (lf 1155085)) (node (lf 35738222026797) (lf 136351925076026) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 1062972121699680338) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 8707908145663846449220) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 117657408552976) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 138553498501216) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590572) (lf 909834881834975240) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342663)) (node (node (lf 7046733833) (lf 6862999537914772619308) (lf 7046733833) (lf 7046733833)) (node (lf 63227757764691) (lf 1062926485121916940) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007157) (lf 1098969576328445988) (lf 2007157) (lf 2007157)) (lf 3506553)) (node (node (lf 63225878454323) (lf 138550143057966) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725987057749) (lf 6375833656) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 8707746001783609655338) (lf 16846250171) (lf 16846250171)) (lf 13087653934)))) (node (node (node (node (lf 1335429) (lf 878304194132918326) (lf 1335429) (lf 1335429)) (node (lf 64325255864371) (lf 8265042163909842763828) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 122610311200828) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 134148203708472) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731956875) (lf 123158389325908) (lf 9731956875) (lf 9731956875)) (node (lf 532543) (lf 9150593972437638709312) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 1044912086343319560) (lf 16040911015) (lf 16040911015)) (lf 3391773)) (node (node (lf 221199) (lf 7379508363183486566428) (lf 221199) (lf 221199)) (node (lf 15638012101) (lf 105015306240008) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 747674506507878412) (lf 16175194343) (lf 16175194343)) (lf 3473751)) (node (node (lf 1417261) (lf 837764094328520748) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 111063492804644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117027414004498612) (lf 127550328635428) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 864793393975787578) (lf 4630814725) (lf 4630814725)) (node (lf 135252682399922) (lf 105565330604086) (lf 135252682399922) (lf 135252682399922)) (node (lf 876645) (lf 1044957722250641476) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 1099005860212703288) (lf 2105567) (lf 2105567))) (node (node (lf 1187981) (lf 1135043456478969976) (lf 1187981) (lf 1187981)) (node (lf 1597507) (lf 1117002666804412488) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 1044926379994693640) (lf 136905372803301) (lf 136905372803301)) (lf 3326251)) (node (node (lf 1335331) (lf 7379562406379015110684) (lf 1335331) (lf 1335331)) (node (lf 61028197556295) (lf 122609640030216) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 7305676342096147333132) (lf 16175194349) (lf 16175194349)) (lf 3514795)) (node (node (lf 61026049810447) (lf 9150485875051465343020) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794139) (lf 882796792805621798) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 1099005860212703268) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13087506460))) (node (node (node (lf 2885787659) (lf 1080969474624847936) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665754) (lf 8043645209526441345082) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 1004423676739420234) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 1098999263142838332) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838659603) (lf 7084369458605781860368) (lf 5838659603) (lf 5838659603)) (node (lf 1026930679425286276) (lf 16912449620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 120952453529608) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 1035927981531652258) (lf 131951865233436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16175079625) (lf 76972189745164) (lf 16175079625) (lf 16175079625)) (node (lf 7986896947) (lf 8560280119092047478796) (lf 7986896947) (lf 7986896947)) (lf 3457393)) (node (node (lf 12953428113) (lf 9298167914032467279916) (lf 12953428113) (lf 12953428113)) (node (lf 9224371956933029675210) (lf 1062942977796333610) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 1098969576328626214) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 864785697394393132))) (node (node (node (lf 9887580933094851559428) (lf 14631329882) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064504349) (lf 9298167921729048674362) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 1062970465587028060) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 8117513257211776352326) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8043618171440365453450) (lf 6715389547731715719196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 1117012562409111636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091621) (lf 1062957271447273480) (lf 139104396091621) (lf 139104396091621)) (lf 3244363)) (node (node (lf 1400875) (lf 7600869300864496861228) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 105014769303588) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306045013) (lf 891806189405683748) (lf 66528306045013) (lf 66528306045013)) (lf 3375485)) (node (node (lf 92487031301390908245950482) (lf 819754093865517108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492374438441861204) (lf 122608834625592) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366109) (lf 8707908131370195288106) (lf 68727329366109) (lf 68727329366109)) (lf 819754099167117364)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 33538930286629) (lf 119858847760436) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827035) (lf 129757338239036) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 1044942872669356088) (lf 1056887) (lf 1056887))) (node (node (lf 11745222795) (lf 1008923977362178134) (lf 11745222795) (lf 11745222795)) (node (lf 1581247) (lf 113263120072776) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 3758391304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789)) (node (node (lf 86441664369572614215221262) (lf 9297969746852769595420) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 14965735432) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 882782497342259212) (lf 16040943791) (lf 16040943791)) (lf 3440987)) (node (node (lf 33538124898317) (lf 9297996777246626889772) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650887) (lf 122609640030244) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 945863679390810148) (lf 8121147479) (lf 8121147479)) (lf 774708756574732316))) (node (node (node (lf 1105927) (lf 927848738104918074) (lf 1105927) (lf 1105927)) (node (lf 3825655861) (lf 109963377180726) (lf 3825655861) (lf 3825655861)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 1044942872669356092) (lf 2056415) (lf 2056415))) (node (node (lf 1728659) (lf 7379400270195359711248) (lf 1728659) (lf 1728659)) (node (lf 680003) (lf 8855446071655795523656) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 93462515236872) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359031)) (node (node (lf 1368227) (lf 8855301932278463594524) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 127550328922120) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 882782497342423052) (lf 16175177961) (lf 16175177961)) (lf 3228003)) (node (node (lf 11745452199) (lf 117659287601196) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 1004423674323501094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 801731997163995174) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1008895937198424092))) (node (node (node (lf 10403029131) (lf 109962102210632) (lf 10403029131) (lf 10403029131)) (node (lf 138001260109979) (lf 9298023806540972556346) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 1062960569982378058) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 7748524331441874059332) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 105562780467216) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 107756703416328) (lf 16846250155) (lf 16846250155)) (lf 3260741)) (node (node (lf 3825524773) (lf 9150593952646429409308) (lf 3825524773) (lf 3825524773)) (node (lf 131956429406408) (lf 909804096918732812) (lf 131956429406408) (lf 131956429406408)) (node (lf 16846332147) (lf 765703198936973348) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 105564794618000) (lf 8264952088618760306734) (lf 105564794618000) (lf 105564794618000)) (node (lf 9224371956382669815962) (lf 122607492366386) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 882798990016839722) (lf 8255135803) (lf 8255135803)) (lf 107213927120940))) (node (node (node (lf 86321394720901) (lf 16107724912) (lf 86321394720901) (lf 86321394720901)) (node (lf 68723570860061) (lf 9150485886046581620800) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 1062977068226936936) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 9003002008747719229510) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020239958042) (lf 94568469331996) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1646665) (lf 9298240000213807661152) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167084) (lf 990900775847247880) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359055)) (node (node (lf 90068884532266470469812234) (lf 8264952087519248678956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 12818251812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389300) (lf 97860293378084) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3506557)) (node (node (lf 133602945179827) (lf 102266661453876) (lf 133602945179827) (lf 133602945179827)) (node (lf 139103322218715) (lf 127550328922168) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 882803388063383602) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 864790095440904244))))) (node (node (node (node (node (lf 155653) (lf 963877534721294388) (lf 155653) (lf 155653)) (node (lf 8929061901273753084066) (lf 105565196386356) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123160135155868) (lf 122608700391484) (lf 123160135155868) (lf 123160135155868)) (node (lf 139105067180253) (lf 107756703416376) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 774698310208405636) (lf 963883583041880142) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 68723839311917) (lf 119859653066816) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 76968229961736) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 8560280157574954451026) (lf 3244301) (lf 3244301))) (node (node (lf 14832345229) (lf 9297933718055750565916) (lf 14832345229) (lf 14832345229)) (node (lf 1477237857281687560) (lf 12818087944) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1957999) (lf 990907372917112840) (lf 1957999) (lf 1957999)) (lf 3195219)) (node (node (lf 129205167038635) (lf 100067101294636) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056095482002) (lf 14965768228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 111055640920100) (lf 139104933028069) (lf 139104933028069)) (lf 1597475))) (node (node (node (lf 7158066364012550996100) (lf 1008906383028650038) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16376045746) (lf 1008905279020630068) (lf 16376045746) (lf 16376045746)) (node (lf 1585320401457348640) (lf 1004413780731969604) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 974959) (lf 990907372917112888) (lf 974959) (lf 974959))) (node (node (lf 1187857) (lf 1080987068958376032) (lf 1187857) (lf 1187857)) (node (lf 70922862567481) (lf 131954818023496) (lf 70922862567481) (lf 70922862567481)) (node (lf 8121098345) (lf 127550328438792) (lf 8121098345) (lf 8121098345)) (lf 3375401)) (node (node (lf 122058542629006) (lf 7084387479601361141788) (lf 122058542629006) (lf 122058542629006)) (node (lf 129207314800843) (lf 108864469516296) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 1098955282677268492) (lf 1974385) (lf 1974385)) (lf 3342685)) (node (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711868617) (lf 127558314950692) (lf 16711868617) (lf 16711868617)) (node (lf 16712130775) (lf 1044943972181000228) (lf 16712130775) (lf 16712130775)) (lf 819744752848519196))) (node (node (node (lf 13355835527) (lf 1135009371618508858) (lf 13355835527) (lf 13355835527)) (node (lf 4362543157) (lf 138550679928886) (lf 4362543157) (lf 4362543157)) (node (lf 1876163) (lf 1044943978019749958) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 990902974870536252) (lf 1958111) (lf 1958111))) (node (node (lf 1482899) (lf 94567664025616) (lf 1482899) (lf 1482899)) (node (lf 1613893) (lf 119860592590926) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 97860293378056) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 8265042150715703230492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8781650092016033906830) (lf 134155384815624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 1098955282677465100) (lf 17248952553) (lf 17248952553)) (lf 3244397)) (node (node (lf 8781505959233624260750) (lf 138550008840236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 1004410480452206634) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 1044926379994841126) (lf 136905775554793) (lf 136905775554793)) (lf 1134996726765027356))) (node (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 1126004372998013082) (lf 117660227125306) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 1044950569250971730) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 8560235113882099269700) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 8265042144118633463824) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 129749620326408) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227975)) (node (node (lf 7046750217) (lf 95669054717996) (lf 7046750217) (lf 7046750217)) (node (lf 131956429357200) (lf 1044940126306500620) (lf 131956429357200) (lf 131956429357200)) (node (lf 16846315731) (lf 990883183660941348) (lf 16846315731) (lf 16846315731)) (lf 3424633)) (node (node (lf 1466419) (lf 9150485876150976970798) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 1004423675128807474) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 1062942977796046890) (lf 16846315739) (lf 16846315739)) (lf 1135014320024813612)))) (node (node (node (node (lf 1106053) (lf 1135006073083625524) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 138553499295900) (lf 115455096930364) (lf 138553499295900) (lf 138553499295900)) (node (lf 139104664527069) (lf 120952453562424) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301739535) (lf 1135020368882270286) (lf 5301739535) (lf 5301739535)) (node (lf 68723570810909) (lf 138551351017536) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 76969840574472) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 8707908158857985982556) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 8264925057125391384604) (lf 270351) (lf 270351)) (node (lf 15638012103) (lf 91265840758792) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 1098999263142838280) (lf 7584210991) (lf 7584210991)) (lf 3490133)) (node (node (lf 8633859947400709554314) (lf 7084387488397454164012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045637) (lf 108864469516324) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863588) (lf 129749620293668) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 810737552788455440))) (node (node (node (lf 4630585349) (lf 1116992774085738550) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407757334) (lf 9298167918430513791028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843421) (lf 1004423676336767044) (lf 1843421) (lf 1843421)) (node (lf 2105595) (lf 1062970465587003448) (lf 2105595) (lf 2105595))) (node (node (lf 1224996691971768328) (lf 1135030264486920288) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11806492703664705601568) (lf 963880277192114248) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 91263223513096) (lf 136905372803303) (lf 136905372803303)) (lf 3162411)) (node (node (lf 4362346513) (lf 8264979100320919928860) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 111057050353672) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723048) (lf 765688906225369100) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440993)) (node (node (lf 15906218125) (lf 900814489111822380) (lf 15906218125) (lf 15906218125)) (node (lf 2040033) (lf 134148203995172) (lf 2040033) (lf 2040033)) (node (lf 16577781975) (lf 1044956066809085988) (lf 16577781975) (lf 16577781975)) (lf 864780749122306076))) (node (node (node (lf 4899086345) (lf 12885450816) (lf 4899086345) (lf 4899086345)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 945866978798223434) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 1098993765584617532) (lf 8658067569) (lf 8658067569))) (node (node (lf 1482885) (lf 810727103401459728) (lf 1482885) (lf 1482885)) (node (lf 125357748953282) (lf 15033172052) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040960235) (lf 108856349229064) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 127005875364007) (lf 117658213859356) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079631) (lf 765688908842614796) (lf 16175079631) (lf 16175079631)) (node (lf 1990771) (lf 8560181039900245147660) (lf 1990771) (lf 1990771)) (lf 3375473)) (node (node (lf 12953444497) (lf 1135001672419541036) (lf 12953444497) (lf 12953444497)) (node (lf 120410684874907) (lf 1004423674591936554) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018101) (lf 990883183661121574) (lf 17249018101) (lf 17249018101)) (lf 878301994438541356))) (node (node (node (lf 15944059559947) (lf 14362894422) (lf 15944059559947) (lf 15944059559947)) (node (lf 35738222026781) (lf 138550948364346) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 1099000918718709842) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 9003056050843736145988) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 123154966773776) (lf 12550627467) (lf 12550627467)) (node (lf 127007486173319) (lf 136355548954736) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314358828) (lf 945863679390810120) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424585)) (node (node (lf 7046897673) (lf 7084360466799689891884) (lf 7046897673) (lf 7046897673)) (node (lf 63228026200147) (lf 1062972117002059788) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306159701) (lf 93462246801444) (lf 66528306159701) (lf 66528306159701)) (lf 3539321)) (node (node (lf 32439284424723) (lf 6863008549512073887796) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555767837) (lf 14965768248) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 8560181056392919564330) (lf 16846119099) (lf 16846119099)) (lf 927848737299611694)))) (node (node (node (node (lf 1597573) (lf 864791194952532022) (lf 1597573) (lf 1597573)) (node (lf 33538661834789) (lf 8855337974269622157364) (lf 33538661834789) (lf 33538661834789)) (node (lf 778327) (lf 127556167467068) (lf 778327) (lf 778327)) (node (lf 1153060609606910172) (lf 891820483057057848) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 9731956871) (lf 136352529055828) (lf 9731956871) (lf 9731956871)) (node (lf 516155) (lf 9298167925027583557696) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1062926485121237000) (lf 16577781959) (lf 16577781959)) (lf 3490077)) (node (node (lf 778267) (lf 98966515908636) (lf 778267) (lf 778267)) (node (lf 1908937) (lf 97862910623752) (lf 1908937) (lf 1908937)) (node (lf 16175194319) (lf 765688905285795852) (lf 16175194319) (lf 16175194319)) (lf 3490135)) (node (node (lf 33538124898341) (lf 8043618180232095678508) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856248573974) (lf 111057050353700) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513980596) (lf 129749620326436) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 13087408144))) (node (node (node (lf 1155205) (lf 900827140340645946) (lf 1155205) (lf 1155205)) (node (lf 135252682399910) (lf 864791189650931766) (lf 135252682399910) (lf 135252682399910)) (node (lf 942181) (lf 1062957271447494724) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 1099008059235991608) (lf 2105535) (lf 2105535))) (node (node (lf 5570453523) (lf 1135043458626453624) (lf 5570453523) (lf 5570453523)) (node (lf 565315) (lf 1135017065582329928) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 1062940778772611080) (lf 132506789388489) (lf 132506789388489)) (lf 3359023)) (node (node (lf 303139) (lf 105563585773596) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 120952655151112) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 8117333081340843999244) (lf 16175194349) (lf 16175194349)) (lf 3539297)) (node (node (lf 11142328850567594852390) (lf 9298059827641410191404) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398278219) (lf 1004410480183771174) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 1099008059235991588) (lf 2039929) (lf 2039929)) (lf 89620667334684))) (node (node (node (lf 5033271307) (lf 1135012670153392192) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550600218) (lf 8265006138411358617658) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 1044946177043005514) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1062977062656868412) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838659591) (lf 9150404794865009737744) (lf 5838659591) (lf 5838659591)) (node (lf 125357547602052) (lf 119861129461846) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 127550328602632) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 1035923583015338118) (lf 136349911810076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101141137) (lf 76972189777932) (lf 15101141137) (lf 15101141137)) (node (lf 8255332403) (lf 9003001976861882023948) (lf 8255332403) (lf 8255332403)) (lf 3482023)) (node (node (lf 16174817453) (lf 9150666019036560490540) (lf 16174817453) (lf 16174817453)) (node (lf 8191345281055680184474) (lf 1062972119015325738) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 8560280133385698639910) (lf 2056315) (lf 2056315)) (lf 11544059948))) (node (node (node (lf 9887652990688889487364) (lf 15033720928) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570860085) (lf 9298239979323086733370) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 1062972122370768988) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 8560235114981610897478) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 6862963500321660567580) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 1135026961187029076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091565) (lf 1098986069003108360) (lf 139104396091565) (lf 139104396091565)) (lf 3260747)) (node (node (lf 32438747504683) (lf 810742496564248620) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 122606955348004) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305913909) (lf 990885382684229668) (lf 66528305913909) (lf 66528305913909)) (lf 3391869)) (node (node (lf 92487031319405306755432466) (lf 8264961099116549947444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 105181121531399715726983196) (lf 122609640030264) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329366077) (lf 97860561862706) (lf 68727329366077) (lf 68727329366077)) (lf 878301994975412276)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 64325524332597) (lf 123157382692916) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827031) (lf 134155384815676) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 1062957271447273528) (lf 1056879) (lf 1056879))) (node (node (lf 13892706443) (lf 1135024766928781398) (lf 13892706443) (lf 13892706443)) (node (lf 1564859) (lf 13422461000) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 4026826760) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 1269903) (lf 7084369465202851627036) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 14965768200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 891789696731217932) (lf 16040911055) (lf 16040911055)) (lf 3490139)) (node (node (lf 59927477723179) (lf 7379562415175108132908) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553951430) (lf 120952655151140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 990899676335603748) (lf 8121147447) (lf 8121147447)) (lf 878296495806578716))) (node (node (node (lf 2617319431) (lf 963877535123947578) (lf 2617319431) (lf 2617319431)) (node (lf 66524279136309) (lf 9150485880549023481910) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 945864778902454335) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 1062957271447273532) (lf 2056383) (lf 2056383))) (node (node (lf 12013756563) (lf 85771570872336) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 9150593976835685220424) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461640) (lf 882798990016725000) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424567)) (node (node (lf 1400995) (lf 9150449837458353291292) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 129755190755336) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 1044912086343680012) (lf 16175177961) (lf 16175177961)) (lf 3309923)) (node (node (lf 11745452175) (lf 119858310889516) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357895706) (lf 1004400584847409194) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515448) (lf 91263492096038) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1008913529384468508))) (node (node (node (lf 11476770955) (lf 109964249694280) (lf 11476770955) (lf 11476770955)) (node (lf 138001260044443) (lf 109963645616186) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 1062972121162809418) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 8117459212916736180292) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 8043645186436697161744) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768226848834) (lf 138552827412566) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 108856349261832) (lf 15772246187) (lf 15772246187)) (lf 3293509)) (node (node (lf 2617548809) (lf 9298167905236374257692) (lf 2617548809) (lf 2617548809)) (node (lf 123159128375440) (lf 1004413776973873164) (lf 123159128375440) (lf 123159128375440)) (node (lf 16443662547) (lf 801731996492808228) (lf 16443662547) (lf 16443662547)) (lf 3309941)) (node (node (lf 131954281660588) (lf 9297969756748374245422) (lf 131954281660588) (lf 131954281660588)) (node (lf 1810525) (lf 882803389875388466) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 1044928579018096682) (lf 16980599027) (lf 16980599027)) (lf 1008900885470511148))) (node (node (node (lf 95118293082253) (lf 16644595832) (lf 95118293082253) (lf 95118293082253)) (node (lf 35738221977645) (lf 9298059838636526469184) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008067021611204) (lf 1062977062656868447) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3285391) (lf 8707908146763358076998) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 774704903452196892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 9298276037806919712880) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080994218402152620) (lf 1044943972181000200) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3440975)) (node (node (lf 102816082665643) (lf 8855247897879028072492) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970954113218) (lf 6375800868) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434528969722038816768052) (lf 97860561813540) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539325)) (node (node (lf 102816485367955) (lf 837768492375031860) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709890977949) (lf 127558314950712) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 891810587452342322) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 900827139937992756))))) (node (node (node (node (node (lf 90119) (lf 1008905283517022260) (lf 90119) (lf 90119)) (node (lf 8929043885775664726162) (lf 864790090139303988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1135030266232520860) (lf 108858027065404) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719085) (lf 108856349261880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 774704907479523466) (lf 981897981551394894) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 68723839311901) (lf 123158187999296) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 747674506507681800) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 9003002015344788996178) (lf 3293453) (lf 3293453))) (node (node (lf 120956816408716) (lf 6641611578635998052380) (lf 120956816408716) (lf 120956816408716)) (node (lf 13490512069) (lf 6375637000) (lf 13490512069) (lf 13490512069)) (node (lf 7584211051) (lf 1044950569250865160) (lf 7584211051) (lf 7584211051)) (lf 3277139)) (node (node (lf 102816082649227) (lf 819749695819005996) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 107764957872164) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028021) (lf 115454224302116) (lf 139104933028021) (lf 139104933028021)) (lf 1335363))) (node (node (node (lf 1089541) (lf 1008913531129298998) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 1135006070466052148) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 945863680263340100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974943) (lf 1044950569250865208) (lf 974943) (lf 974943))) (node (node (lf 1224988445433233416) (lf 1117015863829921888) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11806208975238779568160) (lf 136352864600136) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161865) (lf 129749620129800) (lf 7584161865) (lf 7584161865)) (lf 3424553)) (node (node (lf 2214830097) (lf 7379535384781250838556) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 108858027065352) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 6272640659568023879692) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163)) (node (node (lf 59927477723149) (lf 9150449846254446313516) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761481) (lf 129755190755364) (lf 1761481) (lf 1761481)) (node (lf 16712130743) (lf 1062958370958917668) (lf 16712130743) (lf 16712130743)) (lf 878301993364799516))) (node (node (node (lf 13356032135) (lf 1135014320964337722) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023605) (lf 1116992771199762486) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 1044943972181205062) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 1098989367538040892) (lf 1958079) (lf 1958079))) (node (node (lf 12147990675) (lf 7379481334988652527632) (lf 12147990675) (lf 12147990675)) (node (lf 11953940559313576148996) (lf 123159127523406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 97860561813512) (lf 7315742795) (lf 7315742795)) (lf 3375425)) (node (node (lf 1368103) (lf 9298059818845317169180) (lf 1368103) (lf 1368103)) (node (lf 15101190345) (lf 76972189581324) (lf 15101190345) (lf 15101190345)) (node (lf 17248952553) (lf 7305793435686459179020) (lf 17248952553) (lf 17248952553)) (lf 3309933)) (node (node (lf 12953444525) (lf 927836086876094508) (lf 12953444525) (lf 12953444525)) (node (lf 121510733373595) (lf 891817740988891178) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130805) (lf 1062940778772758566) (lf 16712130805) (lf 16712130805)) (lf 810742501865848876))) (node (node (node (lf 13624369291) (lf 688163) (lf 13624369291) (lf 13624369291)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 1044957723190165586) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 8560280149878373056580) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 9150485859658302554128) (lf 14698127515) (lf 14698127515)) (node (lf 113812943986823) (lf 131956428636256) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429734148749317144620) (lf 134148203708424) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260743)) (node (node (lf 3825508361) (lf 783720898799976492) (lf 3825508361) (lf 3825508361)) (node (lf 1728595) (lf 1044912086343999500) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1044926379994693668) (lf 16846315699) (lf 16846315699)) (lf 3449251)) (node (node (lf 32439284441139) (lf 11677630510) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398294557) (lf 1044940128856637490) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 7305793452179133595690) (lf 16846315707) (lf 16846315707)) (lf 878301994572759086)))) (node (node (node (node (lf 1138821) (lf 1135014320561684532) (lf 1138821) (lf 1138821)) (node (lf 33538930286643) (lf 9298023803242437673012) (lf 33538930286643) (lf 33538930286643)) (node (lf 1826911) (lf 122609640030268) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 127550328635448) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154239495) (lf 119857706909780) (lf 3154239495) (lf 3154239495)) (node (lf 68723570745373) (lf 1116998268757901376) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257831) (lf 882782497342062600) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 9003056064037875679324) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 6862999529118679597084) (lf 778273) (lf 778273)) (node (lf 1646789) (lf 122606686879752) (lf 1646789) (lf 1646789)) (node (lf 7449731119) (lf 1062977062656868360) (lf 7449731119) (lf 7449731119)) (lf 3408215)) (node (node (lf 8633913990596238000266) (lf 7379535393577343860780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531287651155091538) (lf 108858027065380) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9298276040563618513076) (lf 134148203675684) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 837759150552727568))) (node (node (node (lf 2483134469) (lf 1135007172595253302) (lf 2483134469) (lf 2483134469)) (node (lf 135801968418983) (lf 102266795671606) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 1044942878508122180) (lf 17248821469) (lf 17248821469)) (node (lf 2105591) (lf 1098999263142838328) (lf 2105591) (lf 2105591))) (node (node (lf 9731956877) (lf 1117024662070427760) (lf 9731956877) (lf 9731956877)) (node (lf 11806492703664705568800) (lf 981894675970031688) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404873) (lf 91263491948552) (lf 132506789404873) (lf 132506789404873)) (lf 3244331)) (node (node (lf 6509830161) (lf 8855274910680699322396) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 122609103093768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 765688906493804556) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3473761)) (node (node (lf 129753983303820) (lf 8265042159511796252716) (lf 129753983303820) (lf 129753983303820)) (node (lf 2040009) (lf 134155384815652) (lf 2040009) (lf 2040009)) (node (lf 16577781943) (lf 1098999263142838308) (lf 16577781943) (lf 16577781943)) (lf 900827138327379996))) (node (node (node (lf 9740205138888510980100) (lf 13087801408) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33539064487979) (lf 105565599039546) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 1004418179181199434) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 1044956066809086012) (lf 8658067553) (lf 8658067553))) (node (node (lf 12147990661) (lf 8264952072126085890064) (lf 12147990661) (lf 12147990661)) (node (lf 109964384813188) (lf 16107044948) (lf 109964384813188) (lf 109964384813188)) (node (lf 16846266603) (lf 111055640920072) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 127005338427527) (lf 119857237147676) (lf 127005338427527) (lf 127005338427527)) (node (lf 15101190289) (lf 1004396184787566604) (lf 15101190289) (lf 15101190289)) (node (lf 7852679251) (lf 8707754992490189996044) (lf 7852679251) (lf 7852679251)) (lf 3408241)) (node (node (lf 16174817455) (lf 9298140892434703007788) (lf 16174817455) (lf 16174817455)) (node (lf 138003407855771) (lf 1044940128319766570) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114409) (lf 1044926379994873894) (lf 16712114409) (lf 16712114409)) (lf 837764099630121004))) (node (node (node (lf 24740957921293) (lf 14630469667) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723839311931) (lf 1135009369000935482) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 1044956066809110620) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 9003074065242245660740) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 8265123208911926280208) (lf 14698111115) (lf 14698111115)) (node (lf 127008023044231) (lf 138554572243056) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091627) (lf 990899676335603720) (lf 139104396091627) (lf 139104396091627)) (lf 3162443)) (node (node (lf 1333122668064718856) (lf 7379508371979579588652) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 50033483997203) (lf 105014500835364) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867093) (lf 93462515236900) (lf 68727597867093) (lf 68727597867093)) (lf 3187075)) (node (node (lf 63225610002451) (lf 7084369478396991160372) (lf 63225610002451) (lf 63225610002451)) (node (lf 68725987057693) (lf 107758515421240) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 8707755008982864412714) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1008913530592428078)))) (node (node (node (node (lf 1138823) (lf 900819991971561526) (lf 1138823) (lf 1138823)) (node (lf 64325524299827) (lf 12080283700) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 127558314950716) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 945863679390810168) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745239183) (lf 138551552344148) (lf 11745239183) (lf 11745239183)) (node (lf 516151) (lf 9298239982621621616704) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 91262015537160) (lf 16577781927) (lf 16577781927)) (lf 3522845)) (node (node (lf 188431) (lf 810733700471226396) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 12818251784) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 76969572335628) (lf 16175194287) (lf 16175194287)) (lf 3359067)) (node (node (lf 24741897609229) (lf 8264979109117012951084) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134471) (lf 122609103093796) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982748852) (lf 134148203708452) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 1008913528579162128))) (node (node (node (lf 13221601413) (lf 12483584058) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220161190) (lf 8265006136212335362102) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876647) (lf 1099000917779185732) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 891820483057057852) (lf 2056439) (lf 2056439))) (node (node (lf 1269907) (lf 6641530507245635469328) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 8265105225299742343240) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 1098969576328445960) (lf 136904835899593) (lf 136904835899593)) (lf 3506479)) (node (node (lf 352291) (lf 864776895999770652) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 122610311200776) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 8707628891700623392780) (lf 16175194345) (lf 16175194345)) (lf 3162467)) (node (node (lf 11142328850567594852366) (lf 113261241024556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978123) (lf 1004413778718703654) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 765703200144965670) (lf 66528306077753) (lf 66528306077753)) (lf 107212853379100))) (node (node (node (lf 5033517067) (lf 13423108168) (lf 5033517067) (lf 5033517067)) (node (lf 102816351084699) (lf 8855301948771138011194) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 1044946171204460618) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 1099005860212703292) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838921751) (lf 7084387473004291375120) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 129749620293640) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 1035927981061849222) (lf 138548935098396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174882961) (lf 882782499154460684) (lf 16174882961) (lf 16174882961)) (node (lf 7718199347) (lf 8707908114877520871436) (lf 7718199347) (lf 7718199347)) (lf 3506545)) (node (node (lf 16174653585) (lf 9298276000423524368428) (lf 16174653585) (lf 16174653585)) (node (lf 9224371956933029675162) (lf 1099000916034355242) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 8707908129171172032550) (lf 8389615707) (lf 8389615707)) (lf 13087637548))) (node (node (node (lf 9887652997285959254020) (lf 15033983072) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33539064438813) (lf 9298276008120105762874) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 1098999263142838335) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 9002956972751445442630) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 7084324429206577840156) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 8265123247394833252438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590573) (lf 909835981346619400) (lf 139104127590573) (lf 139104127590573)) (lf 3293515)) (node (node (lf 32438747488267) (lf 7896017206044386557996) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 105015306240036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 1044928579017981988) (lf 68727329169461) (lf 68727329169461)) (lf 3416479)) (node (node (lf 102816619602099) (lf 7084387492795500675124) (lf 102816619602099) (lf 102816619602099)) (node (lf 12839492374438441861148) (lf 122610311200824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329235005) (lf 990889780730855474) (lf 68727329235005) (lf 68727329235005)) (lf 837768497676632116)))) (node (node (node (node (lf 1335435) (lf 927848737836482614) (lf 1335435) (lf 1335435)) (node (lf 64325255864357) (lf 131953475846196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827023) (lf 891820484734795844) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 1098986069003108408) (lf 1056863) (lf 1056863))) (node (node (lf 11745222791) (lf 1008926176385433690) (lf 11745222791) (lf 11745222791)) (node (lf 1564855) (lf 117661166649416) (lf 1564855) (lf 1564855)) (node (lf 62129454243913) (lf 107756703219720) (lf 62129454243913) (lf 62129454243913)) (lf 3260709)) (node (node (lf 1564827) (lf 7379517370382741323804) (lf 1564827) (lf 1564827)) (node (lf 12175328513094792527882) (lf 107764957872136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 990868890009763852) (lf 16040911023) (lf 16040911023)) (lf 3178845)) (node (node (lf 59926403964941) (lf 105564659515436) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101255881) (lf 122610311200804) (lf 15101255881) (lf 15101255881)) (node (lf 7986667575) (lf 1044942872669356068) (lf 7986667575) (lf 7986667575)) (lf 878297595318222876))) (node (node (node (lf 4764803079) (lf 1008908582051905594) (lf 4764803079) (lf 4764803079)) (node (lf 4362543159) (lf 12214501430) (lf 4362543159) (lf 4362543159)) (node (lf 1892581) (lf 945864779774967878) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 1098986069003108412) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 8264843985735028801552) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 9298167929425630068808) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425608) (lf 891806189405683720) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359035)) (node (node (lf 1466531) (lf 9298023790048298139676) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 129749620613128) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 1062926485121597452) (lf 17248952557) (lf 17248952557)) (lf 3342691)) (node (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439179) (lf 93464864194602) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872496543863466164280) (lf 882796790993584166) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1080953531236483100))) (node (node (node (lf 13624254603) (lf 963880284506996808) (lf 13624254603) (lf 13624254603)) (node (lf 855786745484361882) (lf 8265042167208377647162) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 1099000918181838922) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 8707755023276515573828) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107389979) (lf 8265006115321614434320) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 123159932829786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 115454224334856) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661)) (node (node (lf 7046750245) (lf 9298239962830412316700) (lf 7046750245) (lf 7046750245)) (node (lf 131955221397648) (lf 945832893937762316) (lf 131955221397648) (lf 131955221397648)) (node (lf 16443662515) (lf 91263223513124) (lf 16443662515) (lf 16443662515)) (lf 3252619)) (node (node (lf 131953073684624) (lf 102266258800686) (lf 131953073684624) (lf 131953073684624)) (node (lf 53332555817045) (lf 1004410480989077554) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 1062942977796014122) (lf 16980599019) (lf 16980599019)) (lf 1008913530458210348))) (node (node (node (lf 95118293049477) (lf 16912769148) (lf 95118293049477) (lf 95118293049477)) (node (lf 35738221977629) (lf 113262583201856) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 1062977070374420584) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 9003056051943247773766) (lf 3318163) (lf 3318163))) (node (node (lf 10537361549) (lf 8043555121041219354652) (lf 10537361549) (lf 10537361549)) (node (lf 40136939708425) (lf 122610311200831) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399415980) (lf 1062958370958917640) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3457359)) (node (node (lf 96218878664843) (lf 9297969755648862617644) (lf 96218878664843) (lf 96218878664843)) (node (lf 981902380672499858) (lf 14965735460) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 1098976173398310948) (lf 139104933028083) (lf 139104933028083)) (lf 3359103)) (node (node (lf 102816619585683) (lf 8264979113515059462196) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766813) (lf 134148203995192) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 990889780730888242) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 12080930868))))) (node (node (node (node (node (lf 155655) (lf 1008913530995081268) (lf 155655) (lf 155655)) (node (lf 8929061900174174208146) (lf 7896071253637961613364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1135030266232520860) (lf 111057050353724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 111055640952888) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 774704907479523460) (lf 1008919579315667022) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538661785629) (lf 131954281152576) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040927463) (lf 765688905285599240) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 8707908153360427843666) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 95667980976156) (lf 270363) (lf 270363)) (node (lf 1646791) (lf 14965571592) (lf 1646791) (lf 1646791)) (node (lf 7584211047) (lf 1098993765584617480) (lf 7584211047) (lf 7584211047)) (lf 3391829)) (node (node (lf 6862972516324592599178) (lf 9150404810258172526636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045651) (lf 107758515421220) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205941) (lf 120952453529636) (lf 136905641205941) (lf 136905641205941)) (lf 734172510832263184))) (node (node (node (lf 872488965) (lf 1080963977066709046) (lf 872488965) (lf 872488965)) (node (lf 31339772796967) (lf 8265105214304626065460) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1004418178778546244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 1098993765584617528) (lf 909407) (lf 909407))) (node (node (lf 1224996691971784716) (lf 1117015865977405536) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11806492703664705601592) (lf 138551887888456) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121032777) (lf 134148203511816) (lf 8121032777) (lf 8121032777)) (lf 3457321)) (node (node (lf 4362346525) (lf 102265050841116) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 122608834625544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792662171752) (lf 747674507984289804) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375457)) (node (node (lf 11611234445) (lf 9298023798844391161900) (lf 11611234445) (lf 11611234445)) (node (lf 2040023) (lf 129749620613156) (lf 2040023) (lf 2040023)) (node (lf 16577880279) (lf 990907372917112868) (lf 16577880279) (lf 16577880279)) (lf 837759151358033948))) (node (node (node (lf 108862792384647) (lf 12885426211) (lf 108862792384647) (lf 108862792384647)) (node (lf 8120639541) (lf 8265123229802647207990) (lf 8120639541) (lf 8120639541)) (node (lf 1925351) (lf 1062958376529264710) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 990907372917112892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286277) (lf 7084360451406527102992) (lf 1286277) (lf 1286277)) (node (lf 97926681115941660810297348) (lf 14362001492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 4026990600) (lf 7315742763) (lf 7315742763)) (lf 3408193)) (node (node (lf 3691372583) (lf 113260167282716) (lf 3691372583) (lf 3691372583)) (node (lf 16174932169) (lf 122604942032908) (lf 16174932169) (lf 16174932169)) (node (lf 1974505) (lf 8560172032700990390284) (lf 1974505) (lf 1974505)) (lf 3342701)) (node (node (lf 11745468561) (lf 1008900880974118956) (lf 11745468561) (lf 11745468561)) (node (lf 138003542139035) (lf 1004418177033715754) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130793) (lf 1098969576328593446) (lf 16712130793) (lf 16712130793)) (lf 878300894926897196))) (node (node (node (lf 13624500363) (lf 1597524) (lf 13624500363) (lf 13624500363)) (node (lf 35738222026805) (lf 131953878499386) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 1062964968028889170) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 9003002007648207601732) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627475) (lf 9664364560) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 136354475212896) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314407980) (lf 891820483057057800) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293511)) (node (node (lf 7046897701) (lf 6715425585324827770924) (lf 7046897701) (lf 7046897701)) (node (lf 50033618231379) (lf 1044957718492545036) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 1062940778772611108) (lf 16309182643) (lf 16309182643)) (lf 3473785)) (node (node (lf 63225610018867) (lf 123156980039726) (lf 63225610018867) (lf 63225610018867)) (node (lf 68725718605853) (lf 12818284600) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 8560172049193664806954) (lf 16846250203) (lf 16846250203)) (lf 11678277678)))) (node (node (node (node (lf 1204357) (lf 837769597188259894) (lf 1204357) (lf 1204357)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 120952655151164) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 129749620326456) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5301985295) (lf 123156241842260) (lf 5301985295) (lf 5301985295)) (node (lf 95509714830349899919687724) (lf 1135012667535818816) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040911047) (lf 891789696731021320) (lf 16040911047) (lf 16040911047)) (lf 3522833)) (node (node (lf 221207) (lf 7084360458003596869660) (lf 221207) (lf 221207)) (node (lf 15638012101) (lf 105014769303560) (lf 15638012101) (lf 15638012101)) (node (lf 16175194347) (lf 1099005860212703240) (lf 16175194347) (lf 16175194347)) (lf 3424599)) (node (node (lf 8633913991695749628042) (lf 102266124582956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426781003847) (lf 122608834625572) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863540) (lf 120952453562404) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 864780748316999696))) (node (node (node (lf 4630618117) (lf 1135014320695902262) (lf 4630618117) (lf 4630618117)) (node (lf 104465887019174) (lf 7379562420672666271798) (lf 104465887019174) (lf 104465887019174)) (node (lf 2105569) (lf 1044942872669577284) (lf 2105569) (lf 2105569)) (node (lf 2105583) (lf 1062977062656868408) (lf 2105583) (lf 2105583))) (node (node (lf 1187983) (lf 1135039058432458864) (lf 1187983) (lf 1187983)) (node (lf 17181450430) (lf 1008916274136907848) (lf 17181450430) (lf 17181450430)) (node (lf 136904835915977) (lf 990883183660941320) (lf 136904835915977) (lf 136904835915977)) (lf 3309867)) (node (node (lf 6510092321) (lf 9150422815860589019164) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 115455096930312) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 7231889365801174908940) (lf 132507192107241) (lf 132507192107241)) (lf 3490145)) (node (node (lf 1433647) (lf 8855337969871575646252) (lf 1433647) (lf 1433647)) (node (lf 136354475983048) (lf 105014500982822) (lf 136354475983048) (lf 136354475983048)) (node (lf 16577650871) (lf 1062977062656868388) (lf 16577650871) (lf 16577650871)) (lf 10940022812))) (node (node (node (lf 1138699) (lf 927847087293972544) (lf 1138699) (lf 1138699)) (node (lf 32439015923739) (lf 864793388674187322) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 990902975072010314) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 1062970465587003452) (lf 8658067521) (lf 8658067521))) (node (node (lf 98966516678788) (lf 9297969740255699828752) (lf 98966516678788) (lf 98966516678788)) (node (lf 1026930679425286276) (lf 16643981396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 115454224302088) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174932113) (lf 801717705861644300) (lf 16174932113) (lf 16174932113)) (node (lf 7852679219) (lf 8117513225325939146764) (lf 7852679219) (lf 7852679219)) (lf 3441009)) (node (node (lf 16174669969) (lf 9150593961442522431532) (lf 16174669969) (lf 16174669969)) (node (lf 138003407790235) (lf 1044957720505810986) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018089) (lf 1062940778772791334) (lf 17249018089) (lf 17249018089)) (lf 878304193461829676))) (node (node (node (lf 80999653353768227677749252) (lf 14631067738) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33539064504365) (lf 8265123232001670463546) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906709733) (lf 1044957723861254236) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 7748542346939895201862) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698373275) (lf 6641602571436743295004) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 138555109113976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127639725) (lf 1044942872669356040) (lf 139104127639725) (lf 139104127639725)) (lf 3195211)) (node (node (lf 1333122668064702472) (lf 98967589650476) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 63228026216531) (lf 122606686879780) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867061) (lf 882798990016725028) (lf 68727597867061) (lf 68727597867061)) (lf 3219847)) (node (node (lf 63225878437907) (lf 100067638165556) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725718556701) (lf 122608700391480) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 9003001993354556440618) (lf 2072701) (lf 2072701)) (lf 1080971124630487086)))) (node (node (node (node (lf 1204359) (lf 900827140072210486) (lf 1204359) (lf 1204359)) (node (lf 64324987412517) (lf 117659824472116) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843423) (lf 129749620613180) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256988) (lf 990899676335603768) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 13892722831) (lf 981902379597906006) (lf 13892722831) (lf 13892722831)) (node (lf 516143) (lf 9298276011418640646208) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 93461307228168) (lf 15503777959) (lf 15503777959)) (lf 3490079)) (node (node (lf 778255) (lf 8264952078723155656732) (lf 778255) (lf 778255)) (node (lf 58829979639883) (lf 6375800840) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 76969840771084) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 59926403964965) (lf 9150422824656682041388) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577650899) (lf 115455096930340) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 891820483057057828) (lf 2023543) (lf 2023543)) (lf 1134996725959720976))) (node (node (node (lf 1613957) (lf 13087752250) (lf 1613957) (lf 1613957)) (node (lf 35737953558581) (lf 9150449851752004452406) (lf 35737953558581) (lf 35737953558581)) (node (lf 942183) (lf 909835982755938374) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 990899676335603772) (lf 2056431) (lf 2056431))) (node (node (lf 1466515) (lf 7084252365015470014480) (lf 1466515) (lf 1466515)) (node (lf 614467) (lf 8265123239698251857992) (lf 614467) (lf 614467)) (node (lf 9150666052579048063176) (lf 93462246801416) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162419)) (node (node (lf 417827) (lf 8265006121918684200988) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 127556167467016) (lf 13893198023) (lf 13893198023)) (node (lf 1974511) (lf 76969840934924) (lf 1974511) (lf 1974511)) (lf 3195235)) (node (node (lf 11142328850567594819598) (lf 11543412780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626072694859) (lf 1004418176765280294) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515496) (lf 8560054953404329705510) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 981874339434151964))) (node (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 138001260109995) (lf 9150449853951027707962) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1044957722653294666) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 1099008059235991612) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 131955757547606) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 134148203675656) (lf 16846250187) (lf 16846250187)) (lf 3227973)) (node (node (lf 8486322024707295297670) (lf 1134992876326518812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079569) (lf 891789698409218060) (lf 16175079569) (lf 16175079569)) (node (lf 16577896691) (lf 9003074034455920082956) (lf 16577896691) (lf 16577896691)) (lf 3539313)) (node (node (lf 16174817425) (lf 98967723868206) (lf 16174817425) (lf 16174817425)) (node (lf 9224371956933029609626) (lf 122607492333618) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 93462515351594) (lf 8389615675) (lf 8389615675)) (lf 927836092177694764))) (node (node (node (lf 95118293049483) (lf 16107462768) (lf 95118293049483) (lf 95118293049483)) (node (lf 68723570860077) (lf 109964048269376) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 1099000919389798492) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 8560280150977884684358) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875817996) (lf 7379472334386467536924) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489704943750) (lf 8855446081551400173658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399416036) (lf 945864778902454280) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342667)) (node (node (lf 90068884478223274941366282) (lf 8043591158634331406380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 122607492284452) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 1062942977795899428) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3441021)) (node (node (lf 100617462112403) (lf 7379535397975390371892) (lf 100617462112403) (lf 100617462112403)) (node (lf 12839492374438441811996) (lf 127556167467064) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68726792364093) (lf 1098976173398360114) (lf 68726792364093) (lf 68726792364093)) (lf 878304193998700596)))) (node (node (node (node (lf 1597579) (lf 981884785264377910) (lf 1597579) (lf 1597579)) (node (lf 64325524299813) (lf 136351522422836) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843297) (lf 1004411581708681284) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 990900775847247928) (lf 1007727) (lf 1007727))) (node (node (lf 13892706439) (lf 1135026965952036954) (lf 13892706439) (lf 13892706439)) (node (lf 1564847) (lf 119860189937736) (lf 1564847) (lf 1564847)) (node (lf 7584161895) (lf 108856349065224) (lf 7584161895) (lf 7584161895)) (lf 3309861)) (node (node (lf 1826971) (lf 100066027552796) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 107758515421192) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 1044912086343516172) (lf 16040714415) (lf 16040714415)) (lf 3244381)) (node (node (lf 33538124849165) (lf 864785692092792876) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711950551) (lf 127556167467044) (lf 16711950551) (lf 16711950551)) (node (lf 16712130803) (lf 1062957271447273508) (lf 16712130803) (lf 16712130803)) (lf 810737553593761820))) (node (node (node (lf 4765048839) (lf 1008913531397734458) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023607) (lf 123157516910646) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 990900776048754758) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 1044943972181000252) (lf 2023647) (lf 2023647))) (node (node (lf 14161436819) (lf 6641602564839673528336) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 13825114190) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465800) (lf 1044928579017981960) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391803)) (node (node (lf 3557138469) (lf 109961632350236) (lf 3557138469) (lf 3557138469)) (node (lf 13893165199) (lf 129757338238984) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 990868890009960460) (lf 17248952557) (lf 17248952557)) (lf 3211625)) (node (node (lf 11745419407) (lf 131952938975276) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139091) (lf 122606955495466) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259417144) (lf 945847186716295206) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1080971123422527516))) (node (node (node (lf 11476787339) (lf 981894683016511560) (lf 11476787339) (lf 11476787339)) (node (lf 1126004372998078634) (lf 9298059835337991585850) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 990907373118521426) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 9002902928456405270596) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 9150449830861283524624) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 131956025983066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 120952453562376) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 3825524745) (lf 9298275991627431346204) (lf 3825524745) (lf 3825524745)) (node (lf 131956429406352) (lf 1004418175020449804) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880275) (lf 91263491948580) (lf 16577880275) (lf 16577880275)) (lf 3375481)) (node (node (lf 131954281660560) (lf 105564793733166) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725987057755) (lf 891810589130145842) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 990885382684377130) (lf 16980599003) (lf 16980599003)) (lf 1080958479508570156))) (node (node (node (lf 6346382602072256233604) (lf 16913031292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 68723839311925) (lf 12885590080) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986815079) (lf 1099005865245966440) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 8560280153176907939914) (lf 3211529) (lf 3211529))) (node (node (lf 14832345243) (lf 8264916049926136627228) (lf 14832345243) (lf 14832345243)) (node (lf 57729259986953) (lf 76972189384712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 1098987168514752520) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490127)) (node (node (lf 129204361732267) (lf 7084369473998944649260) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089988771729391762) (lf 12818284580) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 4026990628) (lf 136905641320629) (lf 136905641320629)) (lf 3383707)) (node (node (lf 133603213631667) (lf 9297996781644673400884) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218653) (lf 134155384815672) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245805) (lf 1098976173398392882) (lf 139105067245805) (lf 139105067245805)) (lf 13087703092))))))
set_option maxRecDepth 524288 in
private def p24436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb615f832c864f0afc1934325857e0c92119c29d046508d614e823486f70b041bd42658536099212fc29b04bd097614d825c82ab04e40aa4151827205420abc13902ad063609d818c8b2b04ec2ca4201827a0802102c13d04090df6160837c829f04e40a742f5857a0bd21cdc41b073508c614e8230841304f41044203827a080a103c13d040d063e09d818e85e70af417942ef857a0bba178c2bd05e10ca615f832886570afc195438185820e021ecc41907b10f5620c83d487a710641e943d788320f5a74bc2bf1d2d0bde15e82f69e970b047a54f3782763cda776c13d1dd93b3e14e8ece9d4700d47514ea1806e3a827c1c4490b191a963b286a48e271cc438946bb8eca1aea7c0c17b04b91d6e2bd82c70db61d6a7bfc0411eee054a7bec495091a17427bdc4ed09e21162762c0ed1d890bde022849705ed3de609e85e10bb608227bbc09d0132008a163c2b3058d3dd6225801902a53dce14e85a504613dc6207865b084935f60758d7c9edf09ac7b5437f85820dfa7b6c2811ed70fac7b34f698ca6104c06e83670e2a1c5c3bf87750e4e1c34212810907211a5636886949ecf04bc7a840dd81ba17641b383b89ecb178412f4429881e10a27b1c41b082e0eba7b0c48d09793d7e288850f08b108be14e822e9ebb04a41f5840f0ca610942db8f5b8e561d8e3b287629eb3103c09483eb08493d5e24684b89eab06e40c44535838214d40ed437f8ace0dfa7a2cf45127624bc13489009ea7197c279860e86ff02fc1bf4f51881e196c2128ef705553d167a289a504d6265a130c29b04c11ac636186b09e9f02e41c041858412008c0c28f4d81d6098a7a5c41908360dea7a4c4950922191a7a3c17b04bd07c609b81f09e8b09d41408a569e870b0405c837e9e8317841304a699512254c1358a689de3197c77842af8cc60aba79fc2c106fd3ade09c848d02a11ace75b86b29e7b02240db42638536098a79dc29b0bc2098a79cc0e302093cde26d806703193cd628e851908b13cce09a805102f13cc6470893f00da26a2793c19d1e4d3aae15b84c91d563caa797c02f1e513cb614d85590aba097a795c13500aa05e2794c46505913c9e23284c7056604d4028802f02f21aac16446db8e4a1b6a2a2c5450a6a191a685cd031a160e246764a51892e2942792c46f091a021a791c63b0c6e05340e1466f853219bc1574f218cc6184a3a6c7730eea1d32213c40f0cae109a30bc0770c2e01040114eeb88c600a47754f1f88c617cc2744f1d88ce131c09a80511db605dc75a86989e37021c32e86469e330af420e841b05ed3c5e02a81768d6f1db435b4dbd937a13845744d619b7a05940af8d609b7b36f40ad8d809cdb3c5c23584671cd93c5e6cf84631b4119fe22c857d09ed0e0e05f8382809b00ac162804d0cfe1b52779c2911de53c5601582c49e2701741934f1181ca03841934f0f8d8a3c363bf86b281ef103c21380f71e171ca4348c7750d21021e2ee85db08b10216042800d010d054e09c81529e1301741944a5182722942783c299055d3c1608880a69e07177c1fe86129e03142c2954eff8a16051c0db4efd80ba0caa77dc3fd0c293be623784cf09f53bde366872f8e621cba77ac295047a3bce09782ac9de3143c3234eef88320a6c2f586469ddb159c05f82049dbb155c22c85a10b211dbe21d8edd09d119fe3b7867e9dd704cc774c21f0342050a773c5e10c8d3b9632f860c9dc71d0c34d4ee18be213a276fc6750da53b763a0876d0e693b6e099802d0346050a76cc4c509c93b5e099821f0326050a76ac4c7033a1392769c5f308613b4636b87438eba1d0a765c52303b91aae76586aa9d9f16bc1184ecd894a1392376c6ed1d971db43694ec98dda1db434c42d388aa11041694ec78aca17ac10345c98b86172432342cf806a0b3a762c5df07a93b0618984b709d7171c2e7864689cf0afc760443189d610c42734ec3898a13a2760c4db00ce0ca275fc4590a4215643234ebd80b606e40c540b5816a048a75dc41d0a3e0d0a166c2bb0599185e07e81228c2b185431586169d3304f41108e988dcf1c943734eb98c5214ac3be8eb78efe1d2a36fc76d0dd919d633a86de8e0b0aec3824eb58eda1aaa759c20b019d3ac600d80ce9d5f11dc1694705861a0b3233dc67b0e091cfe24082de8cef19dc39f46e18cee1b82168c2bb05a13ab615d82d29d570c7433e86ae9d5313a4753c6ed0eda1d02752c4e909ca192c2954ea388e60aec18782ce9d430aec23c82d29d3f151c25d46f5816e033a33ec67d0de91ab63ae86ac8d171cb4280c7530d1513f6280843f09f93a762ef80e507a93a6e04480a894a301140aa4a378d7a1dfc3b842ab85220aaa2cac05f0376063a2c7c5950882163a4d0c243048e08e451b4993934209ec1338993132a0f744c849a19d36294413789a107ba268a528ca5307ba294274dc99f04de293a74cc0b70aba081274bc0e101ca0caa74ac6330c6203fc0914e27823604126ffce2d043e361a6bdc38b070a389a6bcc2151af235ec6ca820f1bfd35f6319862b0302098a10ac2150436083410c8d7c9c8b0d9c4354df78c6618ac07182609af7084410e8d7a9be70b0415f8e451c9639441d988709af337cc10acdf7042a087c6bc4df79b1a084c6fb4df39afe37cc10b8e109d2701040914e918066033a747c12f0551) (q (ReplayFast.packedGroup 6 0xa52825c3951e852ebe24582f496db11cc7c44b09975e2db40b28b08a093156c7a750478a1614a2822c2930bae1ce27eec5651fb9410e23c82cea08316642db4f1789a213da199c08f06653b861ef85d50c9a04a4770828b1e2d40fe07785eb07a940663269018a07b024404980229f2b3e54156425181b2175c128503b8c9a0f7c7c350398cb640da801c12d200540de0968428a06b167406a822a9f9f0a340b98fce9e17008c0fb82309b7b14242944ae58252036c1f08f0a939b36f457248fd91fa27341f0890291fb0f7c1f688fc9eab128c7aa50338b3216ea818c0bd024540be1a18358a05b0a6c0718122a057038c13146c78416406c6bc46bf8d7e1b1a814c4d103153e360978f8ca04f038c7a050258aba1642260c3ff1e7112fe25f843d0981408e325812d07d23f92782c1250d1a1a4c78250218d16029a80fc4750b1940760948ee08bfb17542fe46fd8dfa1cb280dc0b7040140667c38f179e2e17ea80bc2c1057e0f4a80ac64b024a13840368ef49f8f3f1c37d4ea5806601fa1dcc0db077111fe34086850e6a1d142838ea508fe1ce236ac6870db919de33b86d4a02718ec30950118bd2060c131500f811e05c40da500d99c6373c0ad8d92a01710fc2278590a01311c42c847298e2e1ca2803c2ab01f6401634986cca007022c05350019f860b1a7ffc17b1e753ff62858eff0d6614a27fdc0df01c2008a7fcc0e502093fde1d4835c9feb156c7a14ff3894a012c7944ff181c63cea7f7c62d0c6a184a7f6c0751fd713a47f4c6870e8d3f9e0c781ac9fcb3f447954fe38cc23f862f086129fbf169c32343338a1a0cca7eec5610c8d06d628681b49fb700bc03a4fd989b2063a7ebc5df07f2184a7d5c0890a163bd2375c2851f550c0e37583028d23049477082790d213f5604480a69fa718f40e14fd18e5a1d2428087271e1a02242858f010eda058c0544fbb850a3eea7e7c0d90bae094a7e6c4d103113f2e20d81228e7b193c15585fd0e7a1b1a7e4c0c70182008a7e3c70f07253dfe7bf85289f8b00d41664fc38d421b727e0c68b08513efe78686889f7b023c19a4fbb824e0fb47a84fb98bd60f62348c0d907da04a4394869101f13ed60448fb49f6f00cc0404fb585563e540534fb38a163e6c3ab85288d2b1a543bd4fb1891a054a7d7c47705953eb67ca82aa9f57193c1554fa981ca0f5a7d3c50906653e9602580a89f47125c17a43bb8baa0eea7d0c08b0a1202a40b4852a9f3f119c0d18edb1dc613a27cecf0d036914b607785eb07ad149e296861b0a4d3e6e0938f998cb20aaa7cbc61f04a53e5634686cc9f2704bc7c8c65b05563e3e366872f08513e3632d82aa9f171d242954f0b81f63c2c7c34f818bbe0f5a3abc6cf0ead3dfe7a384289ed3036c2ea836707713d56284852a9e8f1cbc3aa468f8d1e02a279ec50d036d3ca6054868f0a553c9633d86d89e3b17541dc4f178e7a1ca234bc6b10d2d3c5623784b89e0b3c1407d4ef5814e14a4347c68f0ead1d6e234875a9de311bc7ab4ee18c9a0fb47c34ed7817e159c1034ebd8016005c0674185827a061230bc0330c2d19fe23a867e9d5716647b440f7825203da026c2b300993a3e09c8f7e884b194c212478188c63b823bfc29b1f01037620880dc8efb1774778477580aa3aaa3b9c1391ea91db614b8f3c8ecb0a7c7a3475d82723c923acc2b31e511d4e0d18f1c8ea30acc78a473f89923c5a398c2b50e7d1c962358ed68e37196c77a46d182763af2156c291055906d614b81b482f304d40bc4177826a05da190c2b706410b860958e9a85b70ad416d4295856a0b82115c295045506de14b81b6863b0adc18e41b3852e06ca0a1c133028507ce09b81f286e70a4474742a985220aa2153c291054d0a9614882a4858b0acc16242c985660b2216ec2b505b90b7e15a82de85c70ad417142b985720dca1bcc2b906f10dd615c8374877710441dd4333882a0cca367c6d10d9d1aa636886a88d1f1b4434741198e620462385c7310e151a4e39886928dff1cc437f46c38e621c6a346c7310d191a8636186a08d0f1b0c34346858e4a1a123a4c7530ea11bf63a986fc8d4f1d4c35347098eca1c22387c7650e1d1bae3b286ea8e7b1dd43b947178eea1c5a383c7750e0d1afe3ba86be8e731dfc39c47158efe1c5237cc77f0df11af63bf86bc8d731dfc35c473b8e921d62390c7490e411b063a486c08e3f1d7438f46f18eba1bc2341c75d0d051cd63b687348ce71db433947018eda1c02314c7810c511ce63be862888771ce421d47378e6e10ea39ac73508751a5e39e843a8cf31cec21d41198d2e0462004c679001119ce33980089dd304cc2318ee89f1300dc756425185260942129c29304a50ee620883b88723104c1c8439388260e4a19ac41506690c6e15b831a863f0adc18f4319856e0c621bbc2b906ed3e1e20784248843103c2104423881e108a757c2bb1d5d3b1620c8ec49ee304bc7b84f6585363d92157c299055d3d0614d8f409e9f0b047a74f2b825a109a779c65b1de53c8e2648f2a813b02747914f11857e3c42789c2bf1e250e0e2b383829dfb0afc77e4edb88ce3b6a763c13d1d8d3c2615f8f08859f0aec1674f85806a3ab274ec3fd1d391c1601b870483870a7c0e14343883a0d0a0c3c13b030d062e09d818a831304ec0c443d188320f42165c2bb0595) (ReplayFast.packedGroup 6 0xe1c62b863921351e060ce8780979f106420e8bcf1e262d9a5e7c32d179e01448568c7d098e01a420b84191746119c0d1802d035a434c86a84031fdb17bc63e80f31fd9435663e81a32196434e60a8c7d00d218e4318811f18de184c08285f701ea240a196c419083a019c26d832ca1a3157410350cf882e106420150cd8bde1012865c41708321002864c419083a0c9c192800d087e3ab2863c41b08320e0a862c41b0832107417782f1088e005419641b5811e06d2861c19f1829430609490b71f0d42fe7508c30a17b04144a550bb8cb214240958f8b9f160ab285cc6571e5642de7a3852a801301cc3418008a16b069460a4f8b9f161b2a859c41b083242ba858c55b1e9542be05c837c87070b041c150ad88321074855c4cf064942a64e189bd07be26ea853c5eb01de098a7d1c0451f45429620783e90ada10947ad85ba9dcf197c77350a3a0623cfa59bc053166d42860ca8cc0a1370d941ed909aa13f087c0cf8142a13b177c1e8509b87a20ecc56444d189a213ea814c1b9205142662a084faa12f133c194509589b60caa849c1b902a5350e0d08d42a12310ac1ac508f80a601ca846c40101ca102a845c4010816422607283d8a10f17c41f8431d80a6131418e4f33898e067479950858bc2183a841c6350c5a42062c4860ea0ff16bc1cd5079887e10f419b82f320eb005419450738062050a754c053098a3aa418e5047805a00a46465025830203ac12e4ee38166084c0f98ee30285401e11090249e470ef47a74ee38d6e1a62766c127200d31fe058808486ef02cc2aa837698f3182c629c4750b25311e18984bc974b050c5d2869e9887131c2744c2d84da25aa609c6cf0ed52fde32a82ac97cf10fc5f2c44f0b1528b648f8a3104d628b25e6c1ab01052f1613c8a4e974b1b6c1644b9f82b22fda5c8c4c709c92e2e00a8082970b112422084bc96ff003c00d808096eb075425d4b71871216d42bd4b638162020259dc29f0532077a3c0c4c70f012cde1d9831e96533b8c2724b098ab63cfa09bcb0920ea04da587c44f031d1aae2e684b685bf1aac16241ef85360a7414f81e7831241cc0c34137a0f204dc0f3846108be2e120f3cc2d08da2e7a09bd079161204dc0f381ed161e41dc6218c2d166e0bf401e8031053a0a7c14c814f02a207bc00a844708fa2f9416f854103b50b7e14d829f031e2f340c8814318261a641268eb50cea3c8c16f8c53065e0ca258ec44709ed2c4618087508e6f1cdc1114b0f83da059c0b48b14948b11d42c5844f09ed1cde14d829d0dd302dc10446e7a08e1acc3b641ed83da2e7a2c6c23d148907b65bc816b160507a6227858c83cf079c1058c7f16ea2de41068b7e83cf082c0f38213041e2f9a0f3cc7f16222f9209bc1e7026e082c63f81e9173e085c5f241e9841631fc0f48b7504222de20f4c20b18fe085c5884137826e30b45c28169163904de0f390772106153c3748137171605a483b8c4703d21cdc59484c720fe2f1209bc6e9026e2e940b48b3a826f1ba417d84810a9e04dc159829b053a0a7c5878b03007a00ac0a78151002a111c0c78b71098e07b433c8b910dce3b341944b0f8a9e0a6c14e829f02d2053c0a88737002a111c263818f161d1ba683b8c43173e31e459b82fd0dd22d8c8408edaa107420c0f78be4a107420c0f7c29b053a0a7c843814e83cf0a6c14e829f03ce07bc8419085210f005c104844902a1421614e829f029d420e5ba8b1182d22c4263fc29b053a0a7c10182010892005c0ab41ef85360a7463f8be50aba088410141e7a0ee0a6c14e829f026e07bc6168c43173e31e41598b3705fa1ba45b187510da61b743508edb03ce053c0a88015088e11f40c78735098e2f32374d07718860bf401e8031053a0a7c3748c5302a20a6c14f844708fa07b45e6805b031d1ba683b8c4305fa00f4018907f179a065c83b8c43053a0a7c0a890830dd21a840a182131825420e223847d1e123b3619782de96470144039443b88560d8a0f7c1ef21062c7459d81e9006241dc21d8b230cea0bec36982c48e6f07a41599087026e1cdc370843ba0ee0a7414f814f02a200e400a844716462ca419482fb065e1cc20f4c0310566421c09b8315098a42140f481e70cf210ec36d87431d9a0b12843d07709022c8a842c63b0536191414e829f0322421422384dd02ae00540c341e9806241dc0a1869f0db60b1417d8b2283cf0a6c14e81e903ce28b2842c29b053e06440cb8189161d420e58181efa0ee0a6c14e829f02d2053c0a88b8517162e9401c8015088e11f40158301031e2dc40f68b9106520cbc39886750da61d420f6c4c7056604dc14d829d00aa0b1436987350ce607bc0f68a2ca1031a7c36d8750a0ff0a6c14f907d89b6019c0c7507996120a7414f9079087a054283dc4c9063941e6584829d053e3ab4005814ea0ef0a7414f8497008a055a83ac29d053e3ada839c447002a055a838c4cf1df941be23381431dc63b0a836c0150101401680280f89d3f11c474f506b8a8e0d62834c0c90805419e19b84e6a0cb120416d5063874a3d0a830c26b050a29b282fc53b09f93e1623c8f848af31a7439d8578a0bb156c2c5505b88e60b2a82cc0bf0ace082282bc4cf09ed415682780729f9b0a6c14f8fcca0a7014403a5051849a131c799504f8d061a6a826c1031d210a5617f8481007a))) (q (ReplayFast.packedGroup 6 0x2f2a027c0f3005a0cb431c811f04c62efc027869f1db63ba41098bd5179e2eea027c68508321074193804f00e9089e0d1819517a5085e856803a83e70b2436a80748267105c20c82b6807700ec20c8417026607cc10b82d9044e014c26282d308b60bdc2f784e90e8a1a1403a80f308050bde865803a85b317e416942b78dba1b5c343874300ea13a407990cc844f00b40138b06842f2cfc1698169175107ce09981f31832067c5d441f3834a068c5c141f18b361ce2099c03b21ae04cc0f9802d03e107ce10b822721662e6416990d703e62e0c861836b175a1b641c4854d0e760dbc2bd82890aed089e861819f042e0b4c86b81f306d6306c36c873b05a6435c0f990b3181a0dc45f54217a1ae300a0f9c46108be2e220f8c02f171104ce01d813305a6430c86b90b305ee06a433e4133a166105c20c90d905a6127401682d308c20b64099836b0dba1a8460a821f063d04ce169846102660b6486b8c23184e0db45ee82b70166155410b8c150d321adc39a81f303e2130c264824b178606a43b98bb3044e2fba16cd0d705a6431c33c82d903520bdc0998461005a120434c869f0db60dac6118c35184e0db45e182b70a9a132439a436b8c6218fc2e8836a8903127460a8167043e2faa17bc41b083a2e245d68b99172a2dcc159845f005e15341c482c9026a13243698735090612045b782f7171d0b6633c90c721ae0b6433ecb89175a2e641c489b68cf315741108c7886e3153410e8b7086d70b1417c8f6285b30b641694317825e196c1568ef71ee10b660b3847e80e31b5416240498c6218fc16c403b80920c5c01d804905a642cc1b582b308be00bc0388371189a31741c2854d05921b4c33c873502662e5233cc41b083a120c2408bb505ee30e21b8c2d308be42cc33c837102d22e6233cc02f070a2cdc37682c886e342cc5984071807601241b582d321660dc46268c6b00a613142648c69178e2cc48598071014615040d4816303ba06e45db4071871600bc22f82c90dba1a1c63e807086e30b4c1b885f9965a05a45ca437180920b4c1b88bad093b05a45a143718872012401d836b070a00bc169845f05921b6439d8371093a15dc2fa8169163512762da847f82d22c62206c08b025a0ede7e080a886e3012401d836b070a0b4c1d9841906e22c1c1808aac86e3012401d836b070a0ecc20c8371075a2bc21b8c2d306df16d45be436b85a6308c61a836b0b6a2fba1b6c41b083a120c2408bb305ee307a1b5cc352166309c1c383b30c6218fc2e8841915e10da605b8206863f085c5ec403b809200ec0168b9c8077314402982b718ee0b4c8598c6108ba106c20c870518562cd41c483010ea22b1c564886500761b4a18bc6310c7e0c3416cc5d11ec501261698ea118ae30c40248c2a80770dc4339803b188200f459a403b8836107417b8bb900762cd2024c02f05a6117c8588c6100a60adc20d8419083a01245638ac9157e2194164836f06e20c5c36986730e6a00e416c8bfa809331bc01782d308be42c46308053056e105c20d8eaf0bf231cc262831f076e0d9c1b5836d15aa21a41b48ad709ca1d040ea8673166a01244744369898a2bf415b8417081a1074291865708420d7c393872d01461d2423f908e863f131422f82b7083610644368ad3063e0da436f867d0da61d0433c82c5093a13922fcd0b118c231bc757856900d2137c56185f915be2e722fcc4170836047c1db836715aa2b6c32685f90ef21cbc7ac90bc95bf31bc034841b08322b4c5718369023e10640828c11129a09e41458ee3143208845f14ac389be42c46308417023e106420e810509e63d2c1b38add1586253478c8ade9e97105c20d841d12962b545608ad71e3304a42848c658cae31942114eaf883610644dd8367137131be5ce819f182130c662b86391d5e3c646378c309903105c20c83e51e9531be858802f08be014c20b841916620c0416286dd0d0e31bc64080751e970fac56e4c3180d230c278cc38521353abe85880690c72105c08f8419184e0ecc84d8add07d604144a64c039712067c6014c8180a642c41d983e5184e31bc22f802f00ea1a1c36e82c506022cc263ec0f5181931be5cc819f181931967a3852898af42c40348c4d18a2308c1c28c31882e047c20c8ac915960f840828948982b1184016814297f711f478c8c40979f157405b8221040d2e8e2369072806b00d47578c7c96cf3d6c2df4af38dda1d62169cba305a630c45798c6f216631941c28bcf18ae2fec23284c500621d6436b8743182a17dc0d084e895e7105c20c840315e6040c5b34af38832105c201840117f60b4c6188465179e315c26284df00a600bc85a8fec85a72fec26f86390c62105c20c8ea115e60b4a63ec6390c62105c20c8af38c1e1002169c2d318ca3a846408bfb09be2f3c62b86390c621064637860d070e0ecc2f88af285a7106c20c837d1e96003c1694bfb97f642cc6324bfb97f62d9c20b841918fa31bc081840298fb31f46408bcf21a531f663e90c3217e31ba86cc60b080142fe5e78c57076643641c290bea1b310645644bfb98fa2f3c62b841917f6430c6378ea1186242c463290d587660e1456450c38c16432a5fdcc7d1902430c86a8bfaa18742cc63290d718620e245d1846b005a430c16450d788ee3e22861c02d08d61b7435090c30285435610d8c14a1a7) (q (ReplayFast.packedGroup 6 0x4396015875aa1c732fc0ae8ca8a1c343846708c9b02ba32b2870d0e11b22058c6af50e182b605a46e650df8b0a12f286ec48721b711bc25d50d987360eba869caa5049229da867c1c121430abc0ed4aeb894e12945754db79b6e058c0b48d589b6f35d40ad8db6990f321c0cb8c829be306546f84c939926428465250cd805e3faa05fc567017d3fae263819d00a23fac03950cb88ca39b2529ca53126d432665b8197193137666ec81971b01431611f83169bc7378c498899b04ea292a861c6370c5e184a85fc3491b2d42f632b90b694a7294c13a89a287c30f845644de39bc60a04135898c9bc723dc13489249a8335046f181951b2542d61358281131d42c613a8a4ca14b40c41be50a3894214aa84dc659055914a632c8528a12730ac7a3cf470a4d3e3e7c78ef29a970bf46a54f698cae3dfa495cf69125609a447f508f8cb21492840c5850ba13da6140826b132929c6538826d050a24aa538ca7104d6256a53ac17b2055257e7b48208925f257c1368285125d257e4af826b14e92efe3298bbf09390c962698339064940662b683e9203141ce1398a4ca0db3b5c83f5033982640ca828c12f0851411e265903589ea116205fc0bf070112161fc860c807f00fc2424ebf825a2d9a26ac4d51d7d3fb617480469fab004400e808085cb0b940234fc7801641b27e0c3d101e13ed631e839a9f6709c45254fa983ea40927b8c58103f2088a7b4c6450c863062757c6370c5e3aba7adc44d08a614827a8c93714a609e45494f4b84da249a7a0c26d1249024e04980469cef13540c74a95891e0bba52ac43d1ced24e654a893904f2295273bc43f0a41365e2258d969ccf399c74682fb1cf10e4e73b82fd1cc9016602c8057024504562cc82d7022a0e4a797c4d503153c9e03181229e33030c0114c7d8b3231f277fc1f504613b9e1ef8a189dc7138451046b9891e1ae237ec2d70dfa10a2761c48709751bf637e8fbc9d5f0ffc3094e9d8892113c2904e5da00e08c26d1cda311de09ac4b44da384fa099c479469587de1a526cbc4510a41343e09c813d046931f682285d704f21dc42fd4c79890e12e263bc4cb09f519f628d867c98e719242b685ba98df0a2c47a47dd8fb61f7422c4bc3847e2f0a30cc1f9046117066d182fd1b3916f62e086190b7931ae09488b698d315d41c64c6187d2270a577caef0ae6288219ac08f01aa0cd234ac5fb0d2a03e262ec575143d0cd616b859d0669316e14288fe98af0ff47d44c518ca610a2626c1f51d9d310606a8390987319341f48f86866b3f1c19a4bc787da0a145e34c3583ea3d021ebc3d707a203a479f4c318cae10a2615c6570841045608a8334984f0c0417f8d96984700c41644c1f84aa048a60cc0bb024530562fb85f31c59121624282e2982303bc07383809807355464982ff1a992fee6868e6905fa39ea5f1c6370c5e42025eece2f19aa0c0470d4b678ca62d9a5ecc4e115152f5602281528ebf304c2df46fb99fe343c17d8cf28d773b443ac46b9867a011417943038d921aec81a42a987420bba115c3030df504263af876b0d721b3c115810905512f4e05b820497970bfc1808e5c978f3dc477b8372939325cc4e5856f139101fe00d807e96cf2d9c2144bc38b3616fa5dfcf5b08512eee3b1874e97732ee413f826713312ee64c58273134d2ede4e1898f04da26725dac5750ae627525d9c3391e112e9600a818a8c2f04e430b4b9fa162428a274c3dd09d1085e028821696e3192485246e78a161b9a5b7c6591f652d6e0958fb48ef3121c3bc46b782521ada33cc12d0cf115ee236857a969b0a6c7734b37805e0b22596c4651d852c9e0cd9050963704ac7ea4b11825a3d4257ec3e51ed11096207842495e30a5c77f436d88da0db20bbc19d02ed2b96018904684a309e412846eb824e1baa159c2b31e5d1cfe09a873e8da3069c36843738cb60dca56fc4191d392b0e22f8b1082ef0144263817691d30ef4195486d816a033a244c4870912191a434c48d212521960bd90a687ab03941ea47818896110c25b4779899611bc22c47738086048a39dc13702ba2e7a39acfdd040d1ca620e809702451b5609c82bd092e021a35bc3e11f0d19f628b84588cf302248108f2a8cef022c28483348bf301941e2832a8af700c45d2405b80b606322bbc509217113a606e8729084512763299032890718e408f826089030eb42c8447f8ca62b921b8c37102ce05ac583437188fe2df201acf8500690dbe1b7820f04322f621b7cbeb04262f5a1b6c03105890c7e08190ce85ef2d341968b5a809f316c1d98c68807700ec856804e842f0664099c0f500e9013e10b804f00760cb41698b7302662e7417b90c917110bde263819d00a2116c159802f05ee2eb48598b99070a3cbc79386d30dba1b5c12587010d0e1d0c5e7807509d22ddc1f3837682670cb45b990c9171200bc22d8133063e0b12099c4c7033a0144017813286d719dc162431f85f20bec18090c5164d0bde159838b0f023b4479742179752013e1698217009e05a459f42b780d206b2027c04f098e00ec1968217044e00b41698461082e106420e8327064a0054223843f02d2057415b8f891642139429184a506be0b1405182d98dba1a1c59142b780a21d0475a8177035e054c586404f80760cb410b822700d22f4c02781ad177e0cb447c90cf01ea) (ReplayFast.packedGroup 6 0x111422b858aa20f11e416542d188f20b440088458a20b11c42c550fb857e11d487d40e981d2008a881c11b07b13ee60778fb8a203178c2f384589e4b11a479250ff83722f5287ec4cd099e0f4287dc4cf08b114ce0d58b44899300bc6f386ed05890c86299864680ab1054208805509920c8287cc44709f5138e26290651d4e138a6f2d0651bca421a87bc395189543be7758c009e3f068478f4ed3834a3b4a876cea90aea3b6a5e6c05d00662f326f3c4150822379a875c38b210f104420790869e4b0e241638f2521d31044209854d057142562088413071215343ac8f250571419620a8411098a0c62749c415082641926f3c0530635379636f871c8d2f00f416e4333870a15ea047c08f066504d609a8696997715f42c1867c993f0a742d28646993b019c84a4895808a2252255c4b109561162613c011003a020a459ce9302ad224e6f28de705fe32ea2e0c893184e170244ac49705e5224e6518c9d05f6327a400c447087e12f22b7c56f112a22cc2b9880c8adf3174449856f100131762b68c5c8abf158c2af86468b4f169c3238563073536661c38d989b4f0e246d350e395a228542b78ace946f12340aa4253946e094a86fc5590aae191a819c12b0caa40cc15650dd82560a0c1554fa582563e9279ec08f1e793d3632d8f4c8b3f16842cf8458a06b13bc81a50cf8cd23c1a7bdc6651ef6167c2be85d09f2b04ac7ca80a8a19712bc86550cd8cae40da865c4b5010d1ace251865101123c043598af0a183194481b872b0e5a1d8c3a485b7217f188c2954ff38a1602247f950bd85de2a5485ac4930c8d428e24484b69d130e141c58e88a143031c060829f1eee048c0708fc8a12704e40e14fd39fa608d2823c04305e141062858eaa949f09cc13f8a4e9ffb04ac1554bbb8942142c5dd90409d57194485143338a1a0ccc75581b69f870f8c1b38e849f5b142432884a10a561d3c3aa870f1f593ef67ca80a69f5b1bfc08a4be588ea2f9427c437b8ab60dea7c7c449096d30b67d680aa97772eec295475f92d230b44be44b38ebe0ab2166c037059912b625684b3010d3d6e2c286149ea319547a6c12f1f1d3b0e25884ab010d3aae37f86b49cab0dc416944d183521342355c6572181121e24386aa92bb09b44ae4a7194e23d426f8cbbb0b6d37461ee8eaa9b5f06047a64d9788da43a26b7c4df219535662868fbc8c3316a430c4c578bbe315a6aac5af04652f5624b8bd49767134c5d94d41852e3ff253cc6370c5e121c6978a790c1d29065208d411511290611e8249148135061208a3094f3162486f4a3ba17a30c2517ca3b048209245174a3b947608f453c4d2f8a5e4372696cfc31db534a60d18d6a85b30b641624d1998f235024c2c985028e2592688cd11034606746b74d119a5e065c68c46a582da1a943644a67950e299c135895098f3344463c4d17933a42d447c4d139b5e37c46aa4d11834a066c0d08d1298f331e468b81971a5931e60d18d2897c70fc438fc71f0dad295603283cb01e1190e68881991ab1135672a8dd102ba3652013c537004d024e0498f98804f02c40138643038e0d3474e8f5b1b2e135452a8be31d8632c226ac491208e13525f1c3530c87009c31b862f038e190c5f1860f0b0a31e431e8221196208c483d4e7d9cfa08f41248a488c87009c0e386450c6e190c31784cb21260d2485f85211d3a3d6c3bc8f491961424e01384f5038e43741ac8cb11eea424a6e9c26b14c932be65790ef02d2056c6e944d58c6e18bc307858117c6071c26a907aa127147c31e813920f6186433e507b8922054226ac6450c8618bc31e8d0f046619f424884d503591a5e26486970e7d1d5e3ab909a9b8b07d47b24093a126321a013c2af0126009c0ed851f1b8937560cf8d349b8b42448614cb39b8a34340b08cb29b8b05ac0af8dd49acf37146c58d67194937166e28d6702b232ca6e2ccd502b637126b3c16502be359a6eecd8b1a7a06546ee4027861a0c4c83d8027214134a60ce81a51ad9009e0de81af016217bc10580a3219e009c6948ca31906325c64e845b219934a6642875321c5009e6db90931a5243c4013805102ee1abc34280729a53056c0b487531a51424e6db90ed033a43c283dc3130126433c7cc4c87990e06740d18c969f333e646ea8daf02b634327cccf99194a05746594f9982d243aa529c4a3212524ae4958a529d8b1d5c7cc4d3999120c0469c4e7d9522090451a4093855e024c31b862f18ee162430881db0a3e4242647cc8f05f632424e3c30105fa39f24cfc99f062e271a3abc7570a51264602a907a91f7267c47d826b132134960cf81931a49257e762909681270d2463b8a55012a1624222844308820c1c32286430c7a433c0658123012608cc78c80eb12be088a683c38b070a341a657ccaf1942057468450f59a3e056c6944dc782ca056c6e34d6982be35a2879d0f31906066464b50f3990a06548714c85990a057464850f19a3e058c68850ef9b56058c6b150ed9b6e056c0b481951a5140065d1846d006240026d8c4691b6143ae6b381631b5d35965d18fc306d935761c4875a996335746558ca3192a058464c4cab9956059c0ac8cb0995732ac6694d5d9aba05ac0af81651ac935766e18d5d02c636226e1c16902b6370a874c46508be36ba734c46108ce11b473450e78922054a655c15d1955)))) (q (q (ReplayFast.packedGroup 6 0x21ec43f886710d619242b6841318f907c60f882c115be1ec40f890f110ce21d4157888083e30a4c43d81f110e210442ec8643022a31042ec8411052621ec43383e50dfe0d4443c86290d8603741ce886a8dff219c1f282bd0582215c1d0886b06ce0b5c2158e70822b0d5c1a9887910ae454c31487130dfe045473a4c418c860cbc0f88c2b90ce1ec41ff8e731fed190e43885d9082207c4149887b057a0b04431914706960d143f4887910ae142c32884a10c863ae2314c651057a0b048a986290c8716642cd8df710d507c643881f110ea30ac89181d710ea21ec0f88c2b0032448c4338dd1003e074c00980830faa3dd400f824b08a2063c15e82c10fd221ac0b9907f1036051c6da8d250c8530ae2b7887b057a0b044338dd110d641fc862881a8adf0f74433442186ce31020f8c56f052621ec15e82c10842219c43a887922a621c43c98dd1081e0f742ec8f2b03e221aa440cf6f224510868b7888108411fbe284850d0fdd222611f8ef2910310542b7829310f60af4160886710ea21e48a988711ba20f742ec886b185607c683f872703e2206a210c56f052621ec4408887111222142078dd107ba17642dd84210b361cbc314850b0fd6431400c516f857a0b041a491630c7a43628b6c12d1fa133e66768cf905f634228b4c2491ea13afe25382411d7d458e15e82bf22d11ade32986b6a1eb19445dd50459eea08ca80ac27f048a0dca5e3c2bf05821ce482285d522c5200e15e82c10b32166c40146fd8a1a1bf244bc249178d19b63368f0691070af416085990b36405240ec4130822225a2ddc2bd0582207483f8882893b194c15e82c10b7612742cd90f4a2d7196c32788aaa2d3025c1a1516789463ae28b2c291052e00643f65163913a3ee441f51518a12142c44391470fd94016045808922a13ff68028ffc8d7f142c44440f9824e036c07c42518d7e09428b0c7bb185a1e528afc11f0c8d200e3f9907f100545762a081e0a2b7038c12e515984322e8a1bcc41308220de28abc523065e0d828aacf752279454e285850922a31fa48a38862a29f433c89150b78cae433428490b6a29b07840ee82a10031452e31a860ea1eb20bc83f889aa04304b48108f86a1e30fe48a5484d894a14aa00cc01903962132794c651011614242518f2890bf0afc16088331f72217a849d0f102d243d280ac82520fe22626fbd07f103522b63298420803300643c948a78e923aaa00cc84d003240522b7c56f114e195c456456f8ca2194c45144d59f3232bc2fb90e080330abc0e681c508aa008400c844b1e0e18b4315866909aa06e40aa902b0462032410344d58c5a08cc84980c908aa110c2c580210ade08146fb8d790f8e1fdc406827709a9405680a884ca2970afc160909ca02b451c43187b10116073443c8509038a1f5480a82af10fd45268a483ef07da22428a4c7b507d21eea801c1a5200539267248e4d070a38e21fdc3fb202d448e0108019003e004c89151478a3e0af415f80a106854516714830119a1450e43387b11ce70d441a5886310ae39cc73ac3a110d539ce80b887108aa0aec15e82c106ce0b5c7388e5919ee0e2c1808e751ce6032484bc5cd2011405e07290169d770bfc72d4e6981423aea6cfc3ef129d356613690188793191c1e489e894e71824301864692bb0cdc84b422b8456356249cc4cb099a191a496c93912ba24b41428a7292bb09ac4ae41e9887e07a26cbce691b2e367c22d8d9ca28315f42c1845881330a7c04c8065024542163319084a27f169411a4091812e02441944c51848227b23a6c12d18a114963a685249ed70ef405f43c389ae0f0c1954a43866e22524f4c55f07010c9e030833b064d1d962248441096d0f161e280ff0805187e2a384be836706cc4aa43b99d9e3dcc1d741b38cb63d643938f6b1eda3dbc4e18a6b2282290c13e8a21189a2b6c0fa87151e1a08bc11881450c6a44fc12f876501de05c44f48ae303660d9c30f83b8a2831ccc367871aa27f09ac1308a6aa27b1694119513b87d60c5a616c12b050201b4616513983ea3dca7cdc26b1f3541b68368ecea26f10fc22785928267014c09951358146077a899c38b166d3f7e20d8fdea2633f74104509f888213da085c1bf02a502ae235909e814b029408580aaa17f194436486cb0ec61d2485f85be9d9b193c06d83e71d9944be1838342a25b10f42248592974b05440a7844717493d1e7a38f2aa257150427e4f0381ca315c1fe8f03179b2f340824f27830e017c793512984923bca7dfcfbf0151449e2858657216e4332871c44f040e08c2577d0e318ba2bba892c0bf20fd448e426884900454486251816ca23f133c1954d3588a6111427f4d219a42064c69a445788ae088a88ec1a51a29446e88d89c304da263a88dc28304d229aa6d8c45f1b6101be0168143209e01ba88cc46f09ee445e223843f0971424e2258443097137a622684450971352609d909298330a7460c8f729a2334446f48d9f032a352288ac2791499260e4c1899d047e270219ac50d06693fa681a860e97eb252456883ed15952e767f49052966b2e7459a816517e9444e237853b09f13bde8668ef721351c5e1f180dc87730f941dc470d8e2e1c3228ec29f0a3a191a888c07b0209443e24582ee81d303b4074510d88ea13da885c4131295442607785eb04c116e660985b888af) (q (ReplayFast.packedGroup 6 0x43c00987d90fc6090c11e83e90f8e1f2c7b3913904da1f3a198c10f022a0be400984550886114422584bb05620cc43ee8243047a0b843e387cb0b4a44e408387cf04da1f8a198c2b10886114419883b109f20dcc45543b18562110c225811505f212ec22883b109f60dce8a682e10886112c08a82f909760dca1d8c10f0026090c11e8807104a0e3e2d2810686e7045415d82bd0b82067c0d080b118050cc6221810f08a217bc14184f905c20ac4087864f0886112c08a82f909760a4400982bd0582228c1d384a522a2138444c8e87211e31ec73d874b071e2f1a170cf93021d045608a82b18756004a08ac013022a21848a7801310b6090c11e87fb102e3dcc0fa80c910663dbc3d64115875a004a087d14f0025041e32e908081a7321c64940d18c6e1842035c3011bd5008634582e0803f15cc1229032803306e47ba401380420be4087810710f6007c15882bb00260afc160883710ce1e0c43a83b11f7215bc1d2886b022a16641988793025a1094395870f0e1200641c887b10806020406880d31cc2353c017806b0ce61b4c162846907190cc601083a5022a21ac0878875076215bc43d833100321cac4564019820e20dc071801910f616640878875076215bc433870f0e12108440d8c350ffe15cc1c643318042028c43d83a510d6166408a810f10ea0ec42b7865305820afc08388371f720be415d82bd0f62100c35b8e711cc2340c395803d009a1d8c234845f0b6d0086087810710f6110c22882bd057e0b041fd8021106e21d41d888570f623ee435b84030e660cc4367907f10360e6c2cd862d076a12740c884fb03ae448c1408372893b3f8400c40218032041c41b9027021e115401082bd05820ebc83f80c904090fee087887b057a0b041d790d920fe165c43a88570f263afc40d43b58032041c41b85e1021e21d4433887b0faa1844309856909e63d74250887886630ebc087c3a110f60aec160810f022a219c431886b228e0d2c1a287e910f21e0442b865109422eec731838b08563a0a087c10f022b219c72283b0821f043c1d48856821f043c16b886a821f0cbc00c90f1103a21ec15e82bf058239bc61d842b1ce2219c1d883e5076a0454615401990fe006443383e3076100662dd83b10baa006422a84430b16219c43d856d0c520fec087849d0662192420a85fb0ee2175c39c4629885631d22ebc3a110f61664435449d857a10ac73c401990ce21ec2b68649093a043c20a8107057e0b0441f916511063ee444e85d50bf61ddc3b88763178e31cc28687ed049200622ddc5bb0c520e84142886710f615b41d4842b10ce1154221858b020e0aec15e82c122863a143c08e670bad18a633791228b7721d424ec6290c861bfc43d85bb0032127443383e9115a1cac3b1824918e51c4e1f483168b77190c314887b10ce12741f488ad0e561d8c2dd86ff18e516ee321862910f6219c24e83e9115a1cac3b185bb0ca61154221858b0dfe16dc7ba816b02c232d237fc2bd058241fc083887b0b2e16644018eff1075190e43d8867093a0fa4456872b0ec6190c40d462990f6219c24e83e9115a1ccc36787271e1a1cac3b185bb021e041c22a8021057e0b041059015003218a410286ff0fca20447dc88211dc21e94807915a8dff166c11d8c728c5321ec433849d07d222b439986cf202a448c00c8f070c5a411224ec5bb10ce041c43d82bf058221147dc889f07ba22b43958763093a18a4123880c8c5316ec43d886705820afc08388451f72227c1ee88ad0e561d8c24e841f08aa110c2c582bd048220bc83f889b06ce3a1406484048b7721ec2dd8866821f219c43d810f0b7715b443f410f8c5221d443f810f0763041c15f82c1106e3ee4438410f90f6219c1f488ad0e561d8c329810f228e18a41d885bb068e0d243f4887922da1e4a2ddc4550886162c43d82bb057a0b0486c859710ae10042db849b1ccd043e3148867020e21ec15f82c1111620e44438fb907d222b4442872b0e4e1c3c3b187150c8616ec2cc83670722043c78e46438b36090463946298c520be443384550886162c083887b05760af415f82c1106e21fc4318fb90ada0d2c438878107c610ac733462990c60d1442b45d790ba0d9c42f43fb857e10ac740439d9c6e0e2472342538c6a18420f8c249062d041e43d862908aa110c0f8858b057a0b04083825307f6219c438856d073a41fc435842b1f850e764338629020e094c43d83fb10e2206c2cd86431ce9094e08386290cde448c136887b073a1ed42b68455088607c42c582bb057a390471e83a919ca0bf43d641078e260e7443d86290f761ed437f80190f3a448c2b691490c92175c3bd87170f3609dc80c85fb020e094a3bdc39d10f618a43dd87b50dfe00643ce912302e61e6c38bc1d303a21efc81187888e2721d438990170c52115422181f10b16092c43d8021003e114415e82c110ce21c42b7856d0dfe374400c886b031e41fc6f782091c0209346f94713857e0b040f88401211218ac43d862910ce21d437f8f0722451afe3f786bf0fd51bfe2eb812f1ab1190e210870d0e2d0dce11f83728c5307c443f439d83e20e742eb887e873b07c41ce887f07de219a1cec1f110f60af4160887f10ce192413c856d0bf61dc43bd8f0d0d7a1b3c375801922461fa47e787d503a2074c3c98879200a454c5788df703e2) (ReplayFast.packedGroup 6 0x4f409d825d01c604e46da80d7012a09cc3d587b70c9e08f415386cd0d8a1b0c7868f3d056a1dd41dd42b587c61eca139c26504e60fbc1f3888c84e704e46e58265027a04ec12e80e3081104d609e813b026a097c3158f06826b04d40e882b5012a09cc0a3813d02721f3422b87950f8a07946dc42b584e61114229813503ae074427c8095027204ec0a382b5012a09cc09a81d1088a114c0eb84f9028e04ec09c90cf0dfe37a47cc819b1b6d09ce04a82730a161114229813503ae074427c813d027204ec24f826522b608d440f87a3105a1f241f3828d0c9613846e78d9302ba135224fc273088a114c09a81d703a213e43c9882d0f921c6c270849e8a4b04e409d8db51ada05646eb449f82724032139c44508a604d40eb81d109f2025409d88af0fbe09cc0a38827046a21040b982771ada190c0ac8cc6846b04f409c813b04be18d411a4273827a04e409d82731082456c3de828d056b36d46af81971b9d09ce04a8139027605cc13b8db4826b1e2c0e981350f2e22bc867809511621acc3c9882c826b1e2c0e98135088a11342a9813d0276154422b880904e60a2c420915b0f7904d63c5866f026a0ad424f855108ae18a226ac5250bf90ad604a850b0c9a04e4044812d1fa23cac80e903b07b61e340348fab014e137c34684d50eaa0ad23c6c095011204ec0d684df1a821e347fc878f8f261e8a3c6c793103d0ade26f82b68f1702540d787718cda077238dc82d04ee203a37fc139027632540c98ca88df3456c3e14643827204ec6da815b1ad9127e0e9849e8c5304f409d878b04e60a2c3c6915b0f0d15be7ea81ac826b22a409a856f100a115e86784568adf04f409d8273051620f48ad87b8826b04e42b787db03a6228409a90cf114a37a42518dcc826b025409e8139028e04d22b7c56f0cda22822b7c191012a06bc7654553a19e12e2149c23d026b08bc4114095812a190c43940958fce04d404a81c71a92072c14986ff0aa61f44418870f04de009c3fc45538aa609a4141827b1086009c3fa45538f9a09b413387e1004e1f12149cf930fce04d40e58848826b1e8409a90cf0f3a126c2a38f930fce18a43c7884f216e214209ac7a1219e1f9c37f87a1027a04e409a865b20a21ccc36782930a463bcc1218771227e154a149c13d02723bcc38d8243227e154c41380c90add04d63f386ff0f42103c314878f109e20c4096808b05261e944288657219a1424393872d1efe1be42808749200604d23d2c7e70dfe20c409e81c90fa21c3c13787f90b0a088a3d0c79d088a1134623479d827232c23cdc4a30a551e6609c813b0f31115e09e82af08ad1e6635b90f3033236da3cac7950f8a1fd413b880a8f2b1e5413982890f991e563f0826f10851e4e09e8789827208ba3b8c13d027208f41178827039203243b846778192154e11e87f08aa304e4870449fa19e37a215ac49b0a5504d6054813d027204ec28486771b7a3e9c7d0852b056a126c22d849f02c636dc6ad81350aa2154c39c47838c9e43723c0c7b904d620f23bdc78f0f1a09ac3c34777825e31923b8c6ff0e2e1f443d5827510611c5e38b879904d61f3238bc26905021e9a38ac12b21351c3e3e8885304ee20c2386c24909460b8237fc13d0276097412f811b0c6e352235fc04b09391ade09c8673a1263214641456f847a15ba321c7e7088a114c09c844d0276190c0e781c709f61f4c05883530976024a321c7e70c520ea43218c2703920d72321c8550f2204ec32181c90fa6012c64385411925190e1ae86298142147c6a445fb8e1a03722f4c44508a642622ebc4f3035a07547ea45d58bbe18422ddc6cf0dd5099607782648b3b04f409d8f648adf203c7cd87a28a3314640e1449d8caa3e52225c4a3089511563168f068043008481c4451872a3e8a225c12f0a120b82221c1b903b510962e285cb0c8d108602e8fb687f7168424c43b584fe25521d8c0130bca17a425543738252049c09288dc84cb04f409d85eb04c90d860ec854103590cc6198827f04fa255a198ca25050a2452170c6591f150b0623784f6821f043c66c82ff1c71043e17e82fb19c1006623482c68027004c1d588750032043a15ec2ff1c25006600c8f4c8577332c17d8cd285630bf41808e20822b432466a4019803204540099155057904561588115021e04bc618872d0e92196415d82a10032077c16091630a062132160c01905620454087812f18621cb43a4865905761afc42640198576045417c801900260eac16042b18576006400983ab022a0be4158913d1eea0b068a381c706c10afe2ce8420857b0aec087823d10510aee009801903923dd489e810f047a206a158c0130756043c11e882480330aec00c82bf0662043c08a8013056245ac121823d100e209489e8f75039e1e54064804b22c10aee00c8331021e045400982bb057a0b041d382b11132090c11e8807104a161489e8f751122451c0e788870f2a0b5c0258ce719fe0e2467b42bf80261154221845108960eac3ee4019821e004c17080190fb2090c11e87c70f96169477f80c90f9e3dbc3cd4019821e0a0413d8269047a0ec41b985e105820afc7dc841f0662004c1da87f30f4244f400c8ff0876b19942c290690c210ec63fb80c90f510dce087812f00260dcc1d88243047a3e44406882f04d244e442243b1821e04bc1418f9086e7))) (q (q (ReplayFast.packedGroup 6 0x320456547078536105c33085e10c2d07b639d81ec8b0f3d04498453f88aa3bfa190c53f064115fe2c3857f0525098607785eb214e098435b8eed1f711bfe7738a1a8df311c42c946bf81de17ac81f837f04c11ade03384db03151ace1038d788d1f382c70483851c0519fe04f8022830717f40c19083052519f6226848d091619e602380228cef177c30741098caa007411f859b0211190e31e862f0ba118a63478eaa8c2f123c85a45fb8b7a0e343838760857f17ec15f4013802645022fec01320690b4600982d08baf004c7f4459f80264402074c01301d115be0098ffa8aa7004c865455180263b0a294c0131ef51496009859e89ef004c85044d5802632ea256c013095912ae00984aa890f004c78c4459802619f222bc0130ef1114e009903c8897004c785440980263f221f3c0131e690eee0098e8e86c3004c7af418580260612172c0130c2d0b5e009875c856f004c78d42b5802619fa153c0131db9021e00980868047004c011429380261162115c2d7045509ce08e915e84cb04ac156424f8492112a11ac12f1ded08a60458fa483d711c424340f981f232aa0dac65b20a102ae01680aa82eb11a4899417388da36c20aec1a9205104d600981af012a3dda08cc55b173d03e60b28dc280df027c172401d8caa2f0a004c009003a06d2004c0091032007409c80111bd24382008c1392279002608c8095035e076c204809502ba05d409a80f90146007400480f3027a111409c801100f6051c6dc8d5f1a4e0794037846d0a49057600e8095027204ec0ae4135823202540d7819103b50466204801d012a04e409d8119026a05cc0aec1471b6904d608c80f903a2102400e8095027a04e40a38db903ca115c3e241198f2603e40e88409003a02542228139089a04ec3e481731b6a05746b6401d803a1f4c09a8523003a046404a844508a610240b984fb016204ec63c8234826b0464058801d10ee151c3cc87d2803b046409a813b014604f47b28835003a099c3fe80c90011046608c8849027a04e40f5822f054e00220f5c791012a046407c81af027607ac77986cd0d1a2c6c034836083d7102413382690f22025408c813501f206bc09d879303d6051c0ec84f3035a01a458d812b0d12140478686cb0eda186c15641eb812a022400481350f92208c3f884f307fe0d447ad88150d7e20aa08cc13501f2197c78340f9826a0abc08c408da19e287a004c7af001219bc04a80f9011a03e426a81ea81f302c40f581d503a2002409a813d02763d941dd822907b60fe44248877106a21bc7cd826b0d9a1a4c07c42298272438409c86b701ea32ba0f5c7d3026a04f409d8f65106a02540b982b6836b151c2a841318cc23f5a08cc095011b06bc0ef400987ce212408c8009052604f409d81351eca1e04294865b011a06b40da81310f7906d61358834811b0024046826b081102360588009027a04ec09a8f650f4e099c3cf809502321ef428582930f0201a4046877b035609cc33c888907b63d6c3e041b18d9a1a3458d411984ca0a4a046c293023202340e98793102502361498119001204f409d81351eca0f9c0d8808d0ef506c604a81af226904c604a850b09be3dfa08cc78f027604d4004813d1eca09ac3c9880e80131e4c40c8409052621cc294840f036a025414b813d02720ad46dc824f0012142c0d881311f1a04643664131826a09941578850801304f409c82b51b7206d41278095052621cc294840f052e002409881b70d6a046608c82291b7504c6149809501120072046c1d11091007642481d10f21002609e8139056a36e40f581b5012a05d44398293003a04ec00885530112023427b81391abe064409881ab1a4e00b43c280088aa73e3478781b68a5304bc09681290f5607443c345259d5a3722149c7d3036a02540b98408836b0f9c42481b5027604d42eb84090a4a09ac0da801d027600443de829309be13de5b181ac8527025428587b9025e1d5c11e878e84cb04ec2eb8134836b099409e813b026a3d9404a81af0fa21f6c0ec81db0e2e196c14986c51e1a06d226ac13b026a13cc2b74409827a04ec09a8f651069099609e813b026a3d940c8826507ce20c438b852487cf0abc09a426584ca0ade13a852482bb05742a98de0856b051c04a4265826a149413482af0f5508d609d8dd51aed04d61328135032204ec69a8d190162309a09ac23504ca064409a813d02760a0c146870f22b61eaa11ac265026a04f409d8853046a09a414086f9108508d6132809502760ad40a3882d046a210c0b9864319710ad6132819108a604e409d8d5f1b6a065c6e7911321c109ce36587490d9a1a3404a813b0a520adc58d426584ca04d404a81af07ce07640ef8135012a21f442482b50f22193c5ad806904e50f9e3e981d5026a02540d781db026a02540d7844508a604ec0ef84f7016206b21ddc445089a0d4c5ba41b5836a0d3c3eb42b590fa09b441a42a7848619da149c13d02720a9c7c6829284e704e409d81ad0a764382132c87d027a04ec12e80e3046a04d404a82730776051c1f387ab047a04f409d825d01c6099415a84090272370215ac2b50f6d127e017905287cf04d4139828510910eee40982850f4509ce09a80950776051c13943bb827a04ec12e80e304be174c11a826510261f2440f87a3024e0f9c76682b70e7909ce09a824b04ca) (ReplayFast.packedGroup 6 0xf341c04811943e0924628480f9bba203c0ce8d28901f34540cb8d2a901b43847cc81a1034a424c6414805839e151c2a4819103cd07b67e582f083cf32c40f6880503ce096c3ec480b95422a9c49f83ed10132a847b38a76900b32c40f68804900f17043e081a30fa1201617281509007064488d8a4d04ee2a2a3ffc0470add1ff632f860e8ff7114c18f47f984f60a1c144893c8fef29dc7a68aa08feb16a411847f380c606323f8c46f0fc91fbe23784fa8fdb1d8c38c47eb8ca216fa3f4c6530c922be2236c46908da35bc6d947e780ba0d0a243c0cb090d1f9639d84f882af3df42e885a502ad1f8e241901e8fc3122479f47df9f4640ba3eec02905e91f6e2418591087a16c23ecc761029d1f5e2d4811e8fa31f4464783011a951f5632e84188fa70b940aa47d19a8a351c17f8c8c8f9f3f7c2d58292847708ec54847cd86020bfc72c8e5f070e396a27fc44109fd1f2e00986428f9312243e3c3111e7d0bce30b82f28b5316b42d482928f8b135c08f47c3998e380c17e8e048f832fec5e58cf105f633f2035c8930f8201ac65e47c185f60bf465f475d8eba383a3d8c5250ba1043e08787b11c691efe69c8d3a8f7b1ee431a81068f77051409b832d045a1cec149475d8eba394a3dcc5850f6f197430747b58c6a18ac2e847ab8f6a1eac49847b585060a044a241018202013a3d9c3711dde10023d8ce3f0602336a3d6c60509051eae1468a7a8f53016404147a780ba020a3d2c56f009d1e8e05b8022847708ec51a47a18b3e0f4201dc1a300751e7e12a81ac8f1f1e3c3cf8d4d032a37b23cfc197034634c23cec3cd04e51e6612d818c8d4b1a94156479784b6063a3cac5df01e10ec614d83b1023d014e029803a8f2725f4477896b112e25e23c8c0eb00451e3e68d8da5033a35c2073c0e700451e36032832a8f1709a47c94787853a013a3c2d0a7017d1e0606180cb02691df619185e722060d0a3bdc46d18451de60dc86b68ee70c1c22847618082013a3aec16b19c5105e20b80fd009d1d6e031804e85af0b5c160455988ea314c89b85570ab20c8427c437b8b161cf42ab855906f51cf67c7858a805300a43b946178052185a190c029064110960148424813300a404c473b805224e21e4c02907911cd601489e88e3700a453946478052307a275c02909d518fe0148f268c6300a4898451d805214722e4c0291831169e01490a48abf00a42d3454d80521cd22a2c029214513de01484f680b300a402c44898052157a241c02921bd107601490bc883700a445944198052327a20bc02910d90f8e014848886f700a42a2437180522d32196c0291fb90c7e014902c862300a4818430b80521df2172c0291e910b4e01482e4856f00a415b420d80521722091c0291d8102d601480b4823f00a4323404f8052048a024c0290ee60bca01dcedb005a415201ac449088212ea014c32d063e0dc4169832d006a2c841f1830b023e2d0c2358419009200a41068159161a12341bd871b167d00d620c832d009e2cd420b841b006a0ebc580831100750f8e196830b009e2cd4018802d164200d4580411f865a047c1f144198b660124196830b21662cc472a85cd16da2d0c59086310a9a120a024c32d082e106c17c8049075e17341f1c03b063f0c7c580404985f2105c20e906b00910cb60148165061710642d98b07041a0f8c39d82d3061617345b68b8f175a2e24196838905fa439220cc4170c7e1cec169830b2166106239dc49b00762d1c18fc04f063e2cd238dcd2d0589120e01884828e1f06e40d64639888212e21f1d0b3173100a65be8b19082e106c01483af02d20f8a014d0b317e600a410685b30c7217341858b6d17fe2fc45f7854d05fa357231cc16905a518c65a18b3107122c822c6c249125d161e18984be8a9f11242c84483841a2c843ad8b4287c70c4c169420d841a0f8c5ff8beb043e2df21f1ce5508e208341f1836f17ad0f8e10683e304262df220cc31321b10f8e1068bea86df1734803420d86de18fc72a84710b9a3974106436f86de2eb410d8b8286df087410c8c1a841b3a641b78b77041a2e0a1efc19718850ece24684ba870706e40d381dc86f714ec78a430b88361074185910e865b15342a78b99218e2dda17bc5871289089e124858c823f17341898f62809f0f6c31c8631082e047c20e804f07c6184c279870f22220d7a0f2c5990ca2459a027c3df082e013c50d80c90e1d013e0f283db0c7218c4027860d07c5013e20c841b06f6079420b841907be2b744de838305ee013c1968227175206745b9404f809e068c38d438383ca105c20c83df15ba26f420e8f13009e1c6c0d08c090766303217bcb6b168e2d7c0cb83b305ed07961ef83830906105c39d81e5147d1cee31f823083cb105c4de8a6503ca04fc5bb438388321074855841707be2b744de841b070604fc38dcb9507662e621efc70f0192106439d83df083a1cf43ae8b8921661c6c5cc90ad065a3c4c1c28ba916e62d1c0ce89b68ebb0f6c31c863121ae3a84306473d8e7a0f7409f89ba8e7b04fc4db473b94320f7450a43e3882e10641ef83e315b91c6e20c8b99171243545ca43e395d20f8c56543df87be0fa41ee8ae287bf2b441ef8ac88dff1bfc510470f88321c3c1f0c71b07d60f8238dc94d07ba252238bc44f088213ea005c00b17151c3e20b894f082e)) (q (ReplayFast.packedGroup 6 0x206a484c50b0a1224221fdc3fb056d0ed61da8a0312260a1451043b5876a2a2c1458932876b09f41da4929925e24ea48dc4cf0bf1246621e8f82922f081c74e854c921f222c27e490d8bfe0b9415a46678cce19842c749038bc20f8a480c9b1094626ba47ec4750e7617fc27c43fb82960fea3e7ca111e9a28022b3c56720fd1e763ce87ce904702ec411820291f7287c25384a314252246575889091ef134c19548f38cba1742478c21d0af51f16009840489a7134c3e248ef94460c5c50241e983d24432459c4190fa522c61468281141922be21e8b1c8583227c16048ad8cba1ec2431c863133522ae32e86108faf0a743eb48a9a2123272452c4ef0b52228e013871a8413095458782088897169422548a19d9e3dac83f489f888e10fc25d489d87d60fa44a2489b86b20d0c44ccc9d221241f231cc4490c71225e1428a4a912724a44ab826d1269224655284a3154522364a884a312a5222e23a86050e7613ea444cacf09462b32443c43d21f12216227909e910729a42518a669103087c6b243b18cca0ec2414c3ef18d11fe6771896e8fd31fa46d143578ff20d5a3f4c27b10510b5e26682d687bf119c1ef477d8ca21fa228bc5170ef920ae2b2882a85cb0514172487f824a3ff23bbc5090eed21f63288f548c8f0a74323444b9a1e112a43dc9bd1e9a267243cc9df028e28c2438ca89151615b453f4227844e28cc1208a8c90df21bc438827f050a245a1f6ca8b07da24ca3c4c7890fe921de43b834f048e2a2243bc34f140521d6223801502a521c6505828b126d21be4ad8a9304fa28aa436ca8f051624d22b3c56718223b5a433cae71436091454248619c2e387c17e8cd090bf02ec02744538012114a42ec6650ba1215e49d82411235211630a8677080520e61358a5e8ffb15443fe47fb80c6063a3d9c41f0f650cd651889df150229dc19a8a7c8f9f0c4439a47b397ea0fa41f589548f2726c44cd823f13011d7e3e7811e8e2725f442f896a8dfb2ee43af435790c231bc4d343558cbe184a0ebc86d134507564d68f4d1335073e3b0815281270d5c0e781d50126075c4ce41fd890640220e7c1cf108a024c0ea81fd069e1fec0e781fd069e21140ea80931e9a25e41338839132907f61aa81fd039e21140eb81d50126009c06486fd135a24ac47f89cf06e2049c1248655094e165c25946fd81920d540e7884503ae075404983af1e9a260c1248c4d1e8907f60e7884503ae075404986fd10da21843c9809303aa219c42281fd049204bc15686c51e1a1b343978857062d1bf60e7884503aa024c0648713069f090c1248a1e83fb240414289d4839f151c422809303aa00240e781fd0f660d542d088710cb604bc1d3885d048625b44b08975069e1bf44b8485d8126075442287b3001207f42d087fb9e9a21c23d9c66501921fec7b985a50ba2030405885370f6643423fdc1d5012626f47a68243047a259a0fec8450126075400481d703fa21b443083a70ff608f442e897d10bf0a14477485d90ba240c4c4826b1ee607d44cc485d850a09b4479913911e11fee097886e83fb03243898243047a25f44b3826d1ee625a40fe80c70ff51c4e38989d11396318418b471384fe25e4389897290b717843fe47b38f663ce242bc84503ae073c0ea809310be0d3c42b8c4d10b9215e42d885690e325e413e88fe8b4316843de486f8cb63bcc18b86cd0e5e217a436cc5b13a121ae06280cd0045219e32a864f13a9218e4d9828511ed218613f827d1205217e1ed88fd0d7e217647d885b9eb230e4481485792ca27144c28f3c90a7326c6b28cd890a321440b2815f1abd214664d815919592136426884f909e36440b28ce0909f059c0b58c9a909b38346bf8169198d1e4e3c98a1e9093014401d484583ae07540498357108726f47c9899c908304dc420815f02b22c0a420c137162a056c5bc483f9ac233222d0c5290b42041a2bfc50f0a2215fc321483d828a0544172c13705c920ee4bc8f4d12d520e6057831e906f03a41e948359b1e337c0b48e4c906734740cc8d729063067c0c98d32905f1fe44878283123109d613a890e905b09a414089269057096405d8208905309a4140890c904f34dc6bf81951bad17b66ef8d3f032a363a076c0ed01d617b2412c3ed128112a66688e2902d2361a1b5c45f06d612a21f0c3e115ba2b2c1f2894e8b17120c2c544ff889e13fa049c541012516ae2d5849890470a6c027481193422042410c0090026183a40ccca51032330240fc81f192e066c64d481f832e068465c481d8416163a40dcd191a4206640cf8d769033064c671481794ee08f489e8a38902b322464c81a319a9201e0cf8d3c879b06840d18d36812702c4049854703cf034c403880e81270f3404986650322073c29b841909b2062412b8f72812702c41ab8355069e079c2a381d701a620542a382cd0125205640387f6902731e4689480782d605946898d1f033a35d20f3c3cd0cca06440e7854703cd024e4038895012507b601481ec900b38ec67183011ca5157e51787f6883b100c33b840a879b15241aa834f100a0a741e688951aaa107411943cd86aa0d5c05785370a9220143c383af053a16bc83f855f023e02f41e6441d8c6a1072402c5490a8e073c058835706aa0d3c4028093028a22540a8814f092a04dc22482e5002e1d841d783cd8736) (ReplayFast.packedGroup 6 0x44645e98d790ac612a20a5c29f008e0ea475e81a9029635e436380b717a63de450389890892046c0688a10829720442b18313095232c430486030fa5011e0ef83a90446435c02381f903ea052c88c840b074a3d0c449886d1099011e1d48223053e1e041d2804f1056011c45788850ce216c457d811e808f0ea4111829f0f02013c41580cb074a0dfc52080b721ae13d402381a9030a2c743c6886513d3295c254884d1af628aa0c2c3c51639011e25c8f570c72122c02381848bfb13bc27a89e90bf92bee28f835e951f04b46354a099bfe382a503cbd320363cec44248d1951e342a3ebccd719920e2466742418492090446845a98b521f5c0e08232829713d427780090b523dc42fe814b03bd1dd672187751bbd27b65288e6915f511864fa8a0913da0afc503445d885e19c20b9c46102e6368422e8d9c8f3b0e5c3ce4bbb81121272154c34d05512ede67a8d0105f633a25d6ce3d1c820bf467245458bfe18142a245638ac628525d4c12908512e96676900119412e7e49f8a9b07ca2a7a5ccc1051e721fea436c86d172b29ec5a64a23943a23245018235143516062ff86050b021f2a500c145026e288a4fbc9f7140209ac4884b8f812e424244bca7b151e05a45944839a25e0d7a3a7c4a10e9d0bde17b8839112e092c13c82f695f72f540a7907b00820d0a484c9091ed11df63be864d0cae2bea587cb0f023d19fe04d867e9717280c4998271149924961338924817b02f41a140d18c5e0342318c85f0c612e2653b827d127d094e31682529707099c532495f92be42aa2d5c60b14890b9e17385aa8f970b942fe45f98bf21f2a5bec3ab06c52de6827814292af11bc4ab4b7781fe013a587c2e50a4122965878ca28af30a7427a88a488d711ac2bc814296632cc40ef4b75801213d4043861096bf15948154b5b950a0f745414259809e0964103446182e611ac2308e6a9127224c5fa883496532d6c5948b5e96e705a45474b4d9a162d6c0b48b4c96d706240ef4b6389123d0a53dce8914f52d7e6cc8da094f7398c1c38e6a907320e453d4b5b9b5a369c6cd4b4d9d1a39941c48e82873b0e747284a8f9a0e33ac1c38cf294db3b1c1ea4a4f949e2a3c1338a6c968f28641ee8a1a9687070c0ef425f838e0d8a05fd0a7017e097a2b1ca1b07d6244a12fc25f04ba158c6084b3f8946149a59ac4a31e010f4e07283d2963b077c58e835e966306241af4a559e720da205ec0bd14a92ca61c583851b512c8605f88651dad1d3e293874f0ec61faa411c6350c7a19043af478d899e1e32102c82304092c760c48a511cd11e163c290589633185c149480b927a202a58ac21902ce0594587cd6519dd2c36641816b1a3d2c1e0a484f6960707d477f863504bd2c065428dd3129d135e26b8f088f2b054417285e10f292b264a48a1515a22b247708aca952710f4223844906d21fd23cac145026e05440a787d905ca005400b8794938f05940b58daa8df71bec4e38e5f05fe39aa490c0c1018e03fc09a804e90af177c201482d905a42c4499428d90ae092411e892083af0a340eb495b91d601b44a7428d92b62a4c146893692b70a0c140895a95f31ecc6cf8ae895e3024c1ad4aeba0960d0a524c54719611ffe3ff8104846f08dc50f8a0b047e27ca4f8ca1f140a08fc4f8423b80be013a024c0870c1d00a6014804f0092026c0114237847608dc1228a4895c716a4119401f94ee2a6c4708aa5153a007c50746bb8d7610c23adc05f0eb5261e4b789c1048a267203fc00f00fd218e4c38a1f0482259a3d5c0591d490bc605b854c85770bbc178844720e90ac63d5886284cb099415882ba952f0e5c1e447ff9c4e1ffa287c50f06e11f2e19d804e8a1f002428785110f952a3660a8e330bea38aa40fc72702e23e7240ccbdd034a1efa3f3c81f1031134e2698efc88cf131c233405780ae1f9a15ec09f1fd9099670c82bd199106c60d8826480c30184027480390062eda539c635093129ae01580311931297e6ec8e1a83f736bc12f81fb04c6008c08d8046878700541e14a579c3233240b48d80949707245ea4a358f0e2042519c059010128c60e481529457252453f826b14c1119e2338b2902851ba637482229447031416949d3894a274a509c2e5039d28460aa81c2934722544d149e98b52052e0a58232939f1f6c08f480f945e203a4e5cc891a7605a468a4987848e08e44c3415f82be342a0adcdbf02b636124e2cd891aca38623cec79d009d26be04f8fb0934f0f8c14949a39aaa0bbc4d0c4930465062628f818890eb024c04241898142070a0c3c1b9125a076429f818910ea061a496c1b91749201e08f86170b61057e0b2815f1ac50f361e6892d100e362a4cccbd9150d0e0e0588382833306646b54989a14e40ac20143cd925a0f3488e4985855e07824c0c1bd1e5d25d66e38d8c92db1d244b0496982b636ea4b2c299053e07624b0c4e10a4d255e24584ba928b19940f0420790be081a497c54703c124b669b8d7f0346383a436c92d125e128c4364941a0e62a2a494c26704fe29aa436c92914ae09e454b41db866221b450241d983b2024c0ed43fb8b4a0f9c1fd493d954e29dc142893e927339942bd8daa926b29ac545826b12a924ae550831714ed224e4958893178a2a3a497c92d094624ba495d06111251a9e89084a30d4e1d9c3f5481b98f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7640e080ed02e6082c111832b0e2e257c1eb83e1029505ce443871709be3af44c38155109a20ec3bb82150c06262410340ed81260abc38b8f4301da088c0b9832b8c06182445189890c6105ce4af83d713f903b6443871709be3af40aa87770c062624137884c8133079c157895d0c29014e4b280af009e024c5228053097e00d444f83a71f46026486781d90a6a13ac07689d31cd202f61e7832a8133024c25f83a71f462594057804f016a0abc0ec853509d6177c2f080f101322852029c09300a602f427e407382e61f4403584070b8201445728b7900e502f60298a4512ca02bc0278093017a0e9c32e86431f4617443c98252817b014c3828a4512ca02bc0278093075e0d6405e82af03b239a403080ef0796203c83f845184ca262c4c140bd875e114452186b907321c6c84e83e10bda08644808b951271014e5228965015e013c05e82cd211a028c02983a71f461372029c47b0146014c26ec1e71255014e09c809301462f542288a43092e072c3d0880511220f841ab8052817b29144b280af009e274c1668139017a19743da897e817b0b3423d83af0f1e3b3c26e856720fe009c62680bc89bb04e45ea8a430d72125c36a81cb09ba0a4c0ff881b13d11e3e16680a314a221243c7480f9bc621323c7c2af03aa1e3c4074a45812632c425f89d3031228d686781d893a7024c1ac48139c620e2471240d381a63444180881293a3355489e83ae92ff190c23d860d078a13743d84239848608e44bf497b95de2b224b8c7c71d3a1f822a7c43d0a9d21ee2e08ae513a11dd640d824b214e3cec7b28f2d01d6100c1f09007212e10fc1958775130e21ea1ebc5df07ad1dde1298231040e429c1f082190bda25c44bc896b0eee25ea4aec3c5080627a41e08fb8926324c44a14793923640ba176c01505da2574078808707a1159e2b38ece83ab1e4c0ea49319f2624c24e6cf3701de3272179c3af05e619c6338839a93331154119482f9f6624c2319c63320251c4e1ab882f0e2524ae42489a8900b202c421880513323e4c4e6487b92562f743df81a510f526564ca8aba9203240425389d28c6308b43184a2784ca262c43148498b8201ac3e887c1080e21224c5c5c100d606543e8440784ca170410e86fa84c342141308406901b20344d448f5931609c447a4a239f46070c0c48a94942b39a41ac49d18f821f447f5806a83d307a438b85b084df09bc13a478f9026034c17f878e91f723ec029c0531aa1270e81f8f37031a179c1e840539b563a2c0298e7e932b129c2518ab89283069468f42e1824e0b82406c81b125a2032494c63b0c1d23fe4dc89c1135226fc7d689b490bf013c42f8208916324a44a0464d8c9a10a2348c9c311f2230c4c78691137901263078a730091222e47f89d104f22652417c8b1105d16c644385b1111528462b690328f5300cc3d44a0986c20772503c73b163127f61f085ec93e7051c51f48078912201a4f8c0c9081527ae0c284fc93d3221442149c78e762c3a373c6e713bd20e641c8ae28a3b145487340138026149428e47f59c16361c1098df48f9718142ff84ef08ea1fd4571855d0f9526161d6858e81cf097481280e6907316743fa458181820b4a1f4ca1b142a0fa451043ed94e216341f641858a820ea41d681850352011c52282af0b022cc210dc9c71a12059c650420f9b1e37f41078e0a830b061423a81a9075a0ea42c8858f09e60abc30281df053e120c0e08b30830b15040c24219941220e410d82191b590cb636388311af20a6c1964185875a0612491c27914c52486522910d0b96171439d458182721602104c0630411014e0d1805285130a245dc42e78a360b9a3bec41f0ef91f6e0d58c7e8f4704f43d147bb8c5a1f6a0f2c41303c9167609e87ba882f00cc20b437b88e20dea0c1c59d0305175e00485d69043197441045a180121682419cb5b14fd20c65e98d788bdb20c441985ec850f15bc082426f850e1fa41378922851309ec137828914b1080605b8200912f35ec70e420197a62d7c1004893930a13f2442c82d1a2d0666413819f03311e365948b4d16e629ea023c04709fa0abc02381e08f170c1c73442758fd227d413a896a8bab19841fc85d488c301b44b740618f1a018488f4237857e08dc4b742bf968e285211bc88508c208dc7a689fd1452289c15f89f2846f287c11b823f0f1627aa442c9f111dd21be18f8368906320c42f64047830a0324023418587520612169c145026e0b4a0c2c047030a221445781a910de3c1c0e2862d0c564464815836904620544658486f808e0614442886f144606ac0d48047030a2214004889314aa389c0ef8811160e3f4a449c0c1018e03fc0ef8135146921be0048d7906d202dc5e980c701c61e1c33f835e9073363c10e8e5090472884501826d13f10616023818509de031c060813507520a7c490804f01a23a5c41c46718c5a208a0c2c2af03bd011e0c29119115e19c402381c510db3af40a98cb08ce3435c0c29119110a088c05b820b0752064417c840b074a3cfc2d4c14b0ac7225c5fa414b969a052a0c2c2af008d052e5d289c70951011e0a591190752102c442804721ae0e947a1884d10de076c3d98b4c8297077c27a814b001213bc02390d70fea2b8c2fe8b211eae176c0ff85a90c1221dc4f4414b830a052c0ef4185808e20441d488850816) (q (ReplayFast.packedGroup 6 0x13f431f881b1372263c4e089bb137a37444db4115802203240048093014607642218b072036204411b8d790fea07a44c981151085057e00880e501920744426887709520afc4198f4d170505762298416823302b420b4073838e0caa032c6610c1d018e4fb882f04fa2492026c765201100460268011075a0ea414e8299148204dc14e829f053221e47a689f313cd0136008830d0099014e468816516510136058801106920c4c02981d1074a0ea404981c7009a018c26f884d01320f8435f8b011456299c1f58933025e2422031c04d00a600441a4831303a20e941d481ad09ce02bc426809907c21afc58087b30c2a046484e404d80a600440e38349062600241d480930806102c2ef8cb1009a13d430484ef05ca1e542908838809b0044189884d196202bc1d4840300a6071c0e883ad05f2064404980a3035a365c02780ef0ff6111c4368153041600e42228883162a22940268d9c804f172c2e2873b056a248428d85ff084900460498053038e074403983ab00221fdc4f08a7715362a8c49f880b1542142c121823d07d61aac5078a3909360e3a008c09300e60eac1ac83a7015e02c402981c70322028c03185c91ee644f42d287870e0a0dfc7d1802700ca0042075c16702ca33ba032c89f0b9e3ec415880bd00ca00543cf86371f8100467b983a706fe0eac0088099071e08842b1402788160f1c3ea90e7004e3af2032c33900c9018e02981c7015e01cc04983ab06b205741d380b11082013c031840b078a0f1c32e89ed196200d42e683e30bad018e1ac819100c60b8424d8035113e17342e385cf1d6e3d0c05e85030c6e0ce41e883e110c2057c07542e18b820994658809902ce05940a789ed07c233bc75e83cb04160ccc682406386b23e8c19e8cb10b8e173c4ab806303590ac644f85c70b9e34bc05ec34300cb019405e827282bb416c1e7407380e6024c02981d1038e2a944f0889114ee2a8c49f850b04920b82039c0730e0a02bc3c38093097e014c0e881c702ba0d341d789d10b5e2f541cd82650562159c1e080ef07960d0c087802707da02620aec0730e0a02bc14e80b50126014c0e383592122268c1d0842f12e2042604984bf04ca170404c816502ce3414677838502b901ce02981d102120d342af8705012612fc02981d11962294403941098e0a024c25f80af0162014c0e881c706b20e842178451196205143ca8335154a224449e8109147111461d08093097e028c65888411f46054483d8795009e10f424a8063115e162c424407394820992008d13d1ee6004414e8ebd21ce054c2248a9304b2191c2128072888b295c4e28d6508be013464c43d7902638621e7ccb102a210f416543c7878e100a031c06304e613643cb43579712283a195c7fb03590bce6fc8cc505fa37ea176c44d088a12ea158d1251d9d0aa61868fc484c331745da897c80a702c402942078c0e180413941159b2e04540268a5e827311b473640eb92922b2c3558acc808b04e4022802280a703ac1898053015e024c10385c70b9e433c12dc96503b2227c02781bd00c61e6408f4207812612fa075c053015e024c07583a1069a10bc21584e7040e3f3426884fd0e2e11d41eb80b5009e018c078825b0c21081e02980eb069a10ac21783ab07520e8405780930e0a23fc0ae82611fea259444880b5009e018c4e180f104b619bc72486130886081c1584261812605744b28891016a013c5ca806313021f820aeca9b157e2b345638fad159d03ae02980af12ca03ac027806302ba32c2075c0eb00a6024c86784431961093e48089831c3238947188389133d081e3398819034a32ca075c053029603ac4b28053015e07640278063055e2f9c0c540eb80a603ac0a5c1b9196103ae4b28053027602bc0ec80eb061a013c31f8255210a088c0a540eb80a61adc0ec8965027602bc04980a306b20ebc075804f057a274431f8063090e217c0778d7904c20afc47d41ef827602d402787910c7d03ae0f7804f0c7e09540758bd51302226a076c3a7075a190c3ef40538126014c1d483ab097e014c10389650752441c1d5834d0742024c076847517ca1c5c44385910b620aa410a866f1b8a203a103c05308560eac1d4834d074202bc0498965040e3ebc38b88870f8e0aa410a878d153508564c588fe840f0eac1d4834d0742024c076c1e711fd014e049805301da0c4c2e684be81db014c4b280af012603b41038be5055e07640498be50b5611d410a83a5023213ec87e821b87c2026210ac009055e17fc3028475075e3a8405a804f200e3d94767880f08a20ebc528839505da062428c82f2840f11d44b285cb0b8a23f43f2873b0012433c00981d881db259405780ed075a0d24027881b040e102c04c884d07c21ecc077888a840f024c15789bd137e26d44e0824f133903b60298ea103ce03b410380a30bde26a46cb887a81db3a840f380ed040f102c04c81d78f6626f2076c0ed074e05ce7d18cb081db0ebc076832f196229441578ecf04421dd45e740ed912a32c204cc21b0951014e4b280af009e014c17c830d06920c4c1d683a50132423404984fd03ce002442680ed0396052c105822306fe16a20a5ccb1009e42341d283ad1d7a21b40a7844915263d0c077878d12f503b6658896503b211741ab81d703822d8c3d9814a8133259405780931962026438b8f43055e) (ReplayFast.packedGroup 6 0x114e18b8b0088a32214499812b0caa0724483808904921274156804b0d9a24fc3978351088b40dc5804443801216143fe441b8b66188c32c8523110609242df8c130e290ffe8b48a6884cf2e2c1ff892704ce244a1ffc26b04fa27e21fec5dd1fcd029e14f80a714d10a7e4998a4d04e2280c1428935110a00242c283ab16020ff43dc8f531156299c26f83db09ea13bc292810709360a7c7a388d8853f15e4451829f10f204da1fec285126a177c54183a7150224cc0948a4d09d228aa053c0a707f90ede04482378ca608da053cb010ca6024c46c8285126a22142798933025207244ef8089014e29f41a38a77046f012c1db40a78112194c094850d014e01a407a81ad103e3e1a053c089046e029a1fec01107fa15a42d9888314ce2c04423884b050a24d4442882d11b20d8c0c2861507b642e47a385050a0e118c3b7856b14550ff62d9888314ce004446c90c116010fb614289350c56009e013861481b301a421583db14d224cc52680d91602194c07b43d180222362142c2851e9624ca142c28522290f3e67d81651c410f1e0088a32871f12fc7b08a4886f7122c05c904b072a0df422085e3221e0cf40914359860e290a187c0110f5503b618780ec86a70ef464e407580a21ab434187431e6601d413c8c42854f047c212900b054d0ca61af830b065107be52481de818b197448688ac80fb0f9c73b407b8c2a2ddc74a892880c301840d580610a8e01ec03e81ef1676011408190c306a603142388f57055e0d7c004867f06690316062811486a700242e1865d06c60d7c2a984d5023d0cd60d38b42866718b48a541ef80c2040c30a41e9801207a2030c01100c211bc2a38471066a07bc199433580c212d42a3832b808a0336008836280c3151c1958011035a018425c848b055e077c0dd817d019a0cce77d81ad193a0cca066c4b9022a0334062867c86670abc0ef8e69008a0d7a195c54700c212fc176c011030901862a382ed002206141d9895716760184170c0c705c10bb686780110a8e2cec0d6800903be05fc0de8525056e12bc2a3804506c501860c2806085cf181c3008483134d047644a8a4881db11cc1d940df882610445694045808a037c2678e9707fe00445e640df808a0ffc06f834d1e2202c408240df808a19841ff8f030c66184c7f784d30bba3a5c08240b5a0923d3c2ed860c80bf1c7c164404580be01140d580b481a319fc02740b580be011407e80c9075619841ff8eaf0c6618543098fef0a9e07f424185e106d208c465882d3083606fc05a404581920eac02f866107fe1304082811d01c201147578615201607f40d6814b031d011602f83ff020a037c0708e27098203241d5800909e60b9c00880c708120d741768045068639a40688bcf01d90bb627982e700220d741d084f509de0ffc082811d0012198457182e105d60cf45ba8087139d0b9e1a9818485c300243ff405f80be0b0615782bc80bf0eac15780c918ae19841ff86150c263fbc8618633209217842ee82f10e0a004402f82310f52206c4b78983133a263c133826e857f0ff42ef86630c210af6008915c856b00440ee42b1825a3a6a13ac65f08e217fc276852f0f5a269a137ce071c12382c86a8e0284b700445be42518a721fba127caf106b108ee00881e0846f1404396874c842b174c30841ef861212fa0f4c5530f6d05e6263817883cf385c6b28d8680e300bc0388fda83ab094437541cb88e21cf20e3c68b0149062e1c2877a8047031c060813b004615bc11d405f818e030409d8173002a017c27b81ee82e706340c58135063d057e2158af1212105762e6831306f504662a38586815f15041b1407985ce167a039c8d10f9a2e5201cc7e904de23d413a402788561072008c8410022009c03c80c90071018625f889f05da11bc69782c10a4a1c6a013c0af0126009c08c84bf219e227c00883a70756171c2e780c70182013c18f80e101ca19f425d846f00e6076412d8a2300c104661898026822b18e4804410994360fa404bcf67140500e6060815c804f02c401c82cd0022031c0608027015e013c07080451961018647b8a14804f018400880c1018e032401c8093012e02bc027831f01c2039400487ff21a2042408a83ab1ee6433c4968026822b0024072858f055e07642218b07144e204408a83a103aa1f3c2f68993104d04560f4880c8213004406080c9063e434402780c7012e024c0e380ed07563dcc2e285cb02a241ec22380bd06b103b6004858f0a9e054411887cb1fdd009e2e585c511ee0d641a1802709aa206c4018842812f114c5bb40618022032401c8093023203b41d383a106b2025c394831f01c20394004840905d20af483689ed1d2e018464e8115088e113c30a81511e9e20c437f81e70396093a076c03902e6004406380c9015e002418f80390232024c08487ff01da0eac1a6866f03b2110c58382150d8e283a076c0110072046406380c9015e00243ff8109009e039418f8093075e03b43da90cf139a01840f388ab0dfa210a08cc093171e2dda084c0110182031c06480390126071c057804f063e2ddc07280090b4e1ffc08a80ed07560d342178917021235e450740ed81da0eba08ac0e500c232740d64039875a00440648119061a02bc00880c706a60e9417c8093060e0c7c0278b77001203942b787ff0072057c08a82af0396))) (q (ReplayFast.packedGroup 6 0x3e8c8968c53226e0b440c6810b09ba1d74087807f18f2263447c899b03aa26ca12bd0cf047507fe86784f283d3433c27441d783ae433c2d2801103d244f486785a50022002429a84aa83af3dcc0ff81f70b2621041498471087e10f413b81f7219e084c38983ab1ee61694008800903c2199420c8eef04ae1f140eb830f10350a4e867913d0382076213bcf7303fe44f400482770922115c2658475052509de0fb8f7303fe09dc25890cf0022251420c44b198a61ed213bd0cf0b4a0044004827709570ec40f041f7a19e07da139c343049d075e0eb883483ef21042d2823b0cca3dcc0fb8eff0c320eac89e801100122f3c06580c90ba23df41dd84b1095631fc027836106161cec13984d910361a42279c5a5002207842a3885c89df08cc52040d19082030406380ff01a113ae42084ea89d300444974127824a049c1e844dd90821e9226bc97312f20fac1ee88f915be25da1ccc60d0bbe02d20f6c841060e2ecc19b82bb049e135c0f68399085e09ca15dc337057503b62a380ec85bf119416f873e89a3119416241fd908207f2263c1c11f61130626084c71b2a068c72b44c7833e06946d944c19a46350c6ab4291894e0a4222bc4570c8512ee28a8afa897300441d68362896b09c446a443b8a8210ea259c55b2095081e2158307040e0ebc7d18a4904b5081e215830702be0cf41cc8207067e00441b18fcb20ee2922103c207211912be23a8361084907ce02881f2895322a479b449d899e4262242c129147506de28581b6890719443cd44178526021c39d861286af14dc1b1413b8c7a0d5a090c121082d01f609d807c84b70eb412d444d88ca3b62143c0c910dd096631d825884131984143410b8082042a05dc0bb04110fee0978011151d07ee00481fa853b0a741fd43ff952e1f821abc6410f7509662b282588657113454942ab9162208a143c5df0909097627981308283002414340c5855e0762009c2ed055612a42418a7709e606440d581a9018a004c55284bf0492376c4e28d891a763864028827d028201c2009c2ab0906215427984f509de197400988ad00c212ec01a83ff06ae1cdc48140138cba120c42a84f309ea13bc2ff80130511031627984830556215427a84ef0936224429280c5020e205c12e87f68557120c53b832b127e049c2798aa309be3b1424e81a9090629dc2798aa30cb20cac49f812705561b2c3a4885509ea13bc26f8b6f0a4e278424d8189018a2242195c4f3065512a627a82ca84bb09740228356893b142454c44838a8200441ad4473838a23e2236caf917e9114e22986590c9e2bb2229ca870c962a2a228c475030a13e2222c307066e057a221c0870245106e27e8363008a3cc21f6c4cf077a23a4192801b07021cd422086090a7a415a09bd0890c6a0e6a03cc0790ebd04060a281371f8e010408043d79f4606248238a2286b719bc1b1429f853e225c716429f853e388c1c48e16853f35ec1c38e1485373fbc86182b6853318b431a863d054d04864b28645053200440908137028a292419a42898022077a0e5c5cd03950a160d38f39038a063a13fca8d1c22382c2f88e0e83e700bc0f9427588ea09d42a242778c8a18bc31e852f0fe109ae008835c84d30a241358a0d12fa09a44ff426b8bde1bf413b828313e9025e04b8a1a84cf064411d425d954e29dc13f8a0e8403038c100825c84270eac00883ad00120304071829b009e031c33f835a83d321740f040e9a25a3df206cc0e90701029e0cf82131ac9019601681951645009e1ff80a303d209ac00888d9024a0a7c5348285126a029c30a83db004e299c328888300ca03644ef850b1fe642e41338a7680cb028c0f4826b053e009c441801114ce0ffc1428935014e18541ed88d914fa15dc54283ed00c9099e1a28a8481b3106c05181e904d60a7c013888307fe0a1449a80a70666099c1118a2b1f12036411986e91482416431c83d681b3029c05181e904d60ffc14289350c2a0a7c06c88848837009c1ff8285126a029c30a8333014607a41358011053e099c44284410dd208cc0ef80d9837203640d64027850a24d405383ff0cbe009a053c3ff014607a414289350ad228ac053826b074204c45408a8306ce0f9406e87190e120e32053c0a303d209ac05343ff80122214142893504ce028c0f4826b09e6299c14f8a690ca20ffc00888d909de13d426f861915c617f40a286e687ff22141428935014607a4135829f09e600440c28a6714ee29a426f8a2d0b3629043a741e984ce0a1449a888500120ffc53485850cba106c27a84ef03d2126c3d8441b8cba16147ad86770756100a0f4c1e914ce004446b83ff14d2293432c84df0a4e1d5439783ab08890ffe2d981e9110629341248a4d0022235c0f48a67217e1c52148c655049212ca0f4ca4d050a24d4133888509e6110c53486550022235c05181270392277412482ad01121b3424e868d00962c6c52d80f506a2114a051c0a303cb004445d40a39266114453380a314d20ffc4a7841b050a24d40f48131129a249c2ec8291074207944a541e99266114453380a314d2106c09584df04921d5a051c451014622140f4818516f907a6051845108da0a1449a82670b0a3d6c0f4843a88db0a1449a8267110a00243de865d0b0a13d427787b088a3099c1428935110a13cc2288953088716143db84430f69) (q (ReplayFast.packedGroup 6 0x7ce20d807b860e07cc17c82ab08d213240178001057e3164624835d071631c41de842b064e100403d8402857f11a4264802f09a21b4c36c86750e423a4c61b825121d630fa128c411081e0ef42158adc83e70be4155802f1e4a000463384d10da619d40f98307187907ce16e8b2e80030aac15f81f300020be418d825108d20ecc21d802f09920efc7928c4b1df2318c5cb8169165d10ee17c8b5d1e4a00ac57f43bf882a103c1a3835115890ece2a081f300021c5c831431b861a0002128c0010626106c617419f82d22e1a055c20d09e63d3c1cb83bf023d00067d780010556094415f8b551bce1bdc35080aa824730bc17f8b1e81230ecc5d8400184a207cc15584690002157c264838907160fb462f85e90a8210ec38b8c6d20960bec61f400183e6048c15f82ab03e60944000838b16c210ac12784cd07122d7404884110826103c5b28aff06022ad455b8395072e0efc734811f0a620ad2000c40f00022d84215888f155e10ec5b2830115fd000620a84110826103c00086d30db219d436f87010e420c6c18c90e907e2001421a8b5d0bde0b8c0cf8b56800311a420a84110592000418d8b530de617d43908552899b14f430484fc88ef14c463b42519f5e02440f982bf05562d646108477186e0944627802f0856002421d8c55099a0c0459544cd8826103c79290f7156911de04882ab03e60afc5ac8faf18420944627840f0856002421d8c5505f62a82221c01111c510ee237853920be221c63b844284a305d4369867504a230dc16e8b2a84a3158c1c581750da61c048748c4b0bde067e27f904a815730040558b86824714e42378251110e31dc26681228123133c0f982bf0556094424e84770a8213f42f7819f16ca30bc2b18c6d0876246c04845638822103c0ba838b17c5067e0f982ab057e127423b90790882067c20dcb8702d22c7a1f6c0110875067e20783ed08360e2c1c48b5d172e30f462f82fb0856302c0cf89ac8837106c5ab85631689106e017835d187a3c941808b2487db0fb420d8b5716c22d141c5856380620d7220dc3ed0a8213f42f78411081e00bc20d835d187e2f8c0ba441b87da1504267838b187e3d3c17d83cb08360246048804e8abf379c3768b368a670c1c269c39505750d7617d80191dbe3a4a0f9c01103e60ce60c2843a83e7061415f82ab06723ebc0d481f3170e2d54016856283e706440d4835d071607cc2af80f50a66087c2bd435d96c2134c5cd4339830a0afc1558faf0a820d741b1833706760ce42b28b611736303c6148c3f01561a6433a82dd166515962b2838b070e309421781eb07fd15960d4819103e6157c07a8b550a662d5c10f900105fa2bfa2afcc01170223c45f441f38abe30045a98bbd08d207ca2afc411081e17d41f987230e421a8436c855f168a05d45c3455f843e02ac5d18b5489a700b42b1855f189e2f242698c0e8ac72f046108c0109a7134c392455f82ea0e2c369857b0dbe087c6f38c068ab31564582816b174115660b3816516710afe0d580b1057d154e208840f07e10afe2a082bf0a9b01a426f87db09fa189c208810d022e1874207804518ae2bdc77a88ec857f150483884fd010a0afc0f0453585f63a4a269cec900a91136208840f15b90bc618e8ea708990aae1558baa85cf00bc26842dd882a104c01e82fd05b90aae5a0816517f9096631a825904610a4e4008b8500124414238900914f20b9a137c7f9143904de07281ff09a60cfc09b426d949e28144fd826d144904761d483a10756004406482cd023a046c07282930a6a3e8c5248fa30cde039407180ff008a163c21782bb06ba0cf4178822f15de0aac1378e511c9638f41c282268a6b0474337801101c60ea416680c907420eac02285348a8b0d2c0ef45358b1e2bbc00f82ab17590476008800907420304063804f0cde19fc1d482cd01920eac022835d023a163c2a38aef0df6007a297c12b1f7912d609a804e87c722dc25a88c68307186458181831dfd0a46095829083fb0c841f14115822a197c0fe4275801209d224ccfef0932105a290c2f9097d0d6e2a0835d03522dac0e9835a8a37150444944179082105a257c841095d0a66420829887db21041f64079908201e214dc8410535110e420844284eb210413a437b90820dea1e3c841078d1466420875a854f210415342e790820b9a194c84106510576420815c8a1b21044e340239082008a284c841140d073e42081ce89f7210440344f99082248227ac8410f3913ce4208b6289d321045bb43ff90820ffa269c8410bf10bc642082f0899721042694029908200a2258c841142512ae42087e08923210445944899082243a22bc8410fb9109642087e287c721043e943c990821f62190c8410ec10c464208558861f210430b430b90820c82168c84108490ade420873a853b21041e442939082169a13bc8410a9901664208058841b210424441ff90823f2a0fbc84107c507ae420831083d3210418541e390820ada0ebc8410419048e4208122823f210408f41d590821f22027c841009d01fe03f81eb041101fe420842f0bbe08241f184710245006e11086f4801b0034758400f801e16940f488f30b063dcc2ae8009075a44f41d38fa3053a28d2007c1f71ee607fc2ae86f903fe3dcc0eb81f721a2003c00b801b0aba433c13483a703c644f40088009075a) (ReplayFast.packedGroup 6 0x102c09ec1ff018e19fa055c137022e0f0403d840f082a2b14000860701560d040274137822e01ec0038001082a103c1288ac5159604f409b860107b2046c1038fb5068504de003807b022e103c565813d082a2b14128908b0816179c09b413d9f72103c53280010ad21884089810d0c3a42741e98ae901bf037c4a74117889a01ee03d811d000e000421583a11fea427400085690c42044c086861d08263fd4563910b15b63ee44918694800f001c08b834b068a00042b486270c4a187420983a107562a7456b8ad9094237c47554117800e105420983a1158102ce08e8ebc800f103c00384151589001e12880010822103c19d8337000e02cc824907f148d02ce128840f147e02cc83f400786760004003904901670f2c0274007844a0cdc08b825101660b0c0038001081e113419188730ce20e6c23886350b460f5400883a506c6256c55089bd04ca074c73e411788560f1408b833b009d045e20a840f08562b1206fc2790d2902fe0cf8c2e816700ac58f802b170e05945f640ad9d26006459c40078002001c7508b5480b7122c1848e9f0001004e2aa80b306f1001e57f8001002605745b2800716d22b0c0b186d3169219d436f82dd20ca2d5c1ac8b588027001c009805b0822103c56e807b8742037a02dc0090002105420785df02622b1402d84d505a1016e20782af10ce2d42009c5ef16d20004105822116a22d145a981a122b2359434c869b05f21b7c3a1906507be10c45ac8b4b0a46327425488990262097a003c00108ea001c02d860b0bfe18145b08009070a2d747fa855b20960e5c5ab8417023e07dc5b282fb002611da02dc0010a8213e2003c00108ea001c02d80011fea0e545ab840f02ba41745b2839f07460bec557405b800e00047fa839516ae104420785ef0c162d841f88aff022e1c72003c00108ea1054208841316ba016c36986750dbe1c0415c837706ea10e421b854b169e001c18c813d0442401c5e782e316b243ec2c985cb0bc20c3c5ab405f8a82415a02dc77b168900b6103800080573a84000c02d000200ac5b68b4516ca05a457f405581e60fd2015c2a90001006620a84130d2d00060168001055601ec00c81ed005601545aa8c3318520e1c6128b8700b61a64877405b8cea1b7c02d90651841016e05c80330f4e108429982d3183a00fc5d84055805607b403d800105560e2c1c48c7118be2e6c02a86990cea1b7c16e9065064a30fa02aceeb181d00ae0f680ad0056016c03d80ad03da00ac1068019049a00cc00082ab18e202fc62787a70322303c775821f0d32400436f870105fa015202dc2ab08d20b2436c872100021044207805f07e217d460b4055863643a4106800105561054208832700be319c299839518b2015418c80df17a2130c29681a700b50c9e0008c7118be02fc192c533189d0c6e00082ab187e017c624424d80020aac5cd805f174d02b60168b5505560004619807b1852379461085f10032104420780ad07e603cc21040ad8556000461981ed0e461a8405641ed963e01ec15581ed07162cca0f6c07b16662c1400082ab0062017c59e4019803202c40168afe803301ec0168019049902b68778b86803300b4155831b00320e2c0588b60803300ac155820d017e02b402f8c4f03da30fc17e82dd1dbe006202fc46900bd0c6e016800101622da2126c0b116a908361558469005a00045b48b6100bf017c84341f38dc200fa03dc07b034b00cc08183c6822f19d416e407b805a01ec5aa40bf95e6419203dc02d00022da45a2811716ba02fc5ac84c520ca1b7c3a0807a822f00c4016800116d2425415540bf805a2d4c208840f077a0d4c7b58f23064a2d2c05f8b4f041a09342168a6e80f700b40008b6905563c7c5a9402d805a103c565841307422b1a01dc31d0dee1a8423181a321d900b615581f308c601ec20a8705007600b408b81a50856093c19d83c5009d06966108ea903462e1a08bc07b007600b421582ab03e6118c017909504a2069408b842b187a103c55082bf85fa2cba0d2c415088a0e546258ea9034a302a128c413081e2b5201fc415082600fa08bc07b005a1c1405c82510856093c208840f0012045c065867f009e0f0456e41178856093c15f80ab067a0d0408b42bf802210ac2a48362822f10442078343009e144c1e08ab7215e28a47a783a70eca101a016c705005a0aac0f9846300f630a4017909518be2ccc08b802f09920b1462786d309a619d416e8c3e807700b415581f30be600ec607411785fa0c0461f8c6d0a8e0dea01dc42b055615b4209840f15aa0e9c573402d85560e2c1c3802d0e0a3092016c1f3055617c401687050002104c2078c1d072a42bc56a820915b500b63828b870be2068c0168627082a043408b841317da087476d8f9f0d321a6c21a84390cea1d0c23582db05c610c4002803d0c5200ea0f9c00103e630cc0008ba716da31ec0b48b3c83e70aac234807b000207cc62482bf18ce0e542698c590abe0e2c7a18c71215e11241e08456857f00040f98c49055611a41c4855f21d2316433d84450db205d463841f3800207cc17e8b3c83e7000401782ab08d201ec2648f2518b2319c0f98c7102ea1b4c33a82dd167907ce208840f08560ef455b407b800207cc1868c33062601ec63d41f3861a0c4c17c81f3185e00bc18384d1188a1b4c33a82dd1671)))) (q (q (ReplayFast.packedGroup 6 0x247a0aec14112663e4c4a9815d11f20a0c13d89550b42244a0aec15d127e24cc04988bb02820724483804b004105760a68347128d000e29484ed09e2112400188ac829b024c45d81411266254c0a683ad127d053632d804b081905064a983ab129d04f686789530752048a09bc951129e433439687330e921b3c4b087831266433c4464123927e048c337894e8247004445d81370246254209bc12d039a0edc4834123855e25543298011117640dc396874909423c044b0811788e6241a086c2a1074e254c1d0823f048a253c48f89130b5e3bfc051c0a31f2502c60bd81e080af015c00881a9055e457202bc1a9225500ae0c281ac803718bc31e82b70fdd002e0e3874c800f02c4049800b149214742a3801b000e00ac89680931492002c00781548057151c04980b1010a04741d68093016200242bf802b010a002c127805710d5006e049800b0cca006c52440b194920eb40584101868639a44d740bf8292112a058c5470a92072405885d10f6a169441e40b18756001c0e4802b0a9214dc049824f00ae02c45008fb6816303a489b810b02a2054c1a185a50462005c0808fc71dfa0a7453640ad8caa14ba015c307013a03f4524802b1129027601983c6812b09fc4be4091849e145c20140879da20f7a041c2e502a502065e78ff1010210f42ae80b7055e0a1c06383bb037607ba040c0230aba03242c8407f919a06c44ec407d867a0bba030c5ff0c0a017408f830b00c211d463b40618bfe01741858045002206141b1405d8192155c23a85910047160c01185ff0012017427685250615017632e8585004617fc02e80090b060a9a02ec023001217fc305857d0b06197431e804309aa1424286801103ba06ac170405b80120d82021c1af012a0f9a011c213008600242be85830cba008c2e28011018e016c300811f07ce282202dc2af00121974309829b028204142ee87f3013a0762011c5c50022010c0d680610cba00242be8583008a008c28c807d023e078c30083fd0392053402e8498808700242be85830cba040c07e90c300b6018403b8581009e1024021849880bb0bac1af405b800e095a02ac9c1133a07c44de400180021ce2020c99309ad00fe28c8172807b1e8c118402d930e00b40078238805b25ac4c3823d001e259a015c33f009d006e3da84908027004c55e894307de2aba009c89d104a2aca003c5830cca00242be8361000e004c0e486350bbe132c2f080870b0a0eac1d68a4914960cac0a7804104e5004e0048583000e021c2be83611492125c43a8045075a024c12780570066020a003c583001215f41b082d0800717fc25740018002016c015400180062e34001802b000217341898007052630fa003c003000e00ac7518c1d00620c4c0868c49000217342388013187a156c00d91050b2230dc2f7820b20de06846024013800600ac0038ea3183a00042e6847103161b4c3808013200e2f7a015c0030056311401e8169171900ae015855917f100ae0158169007900ae0168307007e00ac01e8007082a10442098ba1172e2e6c180838500662aa442c8aab155a0ba419b8836807f00f401f8ba102d62dea01fc77301f100ae01e80bf000e00ac000403d8ab22c5a015c479060a0b3a00cc0111f6d000e000801905f2000c02a815d0bde00ac17e803d16561194832803f0dde07cc585403f80021734238848d165612dc29184e28057000c0158c2100320be402a810d1866000423890650dde1b842a3803f0121015602a80188007000c00c82f9007a137c00d805580aa0bec17e8b3880ab00ac091401b802200042ad85cd2012001c00d80c90109006e000815d0ab6001c5d9801b16fe0e041ff81310a860d8a01ec01905f200ac01e8c33163e043417f8c2e807b006417c82fb05fa2ce40868b3c800700640158003057e3092012c5cd0231006600380010162006423a81ab0a8212742a640198056006458f8b87004a05a4617402580021044207831302ba151c54f807f1541006e030815c8033006c22f80190a69006e001801b0dca1b8c33a87210de21b4c1b68ba106da0004208840f0b9a0c4c0ae810d0bde2e9c2329065004a015401e402586da0b140128b93000e1054207805d15422a641a68080807b2a6c00085690c4a18741c6870b0ed216dc552401b882a104c16d847d000202b41898e9e803319d4369836d0ea22c12001c00700023e14001836505aa001c0d2801b00261c0c3708b1f00021054209803d00320a5417182f9185e11f474f401b800e00cc00084110826103c5ed8e99179e006c83f903f023a2bd2001c003070a045c09b8012822f045c16e86750da62b0c00381a5000231b45f0847106dd045e00381a51665000e00186d30cea045a001c0010822104c09b801306ea0ae400184330a960b1c17d82fd16262ce41109096826f1c0c3708117807e0b74585811716720bec05641178002044e23883130b9a3d82086c0010b9a14e413a81ca81bf00441ab40ab8a92047a03dc349068e27aa003c001026e045c03d80070156037c7c0810d0ab63d0c00883a506ad043608d8415081e2b14000855b15d5037e03d840f022e001c055852d14ca2b2c00085690c42044c086861d15d2037c00081370ab601ec2078873082a2b1405c8f43022e039409e40ab800204dc2ad8f43017201ec20a840f158a21cc08b83c10156) (q (ReplayFast.packedGroup 6 0x26dc0578acf0caa3d4461680ed159502be01083ab1e9a2b2a010c01d01c208f40078a3c803b041453f80ff0022239c00e8acb015e03fc54d804b0042279200ec10514fe0044473812b01fe2a6c1d58acf01c22fdc366868d04522afc2a2801d147a0044473810514fe03fc54d83ab01c204ac5678bf70d9a1a341148abf094e012c36587490d8a1af432a86a5028a04740e4851f01420624566819b0f0e05c40d4817b1d56035c0728f9714c1007600888e7020a29fc07f8a9b075603840958acf17ee129c36487630039045612c8418820b03fc54d81d103a607144738acd13ca00fc05181251fe6192c1578ad081ff03fc1d68ace81ff03fc53f82af07522b2c32985b301fe29fc3368ad10022239c565812d159a2224082815d038a1cb44b689b6820b279400888e7159604b45668fd1007e407405140ff8022239c1d680e101fe0d44566888921760d1455f40ff95960eb4567801111ce04ac0708bf70d9a1cbc3a640fda1c206847cc40ab86c60d5c05540ed823a028a072c1ed004d038e0bd8b0281c3092456740d9809e07ac06c40d18dd2080a067cb0d02ce059464840c7816e00fc06740c1831a028a05ac24909461c3415686230b7102560f485e106e21444410406f82fa016401540478096002a020c1c7084500fe008803f008e01040c281128083004400480c1018e010433f803f008e074c08e835e808300fc02381c5019200fc0bf804f01ca038407f80410192011c0378999203600fc0e990cf023a1fec7ec911720163c846bc86ff195d01be01f8047008203040648581035a07140378519031d01be223815108aa438a023c041007e032408e8011008e01bc2c08095030a02d40dc81df1732041421f844f09b203941b4848106aa35e437f8313013102d6008803f012a061406480c70182010403780b502fd02561128541012902d608d813507760cac1e44095844a00fc0378581008e0104064811d039202545cc8447089e05441b483b8812b00fc2c081ac80df2924008806f0182031c08e81df026a12ec0e1406f807e04740088095039202d4037835e816b025401f8011023a02be0e48362812b00fc0d3804717320044524813c808f004401f8047030a0474057404781fe0324060904d007e00240d680470642146420440478022030406380ff096a07ba020c047007e038c808811d001201040e98f070c5635f4131828501a20176008835e808f00fc07180c1018e032409a8a750efe1e1c2f28204808300fc00881df0a8203040648047008206b2023c01103be00fc0718009030210241908a48808308041698196807f0304063803f00820c7a01fc0c1018e00fc0278041826a08aa01fc0c7001215bc05a81cb1e0e18b401f8149046500fe02080c9016a433c2c7866d01ca03f407f80470182031c08e901b1af2287c37f809510360f3402e84c1007e16d488b80ed1d1502564318094816b039407f804101920474134805d005a42a4705405d81ca03f407f8041008e032406080c7023a206c01f844f226e050437f81168083011c06480c1018e04740088009055e07640f0813509ee14540f9865f009e0484274801501ca185405a805d0046045408f881b109a010404c422b83960762023c22b002245740648011219e0abc3368311008d08ae08982bc832f0304064822f032e08ca112c11d019901be06080c7001219fc03784dc843b09f413d88f8841b04b411b418383063bfa0a6c561029901f6247807c80930024024419b866a078203ac19b00e902f608d80bc83ff002424340e78012039a0eac4f503a906f60fa822e831b118446441838b5a060a08fc1bd031a177408f41f78ca22cd20f9d0270126020442d41ed82f606b20ccc0f50145064e0cc8d2b1a2a064c69b41e584c227220e5c0110ee1045e7278d8f034634fa089c0110cde19b41b140ed83422502062c5ff022d006e428884d02260594428884d01da1234672821d018a14ec77882d721b60bb400d84ea818b151c6718cd903960be442981910fce06e40c380c504dd072e671889f006a072c3f381a30da2322a0e5cce50af60e2c1c48cdf19ba3c8c82581cb0202057a0f1c85112d2331a0e5c42b01bd06ee0088339058106c60088046833f0fec1b98936832f18b431a863d205609da0c5c9a9094e27020bfc121035905ce0cb846682bb1df4214414d845a08120a0c20b0d6504de1208136827b07840bf81de826f237c11e88d282472e745c841178c0a047a086c48d08de1672001c009021a23cc0018332821b002429d87fc80bb3fbc02e82528147043449980a3129e045c7a6410d8cda048a051c123012622ec051810d129616641a8893f094e012c1488933039a241c09b822b128d04de1a58123814616cc4468951022e04344a585990fd61da43b587670e5e1b3c3a481371266004445d90cd129e048c1a2887d128d04de08b871503c9045e0a68951028224cc05185b3002222ec44682af12aa04f44a79127026e045a0a6c1410cda24ca0a0c249014504360a08933021a028c1d0894f02823d444994141874a048c051c141029a254400888bb02ba24cc051891f047a08d2051c9530282057449981730486244c89c80a282e705344a8814102ba24cc0088235117505768678952829b254c867814d128e144c499814112a61ebc7a68f93004e05741d885a5047a) (ReplayFast.packedGroup 6 0x22403689de80172a141e88a771512012c106800b019a02244ef806d007e028a036c3d100da07244ce402387a22a140968c310c9a108c5438a8b07b6008c0ea85df1065001e54283d10e9a1c9c7868a49018a051479e89df0392001a0a6c3d10e9a1cb43a485ef108e212c54384a309062cfc86085050a0e15c42b582670edd03162d983d114060ea443b8573150a04b41d28bbf150102c6197805c807300e45248ebd0a9e28c201cca491d7a163c2a7803902a614540dc81bf06e205347b24039807e19b401280391099018e0d489bc80b7010c32e83ab007e057a021c3ab0972008e2be858300b602c433685410086161401185c5075a0b441b882cb14921b5403180950189018e2be858300b60b440588585004619b41d682cb14921b542ef85c500860f840ae80631011010e867857d0b06077402d804283bb18041684009801206520a3c63d028d076e2a08f1683af15041aa41c38a82070a0eac5411dc9071e0d88f2082470674091419f84160cb20afc1111089020e0af83fb0106067a03dc1ab00f606520d5c1ab036319bc08841ab832a06ac0888541097e0a24426851f07da117421290d70a3e02840ea811d00a6076a0d5c3ab022106562a0826b0a820bb412b81950a8206c20cac47505da15040e58488826306ac16040478a8206ac02341118a8203342a081c705da0b0207bc0f702224082021c043051103160228fe3018a283c30a8bcf02622e7c10740c58146283c1388a5a810704ac06240098012020a008c011032905fe008817e8043004401040af802202ba037c01100dd036600480d883a3002433c419f8022067a060c0110181020600880808057004401541cb80120a620e3c01113d5070e0088450835300444ad419b8022108209bc011026d007e008801e80530024014419780121e820afc01106e5056e0088fc68283004446541078022233a081c011117d03ee00888c081e3004446240ed802223aa06ec01111c9036e00888c88193004445a40c5802222f2055c0111171024e00888c28123021441f8389196200940ad87d6810b32c4012808519ae050465340859b8e03c2041c475203e1164062407f8022102c19d832880f300c42f8838b010d018601f809c8093004401f8084808f0044030401b9936006c6634007800e150432f86150856032442240078a82001c023881b030e2922023c2211492061c7b280c90cda009468b884c80833af41958152800f151c0208351000d01062a0865f01ba03b40208f85083901062a0865f000e040c07680dd06a20c1c0d381d30a6e010487080490c02262401340418cbe040c0e480ed0126001c7e380dd06a2215c0414007800e03741a5815e800f03b40498fc701da037420180410206024c32f8541000e0d5c12780ed16fe072406e80090bbe19dc05580830b120ebc1038147012201e2020c65f0206072402085df01062922020c1030126074c003810701da03741ed8069008e01fc121819f048e2a4402088de80ff287c12480da808f040c04981d3000e041c0e480ed01ba0f6c0348047143e036c18b865500fd036e0cf8a0b0082231a023c1030126074c0038357020e072407680dd07b601a406d819f008e03ec46d88dd11be129c23f8b6707c6165c1b840fb812601a40768107000e040c0e980dd07b6072406d819f00822a4402584a719a501060258040808f24ec49b8047116d036e18b80db121622f44ac804b1775036e18b837304fa0a9436686931e0a03ec06d88ec820f03b40498fc702060724001814f1961040e43a80ed82060372024c47b0091037601f854101da03741aa85df043503b62a0861506aa002407684710aa20e3a06ec5410c2a0094049808503a63f1c2a083550bc218540e4835120862924525814f00060256013810e800719b40018a7680c7150404a80628007041c2d98655000600444708aa106960e8406e4107820e2a94118800f000e199411985410a8e17440e48bcf0442143c3cf80e9039d041e00885a511c22a942d285af020e0d2c1d741078b4a19542d7801101bb0a84869824f01ba0652001cf4d032e0a8486980030a8e1694083850f00c63e4a0cbc03f032e107c15090d300260c5a0cbc197154e3eec150803f0336090c7b9891103ea0bdc7c9419b847a24720cbc41f062e00fc00940dd823a2a6c15090d3154a2a7409582ad0d9a1b0c2a090330ad2082442d8b9f14b6037454f4195954e2a944708a9d14222a6a0c7c011031e0bb41ad418f8022146a0c6c84f1c19054623286dd0dee1d1c17382f902a1062617c8a43021d021e0438758830b26744e09169137905fe461804b135105f67d189a105e905c61fc86be82bb33e41c983011d7505666448cb7032a32620a8c011063a455c76c41478c5a0e5c255414182b232d209ec02f05b104862528994823f0b9c3a88c8880a7014c14f4037806e031a08bc2310f123dcc7f78be6820b38c466b81691b19033e06789ca81ff3fd41bf822281e335a44ba40ed895a0d52072c547222d038602780c301e102c6004855103ad02be0d681dc80c313f403080848007008c00140218162062200ec0ff153602bc04988e70096008453f866f159600740e689e50562140439686891e1a04b40448237159e003c51e8147206e186c3b640af81fe0334010866f14fd008601080ff1536007400888e70096))) (q (q (ReplayFast.packedGroup 6 0x333c07f839f20b9008e644800519aa044402281bb19a2066400d4009803e001466a84750222199c0e582b7004606ec0218cd100120e142ad8cce8047070c0d5401f804a334c22f801f19a2001466a84750376017c666802319122cdc36986df1932076c65b8159132215ec197820b0329007e00f8023800a011c66a401f800a335402b802519a6117c6448b370dba1a1c017801b042e32da002c2c30052007c66884df1932205400280850716008c2bd4029803e334464c8a6b003606842fb8029010e15ec35d8cb7043e148c1c180848053326400d81a10066007c66882c307160e140248cd7199e00a401284b3017209941698eb31ac9007e0d2801d003e3334161803919ae322464c800500762924658832f062609aa01cc2c30ad2069464c80050109007e161801f00ce136c47490670fae0094132801b08ca0b0c08f86dd0d4232240178c99000a3ba404240299962009466b8cc9005206946684029993201e40d38cb68047087c00d401f996e3224664802f08ca007c15986d700ea006a00fccc9191232dc0ce801f19ae009423280230d021b4c3a0849f023e310c1f78265005233443588445085605446664023803e335c6448cb700a2067475a80228053007c66b8cb719120674028802382f2092c5e78cc3164e006a00fcc89196e332426f8c99000a00e452481af015d00160a28cc908ca137c64481a3003e148c002849b004a335c0118cb702da1a8c78680390a161db401482f9027900a601484be807305dc3a986af1d6a1b6c3a0877b0aea0f7a014c1ad04ad008e0dc82890036433c2908880800b148c0d18145199200bc2328cd300460b146b286d30dba1b5c1058eb50cea1a1c3a18029196e06e487f82b50512332c00d866f043e029c66b8cc3016e434474c8255030208b401c8071000a02c4398403981e603d41458cd1165a333403f804e8053068c0bb8065093e02240db81251f7d008e2528cd2803f137c64488151992326400f8cb7005e119487f801b004610c42728ed30bde10d466b802519a609941b58d650b662072011ccc90e8a1d1c36d86a106da3ba4132802519ad007e017846500a23b5409181730e8203cc1058eb502ee05e475e81af049601040a7401188da102c04c400b8752000608e83a1001600042a0866b0cde0eac3828a491f4600e400e801f02321bec2158aef073201ca000c00b016610ac21783ab0742004450e8a0f142e287c3288599004605f4014804b13ae0a5c820850b21ea1d2c000821515dd012e005826b075600441d08023016605f4014801d085610bc166851f09e6014a014ca0f059a0134132866f10ed008e50f8a17141e2874059842f04d6008c2b4854f201604ec87a82f513ae028428f80bd009d008e2178a1d141e285c50f89ef01aa00a4250801d016610ac16680230b0e01ca014c59906ca13cc1c88503114e1c42011cbaf00fa13cc5ca4011823a0e8400583ab085e02cc00880230052406c1668f07004e012c08787c305e600941088bac80970bd403e854f033d00a605180b3085610bc166802905ea01f43838919033d008e008811d0146002c059842b085e0b341d583a102fa008c014c01d1e0e1afc00390af04fa1a3c0878245004a2b841f2839c80470e8400580b302fa004421782cd0756047478380270c3e043a008c00b07560e84337801e801710ac1d5861f00220eac005866f21a50046008800b00c20eac16683a1023a19bc0118fa3092613ba008c061059a0474011866f0022002c1d582cd07423e8c0c7847b044208bc520401180c20b3408e80110047043c010c7d103320572008c66f0022002c1d580c301960e8408e80291f460bd408d8015004203840de8a4080430aec0cb401180160eac06182cd074204741be81471e860dfc2248441097a00443379109012a3e8c277401187420eac1bf80c3028e08c4005866f145d002e1d580c3059a0e84005837d028e2c247a1837f0462112422085e3097a0e8433785d5000e0044132842f00fa13ea005c061059a007408e80a304160a7c012866f000e1a3c0138281207e002c70b914503cd002e07a87bf173d001e003802314ee0474005802707a2012c00d400b804629dc003811d0146002c5408021150601b454583ab1512129c2cc8649003a21c457e87ed0b6d01b60108a8307a2008c53b804b000e0474051805b1512007425383e5085617840eb85871a110086005800702e20084543802314ee001c08e80a3024e0f442298ff313be219411d4021800e19ac07785eb0042292425881fd0f021e1a010c3d1004629dc0258007023a028c50180a500422a1c1d5801d1512129c2b9806d0b7a2a0c3b4876b0e161aa40b7816d027e05144ce825d151620a41b282cd0121008601080a5800e0eac43b4021800e0eac0118a770a460f440258007023a028c093800b15022a242cc8f290d4e29f4010828880db280c003811d0146002c54083ab003a2a2443b857307ca0d9c2fd40238752001a005c3a1000f002c05480a51512008c3958763150a002c036834714fa0f44329840d003a04b42cc8007151621c45b8816b0b6d02a61d28a80814b0eb4005402387a22a143a68023151101b600583ad15122a1c1e88a85003a128c860814d10e100860a280208017033453b83d10016016c5458a85025a00fc051901d0e5a140402580a50152) (ReplayFast.packedGroup 6 0x6e001801b01e2037405584a30a16121200dcaa70006006c558902313c5006e553800300763d1c00e90c08027000c02389b1031603ec4d5805f13590036001842b07b6007c0118007007e0034041805b21a60c5c84d8045217e2aea006c0030cb20f6c000803f0f021014027886501ae0bdc4988f6710fe110a000c00d00c600341838000801b00340098cb0801b0c4c006401380c2006c006803f1d7a0ea417681ad0e1e21a401182af0021003601f8021001a1234032861e801b008401f801b00260eac00680290066031c026402982221c3c75e81570cd2008a006c3ab0222006c01f8ebd001a1714021912d02aa3dcc01e8bcf00661e7c085804e8027006c010803f1d7a004c005858f0a9e0ebc0aa856720da3ffc0e74013800200fc02680b71d220174010801b02221c3c014803f001e004c205821880cb042c2e78ebd146e131c08a4021804232c430f8035227a2f4a010c00f196200946bc401b80a2008418983a9075a00bc01f898503ca04440078105048e006c4264063860e006202ec00b00b9017e2b690c080bb0be400c405781d6295a02ac30703a100be189802e802b1e2c00a405180160062023c191003e433c023404d844635e400740478c3e00be658802d805a00bc004881a805f06440dc822a805b0644024400f8016003c0a0802d00460abc017800f144900be016800f13ca00fc017850b1436195c02386b50eaa1db4295816302c20012023ca1b0e5e4074026402d808e00b2026c00f122900b6026805500590136501802d143604b450f804d005e286c1ed8657022218542b480b4809b0fa4016c02f14363cac39986cf008e280c38a834f1436011c5018b11005a003c026821306610136007826c805b00b40e2800f140623bc02d834e808f0714016c00f009a25ca007c02f009a286c028800f02063cac39986cf008e280c0168714808f01340078a1b020600bc8678a1f0946430415781e4801f286c0238a1f001e280c02881f0808f0eb400c400f808e003c01f81c51209014650d83db07ba014402e83e880a3003c0518a1b140606d439986cf025e0f6c08883e91406016c50f8fef0c2a2fdc04082311481011e50d805107b60f74023805700bb071c2ef8a1880af0fa4028405580b60fa2028c00f00aa00bc50d8657025a3f92007c051143e433c5018051143e286c1f580f300ae003c588405780a2287c02b805b020d015e5018a1b025200bc1f584270b761cca028ca1b00a2280c89d80510b6621da028c2af01e6286c1f58051076a025a028c04d01e6286c1f585b308160144094802f084e1cb43a481c500ae07dc4ed40578b66163c017856d0232128c74640518b1e030463f81e51aa50136017804d03220082026cee3009a0fa402885270eaa1cbc088804d07b618542b4805b143e286c32b90c11752015601f80c880a3016c2518a1e809b286c0288f2b0e5a1d240268a2100b62cfc50f405194360134083805b14a6287a026ca1b09c2036c02880551e561cb43a4804c80ab17bc1f440518bde280c1418108809b2cfc046404ba19e187a023c1af0045000e0018aa2808b000c09040418006096a01dc003112100d600180348073000c31c402f80062872014c2af0047000c1444021855e007e001823a803b17cc0c6401b843a23e44d282710516265c84289d48033000c066401580060172007c05b0769000e3368003075a003c003801f002a21dc01f801d014600647b683eb00aa028c0038f931f76009c0c181b2802b001c7a6800700060d1c00f8a49028a2b140768ae7011604ac5fb80ad007e1b140318f0d03923cf44f3400f800e000c00f8a49028a003c7a680ed147e04ac1d683a515ce2b541818bf6801f000c1d68a408007151c00d8a49003e093c4f6870501be044c001802100462f5400a8541039243fc069800f0309008e19780150a82148c7348101176e1f443e081d9063a064436f82f10e8233bc22d8ed88043006c524801f049e044c06f803f004200a41a18e690202046c04d809f0a92073c0ff8495004621dc1b880e88053006c524801f049e27b40018705002a15045ea8547039243fc069817e8043292400d8705003e093c06f89ed000600845ea8015039243fc0c9817e80430404132401f86a2000200dc5470e0a00a41a58347003e292401785490076062401c8041039200fc010801b0816228402d83ae8043005401040418a821f0400a87d104ca29240ec8779005a06bc035820b0ea6170201dc66d00520d1c001834b000e28e411e87f6807300a41a38112805f0cdc014c4e7002a15040d6801f149205140148351062a0eb44de8093136a27043a6808f0e66258c36781cd2252001a014c001049d008e013884e803f00542a0881b03221de4524401b907a0f0c0a7401984922b9a00ac03f002a31fa00bc03f002100562a38a4903a6072400b801502a5005e4268a49092a006c00ac015002e0b4c00c401b8066053c01e8077001a3ea401340098362064415e4005800a1c146644005800a3354004842b022100260028cd5003644ac0c8801f0416002466b8cd1071615ec64c401f8036001403d8cd48037002466b8cd10716001466a8111083e17bc00f8c8902ea1b6439083f701ea006a00fc00502623352004c00519aa011c0028cd50222008c004842b19a10026004801f000a335423a8111070a)) (q (ReplayFast.packedGroup 4 0x340200dc00d0e1e06e40e280330b02056c0738026803300340264015802a033a002c16702d20012005c00b0221003600c80370019006600682a9001a006400f866f022208ac0d7820b16da32c406781870029006600d866f001a0c3400c401b804600345b68cb102961c3c0158fae802b006c00a80048037059c0b28cbf0ea6343200ac0cf02d238bc3a98dda801b000400a8025001a1e04065804f003a012c30f80350036007c1d380d1105605ec1eb84eb038207ea00ec3130029006e025861f003e173c89e81c1037202fc086801a802b005400e4009801200b407e401d800208840108003001a00740a5878500a500860fc8003001a00743c080cb01f2014c0a480d8803b082c2bd8056801b00fc000809d0042008c11581b1044204e410582a103222b940d6814301761a74360801d1d6e433c01c86e90496359c042800d03c5007600e80218442082c011853f00c2008c11581b1035a008486780e50b2a1fec3c340218456064401181b102722b940a1869f0db601741b68056803701640d64015805e011a009c6150b122f3c08b400380060ea400080cb018627c41578023026a013c1e28014801b17cc147400380ba0034025800308560f6c000803f055e433c2028aa70026071400d8943008a063413c8a5d0a7e03bc00ec3c91961) (ReplayFast.packedGroup 3 0x219bc00180410231000e00082af002d000600f8051062600fc00082af0cde0042000c3ad05da00fc1d48001000e008c002800f0f02000c06580c3109a0a8c0058069001a038c0098008801b0a3409b8e7d044e0fac07b400b804601bc3878054801316340034001861a000401181af007e064417c8d8b001236040d38a6b1ad60b7c0cd8d828013008c0a5802a800b090c0034001801600141058000800b00140068025009900160078cb1000a08ac0c381af00920052002c84d1962006c0018061013200146588bd5079e00640048ea100ae2e8c34f86850062213400680cf035a04cc44c8d6505fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24436 : (runProg 6 (evenMask 217) (s24436,get4 s24436 0) p24436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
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
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h74 h76 h82 h84 h88 h94 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u74 Z595 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z604 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z606 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z607 74) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24436 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4396 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1282,Z5532,Z1282,Z1282⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6495 u94 94),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3209,Z7629,Z3209,Z3209⟩⟩,⟨⟨(R Z295 u102 102),(R Z4624 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1514,(R (R Z5719 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2597 49),Z6708,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,Z7814,Z3372,Z3372⟩⟩,⟨⟨Z706,Z5086,Z706,Z706⟩,⟨Z1834,(R Z5956 u68 68),Z1834,Z1834⟩,⟨(R Z2805 u102 102),(R Z6860 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3697⟩,⟨⟨Z1057,Z5342,Z1057,Z1057⟩,⟨(R Z2134 u106 106),(R (R Z6191 u82 82) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,(R (R Z7228 u82 82) u92 92),Z2998,Z2998⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u74 Z1324 74),(R (R Z5558 u38 38) u102 102),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6539,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3239 63),(R Z7657 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4710,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1606,(R (R Z5757 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2664,(R (R Z6760 u68 68) u82 82),Z2664,Z2664⟩,Z3496⟩,⟨⟨(R u79 Z754 79),Z5125,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R Z5992 u68 68),Z1897,Z1897⟩,⟨Z2855,(R Z6915 u82 82),Z2855,Z2855⟩,Z3746⟩,⟨⟨Z1094,Z5368,Z1094,Z1094⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6223 u82 82),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3049 127),(R Z7256 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4502,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1403 20),(R (R Z5623 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2527 113),Z6588,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z7704 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4789,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5790 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u84 84),(R Z6791 u68 68),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3602⟩,⟨⟨(R u20 Z879 20),(R Z5150 u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z2013 104),(R Z6027 u68 68),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6990 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3810⟩,⟨⟨(R u88 Z1162 88),(R (R Z5388 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2328,Z6311,Z2328,Z2328⟩,⟨(R Z3097 u44 44),(R Z7339 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4576,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2545 49),Z6660,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),Z7755,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4859 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,(R (R Z5809 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2768,(R (R Z6836 u68 68) u94 94),Z2768,Z2768⟩,Z3644⟩,⟨⟨(R u20 Z979 20),Z5313,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2081 104),Z6087,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2953 113),(R Z7178 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3859⟩,⟨⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5464 u38 38) u102 102),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2352,Z6435,Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R Z7441 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4410,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1287,Z5537,Z1287,Z1287⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6504 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3217,(R (R Z7637 u92 92) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z308 15),Z4640,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1518,(R (R Z5723 u38 38) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2622 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z7841,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z727 15),Z5094,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1850 104),(R Z5966 u68 68),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2814 63),(R Z6878 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3710⟩,⟨⟨Z1071,Z5351,Z1071,Z1071⟩,⟨Z2144,(R Z6196 u82 82),Z2144,Z2144⟩,⟨Z3009,(R (R Z7235 u82 82) u92 92),Z3009,Z3009⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4460,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1344,Z5577,Z1344,Z1344⟩,⟨(R (R Z2479 u40 40) u44 44),Z6555,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R Z7682 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4718,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1629,(R Z5761 u106 106),Z1629,Z1629⟩,⟨Z2668,(R Z6764 u68 68),Z2668,Z2668⟩,Z3515⟩,⟨⟨(R u15 Z762 15),(R Z5131 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R Z5998 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6929,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3759⟩,⟨⟨(R u88 Z1106 88),(R (R Z5373 u38 38) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6228 u82 82),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u127 Z3057 127),(R Z7282 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4518 u38 38) u102 102),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z1412 20),Z5648,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2531 113),Z6595,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z7720 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R Z4817 u38 38) u102 102),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R Z1737 u38 38),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),(R (R Z6819 u68 68) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨Z960,(R (R (R Z5158 u38 38) u102 102) u106 106),Z960,Z960⟩,⟨(R u104 Z2063 104),Z6039,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6999,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3823⟩,⟨⟨(R u88 Z1212 88),(R Z5401 u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2338,Z6335,Z2338,Z2338⟩,⟨Z3108,(R Z7343 u94 94),Z3108,Z3108⟩,Z4262⟩⟩,⟨⟨⟨Z247,(R (R Z4597 u38 38) u102 102),Z247,Z247⟩,⟨Z1502,(R (R Z5678 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z6668,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),Z7766,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4870 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,(R (R Z5813 u38 38) u102 102),Z1809,Z1809⟩,⟨(R Z2778 u38 38),(R Z6840 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3651⟩,⟨⟨(R u20 Z986 20),Z5328,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2086,Z6095,Z2086,Z2086⟩,⟨Z2965,(R Z7187 u82 82),Z2965,Z2965⟩,Z3863⟩,⟨⟨Z1242,(R (R Z5480 u38 38) u102 102),Z1242,Z1242⟩,⟨Z2360,(R (R Z6451 u92 92) u94 94),Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z7451,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1292,Z5547,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6520 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u94 94),(R (R Z7642 u92 92) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4660 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5748,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6728 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3452⟩,⟨⟨(R u15 Z732 15),Z5105,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z1858 108),(R Z5978 u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2837 127),(R Z6901 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3721⟩,⟨⟨Z1076,(R Z5356 u106 106),Z1076,Z1076⟩,⟨(R Z2212 u44 44),(R Z6202 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3015 u106 106),(R (R Z7245 u82 82) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4470,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5599 u38 38) u102 102),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u49 Z2510 49),Z6560,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z7686 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4730,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1659,(R Z5772 u106 106),Z1659,Z1659⟩,⟨Z2684,(R Z6776 u68 68),Z2684,Z2684⟩,Z3525⟩,⟨⟨Z811,Z5138,Z811,Z811⟩,⟨Z1989,(R Z6008 u68 68),Z1989,Z1989⟩,⟨(R u104 Z2888 104),Z6937,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3763⟩,⟨⟨Z1145,Z5380,Z1145,Z1145⟩,⟨Z2295,Z6255,Z2295,Z2295⟩,⟨Z3068,(R Z7291 u82 82),Z3068,Z3068⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4542,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1470,Z5658,Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z6616,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z7729 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4827,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1762 u106 106),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2733 113),(R (R Z6825 u68 68) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨(R Z965 u84 84),(R (R Z5162 u38 38) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2073 104),(R Z6055 u92 92),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2927 49),Z7031,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3829⟩,⟨⟨(R u88 Z1222 88),Z5414,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2342,Z6343,Z2342,Z2342⟩,⟨(R Z3119 u92 92),(R Z7352 u94 94),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4270⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4604 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1506,Z5704,Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z6695,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,Z7783,Z3316,Z3316⟩⟩,⟨⟨Z669,Z5075,Z669,Z669⟩,⟨Z1813,(R Z5845 u106 106),Z1813,Z1813⟩,⟨Z2790,(R Z6846 u68 68),Z2790,Z2790⟩,Z3665⟩,⟨⟨Z1023,Z5332,Z1023,Z1023⟩,⟨Z2096,(R Z6174 u82 82),Z2096,Z2096⟩,⟨Z2979,(R Z7193 u82 82),Z2979,Z2979⟩,Z3873⟩,⟨⟨Z1259,(R Z5514 u106 106),Z1259,Z1259⟩,⟨(R Z2369 u38 38),(R Z6460 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3194,Z7486,Z3194,Z3194⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4434 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1299,(R (R Z5554 u38 38) u102 102),Z1299,Z1299⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6528 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7649 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4680,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5753 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2645,Z2645⟩,Z3488⟩,⟨⟨(R u15 Z741 15),Z5114,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R (R Z5984 u68 68) u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6907 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3737⟩,⟨⟨Z1084,Z5362,Z1084,Z1084⟩,⟨(R u108 Z2223 108),(R Z6212 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),(R Z7251 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4126⟩⟩,⟨⟨⟨Z88,Z4484,Z88,Z88⟩,⟨(R u20 Z1396 20),(R (R Z5608 u38 38) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z7694 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4758,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5783,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u84 84),(R (R Z6782 u68 68) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5145,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R Z6019 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2897 104),(R Z6972 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3769⟩,⟨⟨(R u88 Z1156 88),(R (R Z5384 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2318,Z6280,Z2318,Z2318⟩,⟨Z3093,(R Z7321 u94 94),Z3093,Z3093⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4562 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1492,Z5662,Z1492,Z1492⟩,⟨(R u113 Z2540 113),Z6623,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),Z7735,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4850 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R (R Z5805 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R (R Z6829 u68 68) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩,⟨⟨(R u20 Z972 20),Z5188,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6071,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2943 113),(R Z7173 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩,⟨⟨(R u88 (R Z1229 u84 84) 88),Z5427,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2347,(R Z6408 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R Z7424 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4288 u106 106)⟩⟩,⟨⟨⟨Z284,(R (R Z4612 u38 38) u102 102),Z284,Z284⟩,⟨Z1510,Z5715,Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6702,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,Z7793,Z3321,Z3321⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z5079 u38 38) u102 102),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨Z2801,(R Z6852 u68 68),Z2801,Z2801⟩,Z3680⟩,⟨⟨Z1048,Z5336,Z1048,Z1048⟩,⟨Z2109,(R (R Z6186 u82 82) u92 92),Z2109,Z2109⟩,⟨Z2987,(R (R Z7215 u82 82) u92 92),Z2987,Z2987⟩,Z3878⟩,⟨⟨Z1265,(R (R Z5523 u38 38) u102 102),Z1265,Z1265⟩,⟨Z2377,(R Z6483 u92 92),Z2377,Z2377⟩,⟨Z3198,(R Z7578 u94 94),Z3198,Z3198⟩,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4400,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1283,(R (R Z5533 u38 38) u102 102),Z1283,Z1283⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6496 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3211,(R (R Z7633 u92 92) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z296 u102 102),Z4628,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1515,(R (R Z5720 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2598 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,Z7837,Z3375,Z3375⟩⟩,⟨⟨(R u74 Z715 74),Z5087,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5962 u68 68) u82 82),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2806,(R Z6870 u68 68),Z2806,Z2806⟩,Z3699⟩,⟨⟨Z1058,(R (R Z5343 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2135,(R (R Z6192 u82 82) u94 94),Z2135,Z2135⟩,⟨Z3002,(R (R Z7230 u82 82) u92 92),Z3002,Z3002⟩,(R (R Z3938 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R Z5568 u106 106),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6540,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),(R Z7674 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z353,Z4712,Z353,Z353⟩,⟨Z1619,(R (R Z5758 u38 38) u102 102),Z1619,Z1619⟩,⟨(R u20 Z2665 20),(R (R Z6761 u68 68) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3508⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z5127,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z1911,(R Z5994 u68 68),Z1911,Z1911⟩,⟨Z2859,(R Z6916 u82 82),Z2859,Z2859⟩,Z3749⟩,⟨⟨Z1095,Z5369,Z1095,Z1095⟩,⟨(R u108 Z2276 108),(R Z6224 u82 82),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3050 127),(R Z7262 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1405 20),(R (R Z5624 u38 38) u102 102),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2528 113),Z6590,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z7708 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z4790 u38 38) u102 102),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1712,(R (R Z5791 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2700,(R (R Z6806 u68 68) u92 92),Z2700,Z2700⟩,Z3613⟩,⟨⟨Z889,Z5153,Z889,Z889⟩,⟨Z2029,(R Z6028 u68 68),Z2029,Z2029⟩,⟨(R u104 Z2902 104),(R Z6991 u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3813⟩,⟨⟨Z1181,(R (R Z5389 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨Z3099,(R Z7340 u92 92),Z3099,Z3099⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4592 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1497 u94 94),(R (R Z5674 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z6663,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z7756,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4864,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1791,(R (R Z5810 u38 38) u102 102),Z1791,Z1791⟩,⟨(R Z2774 u38 38),(R (R Z6837 u68 68) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3645⟩,⟨⟨(R u20 Z980 20),(R (R Z5318 u38 38) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6090,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2955 113),(R Z7184 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩,⟨⟨Z1235,Z5471,Z1235,Z1235⟩,⟨Z2354,Z6436,Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R Z7442 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1288,Z5538,Z1288,Z1288⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6511 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3220,(R (R Z7639 u92 92) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z309 15),Z4648,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1519,(R (R Z5724 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2623 113),(R (R Z6720 u68 68) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z7849,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),Z5098,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 Z1852 108),(R Z5967 u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2815 63),(R Z6880 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3713⟩,⟨⟨Z1072,Z5352,Z1072,Z1072⟩,⟨Z2153,(R Z6198 u82 82),Z2153,Z2153⟩,⟨(R Z3012 u106 106),(R (R Z7236 u82 82) u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1366,Z5583,Z1366,Z1366⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6556,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3248 127),(R Z7683 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4720,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1630 u24 24),(R Z5768 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2678,(R (R Z6767 u68 68) u92 92),Z2678,Z2678⟩,Z3517⟩,⟨⟨(R u15 Z766 15),Z5134,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R Z5999 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6934 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3760⟩,⟨⟨(R u88 Z1118 88),(R Z5375 u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6231 u82 82),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3061 127),(R Z7287 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4519 u38 38) u102 102),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1447,Z5653,Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6607,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z7722 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z4819 u106 106),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5798 u38 38) u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2727 113),(R (R Z6820 u68 68) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨Z961,(R (R Z5159 u38 38) u102 102),Z961,Z961⟩,⟨(R u104 Z2064 104),Z6043,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2912,Z7006,Z2912,Z2912⟩,Z3826⟩,⟨⟨(R u88 Z1216 88),(R Z5402 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2339,Z6336,Z2339,Z2339⟩,⟨(R u108 Z3109 108),(R Z7349 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4264⟩⟩,⟨⟨⟨Z249,(R (R Z4600 u38 38) u102 102),Z249,Z249⟩,⟨Z1503,(R (R Z5679 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z6672,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z7767,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4872 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1810,(R (R Z5814 u38 38) u102 102),Z1810,Z1810⟩,⟨(R Z2779 u38 38),(R Z6842 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3654⟩,⟨⟨(R u20 Z990 20),Z5329,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2089,Z6096,Z2089,Z2089⟩,⟨Z2968,(R (R Z7190 u82 82) u92 92),Z2968,Z2968⟩,Z3864⟩,⟨⟨Z1247,Z5509,Z1247,Z1247⟩,⟨Z2361,(R (R Z6452 u92 92) u94 94),Z2361,Z2361⟩,⟨(R u127 Z3166 127),Z7458,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4426,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1293,Z5548,Z1293,Z1293⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6522 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u94 94),(R Z7643 u92 92),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4668 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5749,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6729 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3456⟩,⟨⟨(R u15 Z734 15),(R (R Z5106 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5979 u68 68),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u127 Z2840 127),(R Z6902 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3722⟩,⟨⟨Z1081,Z5358,Z1081,Z1081⟩,⟨(R Z2214 u44 44),(R Z6203 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3016 u106 106),(R (R Z7246 u82 82) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4476,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5601 u106 106),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u49 Z2511 49),Z6563,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z7687 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4732,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5773 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2685,(R Z6777 u68 68),Z2685,Z2685⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5139 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),(R Z6015 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2889 88),Z6942,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3764⟩,⟨⟨(R Z1151 u24 24),Z5381,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2300,Z6256,Z2300,Z2300⟩,⟨Z3071,(R Z7292 u82 82),Z3071,Z3071⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4550,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1471,Z5659,Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z6618,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z7730 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4836,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5802 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2738 113),(R (R Z6826 u68 68) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨(R Z966 u84 84),(R (R Z5163 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2074 104),(R Z6059 u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2930 49),Z7033,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩,⟨⟨(R u88 Z1223 88),Z5415,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2343,Z6344,Z2343,Z2343⟩,⟨Z3124,Z7392,Z3124,Z3124⟩,(R (R Z4278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4606 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1507,Z5706,Z1507,Z1507⟩,⟨(R u113 Z2570 113),Z6696,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,Z7784,Z3317,Z3317⟩⟩,⟨⟨Z671,Z5076,Z671,Z671⟩,⟨Z1814,(R Z5846 u106 106),Z1814,Z1814⟩,⟨Z2794,(R Z6847 u68 68),Z2794,Z2794⟩,Z3666⟩,⟨⟨Z1025,(R Z5333 u106 106),Z1025,Z1025⟩,⟨Z2104,(R Z6176 u82 82),Z2104,Z2104⟩,⟨Z2981,(R Z7198 u82 82),Z2981,Z2981⟩,Z3874⟩,⟨⟨Z1260,Z5517,Z1260,Z1260⟩,⟨Z2371,(R Z6472 u92 92),Z2371,Z2371⟩,⟨Z3195,(R (R Z7567 u92 92) u94 94),Z3195,Z3195⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4436 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1301,(R (R Z5555 u38 38) u102 102),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6532 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7650 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4692,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5754 u38 38) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R (R (R Z6753 u68 68) u82 82) u94 94),Z2647,Z2647⟩,Z3491⟩,⟨⟨(R u79 Z748 79),Z5116,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),(R (R Z5988 u68 68) u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6908 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3739⟩,⟨⟨Z1085,Z5363,Z1085,Z1085⟩,⟨(R Z2241 u75 75),(R Z6219 u82 82),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u63 Z3025 63),(R Z7253 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4492,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1398,Z5615,Z1398,Z1398⟩,⟨(R u49 Z2524 49),Z6577,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R Z7695 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4759 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5784,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u84 84),(R Z6783 u68 68),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5146,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R Z6022 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2898 88),(R Z6979 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3773⟩,⟨⟨(R u88 Z1158 88),(R (R Z5385 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2319,Z6300,Z2319,Z2319⟩,⟨(R Z3094 u44 44),(R (R Z7332 u92 92) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4564 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1493,(R (R Z5663 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z6624,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z7737,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4854,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1786,(R (R Z5806 u38 38) u102 102),Z1786,Z1786⟩,⟨(R u113 Z2745 113),(R (R Z6830 u68 68) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩,⟨⟨(R u20 Z973 20),Z5189,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6072,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2946 113),(R Z7175 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3848⟩,⟨⟨(R u88 (R Z1230 u84 84) 88),Z5430,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2348,Z6411,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z7431 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4298⟩⟩,⟨⟨⟨Z287,(R (R Z4616 u38 38) u102 102),Z287,Z287⟩,⟨Z1511,Z5716,Z1511,Z1511⟩,⟨(R Z2593 u82 82),Z6703,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3324,Z7794,Z3324,Z3324⟩⟩,⟨⟨Z695,(R Z5081 u106 106),Z695,Z695⟩,⟨Z1821,Z5872,Z1821,Z1821⟩,⟨(R Z2802 u102 102),(R Z6853 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3683⟩,⟨⟨Z1051,Z5337,Z1051,Z1051⟩,⟨(R Z2130 u106 106),(R (R Z6187 u82 82) u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2989,(R (R Z7216 u82 82) u94 94),Z2989,Z2989⟩,Z3879⟩,⟨⟨Z1267,(R Z5525 u106 106),Z1267,Z1267⟩,⟨Z2378,(R Z6484 u92 92),Z2378,Z2378⟩,⟨Z3200,(R Z7579 u94 94),Z3200,Z3200⟩,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4406,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1285,(R Z5535 u106 106),Z1285,Z1285⟩,⟨(R Z2397 u106 106),(R Z6499 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3214,(R (R Z7634 u92 92) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R Z297 u102 102),Z4632,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1516,(R (R Z5721 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z6715 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z7839,Z3378,Z3378⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5088,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u104 Z1845 104),(R (R Z5963 u68 68) u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2808 63),(R Z6871 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩,⟨⟨Z1063,(R Z5345 u106 106),Z1063,Z1063⟩,⟨Z2141,(R Z6194 u82 82),Z2141,Z2141⟩,⟨Z3004,(R (R Z7232 u82 82) u92 92),Z3004,Z3004⟩,(R (R Z3939 u38 38) u102 102)⟩⟩,⟨⟨⟨Z35,Z4456,Z35,Z35⟩,⟨Z1341,(R Z5571 u106 106),Z1341,Z1341⟩,⟨(R Z2477 u44 44),Z6547,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3242 63),(R Z7675 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4714,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1627 u24 24),(R (R Z5759 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2666 20),(R (R Z6762 u68 68) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3510⟩,⟨⟨(R u15 Z760 15),Z5128,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),(R Z5995 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2881 u24 24),Z6917,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3756⟩,⟨⟨Z1096,Z5371,Z1096,Z1096⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6226 u82 82),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u127 Z3051 127),(R Z7263 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R Z5636 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2529 113),Z6591,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z7711 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4803,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1735 u38 38),(R (R Z5792 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6807 u68 68) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3614⟩,⟨⟨Z917,Z5156,Z917,Z917⟩,⟨(R u104 Z2061 104),(R Z6035 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u88 Z2903 88),Z6992,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3816⟩,⟨⟨(R u88 Z1210 88),(R Z5390 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨(R u108 Z3100 108),(R Z7341 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1499,(R (R Z5676 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6664,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),Z7763,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4866,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1798,(R (R Z5811 u38 38) u102 102),Z1798,Z1798⟩,⟨(R Z2776 u38 38),(R (R Z6838 u68 68) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3647⟩,⟨⟨(R u20 Z984 20),(R Z5320 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2083,Z6091,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z7185 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩,⟨⟨Z1236,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1236,Z1236⟩,⟨Z2355,Z6438,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z7444,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4420,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1289,Z5541,Z1289,Z1289⟩,⟨Z2401,(R Z6512 u94 94),Z2401,Z2401⟩,⟨Z3224,(R (R Z7640 u92 92) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z317 15),(R Z4654 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1520,(R Z5736 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2624 113),(R Z6721 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,Z7850,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),Z5103,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5968 u68 68),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u63 Z2826 63),(R Z6881 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3718⟩,⟨⟨Z1074,Z5353,Z1074,Z1074⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z6199 u82 82),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3013,(R (R Z7237 u82 82) u92 92),Z3013,Z3013⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4466,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1382,(R (R Z5589 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u104 Z2494 104),Z6558,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3249 127),(R Z7684 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4724,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1631 u24 24),(R Z5769 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2679,(R (R Z6768 u68 68) u94 94),Z2679,Z2679⟩,Z3521⟩,⟨⟨(R u15 Z767 15),Z5135,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R Z6000 u68 68),Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6935 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3761⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z5378,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6232 u82 82),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u127 Z3062 127),(R Z7289 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4152⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4520 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1452,(R (R Z5654 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6608,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R Z7727 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u74 Z502 74),Z4822,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5799 u38 38) u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2731 113),(R (R Z6821 u68 68) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨Z962,(R (R Z5160 u38 38) u102 102),Z962,Z962⟩,⟨(R u104 Z2065 104),Z6044,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2920 49),Z7007,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3827⟩,⟨⟨(R u88 Z1217 88),Z5411,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2340,Z6338,Z2340,Z2340⟩,⟨(R u108 Z3111 108),(R Z7350 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4266⟩⟩,⟨⟨⟨Z261,(R (R Z4601 u38 38) u102 102),Z261,Z261⟩,⟨Z1504,(R Z5692 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6691,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),Z7768,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4894,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1811,(R (R Z5815 u38 38) u102 102),Z1811,Z1811⟩,⟨Z2781,(R Z6844 u68 68),Z2781,Z2781⟩,Z3661⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5330,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2090,(R Z6170 u82 82),Z2090,Z2090⟩,⟨Z2977,(R (R Z7191 u82 82) u94 94),Z2977,Z2977⟩,Z3866⟩,⟨⟨Z1251,Z5510,Z1251,Z1251⟩,⟨Z2364,(R Z6455 u92 92),Z2364,Z2364⟩,⟨Z3175,Z7459,Z3175,Z3175⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4430,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1295,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6524 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u94 94),(R Z7646 u92 92),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4672 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5751,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3458⟩,⟨⟨(R u15 Z735 15),(R Z5108 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R (R Z5982 u68 68) u92 92),Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R (R Z6905 u82 82) u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩,⟨⟨Z1082,Z5359,Z1082,Z1082⟩,⟨(R u108 Z2217 108),(R Z6204 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3017 u106 106),(R (R Z7247 u82 82) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4478 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1393 u75 75),Z5604,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u49 Z2514 49),Z6568,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R Z7688 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4754,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5775,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2687,(R Z6778 u68 68),Z2687,Z2687⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R Z6016 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2892 88),Z6944,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3765⟩,⟨⟨(R Z1153 u24 24),(R (R Z5382 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2303,Z6264,Z2303,Z2303⟩,⟨Z3086,(R Z7296 u94 94),Z3086,Z3086⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4554 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1490,Z5660,Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6619,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7731 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4838,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R (R Z5803 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z6827 u68 68) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3633⟩,⟨⟨(R Z967 u84 84),(R (R Z5164 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2075 104),Z6063,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2932 49),Z7034,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩,⟨⟨(R u88 Z1224 88),Z5417,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2344,Z6348,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z7395,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4608 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1508,Z5707,Z1508,Z1508⟩,⟨(R u113 Z2572 113),Z6697,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z7786,Z3318,Z3318⟩⟩,⟨⟨Z691,Z5077,Z691,Z691⟩,⟨Z1815,Z5853,Z1815,Z1815⟩,⟨Z2797,(R Z6848 u68 68),Z2797,Z2797⟩,Z3668⟩,⟨⟨Z1037,Z5334,Z1037,Z1037⟩,⟨Z2105,(R Z6182 u82 82),Z2105,Z2105⟩,⟨Z2984,(R Z7199 u82 82),Z2984,Z2984⟩,Z3875⟩,⟨⟨Z1262,Z5521,Z1262,Z1262⟩,⟨(R Z2372 u38 38),(R Z6480 u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3196,(R Z7574 u92 92),Z3196,Z3196⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4440,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1303,(R (R Z5556 u38 38) u102 102),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6535,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7651 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4696,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5755 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2653,(R (R Z6754 u68 68) u82 82),Z2653,Z2653⟩,Z3493⟩,⟨⟨(R u79 Z749 79),Z5117,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),(R Z5990 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6913 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3742⟩,⟨⟨Z1086,(R (R Z5364 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u108 Z2273 108),(R Z6220 u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3037 63),(R Z7254 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4498,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1399 20),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2525 113),Z6579,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7696 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4764,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5785,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u84 84),(R Z6784 u68 68),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5147,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R Z6023 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2899 104),(R Z6980 u92 92),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3774⟩,⟨⟨(R u88 Z1159 88),(R (R Z5386 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2326,(R Z6307 u94 94),Z2326,Z2326⟩,⟨(R Z3095 u44 44),(R Z7333 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4568,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1494 u94 94),Z5668,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),Z6628,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z7739,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4855,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1787,(R (R Z5807 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2750,(R (R Z6833 u68 68) u94 94),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R u20 Z974 20),Z5191,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6079,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3854⟩,⟨⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5445 u38 38) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2349,Z6412,Z2349,Z2349⟩,⟨(R u127 Z3152 127),(R Z7432 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4300⟩⟩,⟨⟨⟨Z290,(R (R Z4618 u38 38) u102 102),Z290,Z290⟩,⟨Z1512,(R (R Z5717 u38 38) u102 102),Z1512,Z1512⟩,⟨Z2594,Z6704,Z2594,Z2594⟩,⟨Z3326,Z7795,Z3326,Z3326⟩⟩,⟨⟨(R u74 Z702 74),Z5083,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1822,Z5938,Z1822,Z1822⟩,⟨(R Z2803 u102 102),(R Z6854 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3684⟩,⟨⟨Z1052,Z5339,Z1052,Z1052⟩,⟨(R Z2131 u106 106),(R (R Z6188 u82 82) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,(R Z7226 u82 82),Z2992,Z2992⟩,Z3880⟩,⟨⟨Z1273,Z5528,Z1273,Z1273⟩,⟨Z2384,(R Z6491 u92 92),Z2384,Z2384⟩,⟨Z3201,(R Z7584 u94 94),Z3201,Z3201⟩,(R (R Z4386 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4408,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1286,Z5536,Z1286,Z1286⟩,⟨(R Z2398 u102 102),(R Z6503 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3215,(R (R Z7635 u92 92) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z299 u102 102),Z4636,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1517,(R (R Z5722 u38 38) u102 102),Z1517,Z1517⟩,⟨(R u113 Z2621 113),(R Z6716 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z7840,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5093 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5964 u68 68) u82 82),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u63 Z2811 63),(R Z6873 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3708⟩,⟨⟨Z1070,Z5350,Z1070,Z1070⟩,⟨Z2142,(R Z6195 u82 82),Z2142,Z2142⟩,⟨Z3006,(R (R Z7234 u82 82) u92 92),Z3006,Z3006⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,Z5573,Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z6548,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3244 63),(R Z7677 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4716,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1628 u24 24),(R (R Z5760 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u20 Z2667 20),(R (R Z6763 u68 68) u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3512⟩,⟨⟨(R u15 Z761 15),(R (R Z5129 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),(R Z5996 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6921 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3758⟩,⟨⟨(R u88 Z1105 88),Z5372,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6227 u82 82),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3056 127),(R Z7279 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4517 u38 38) u102 102),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u20 Z1409 20),Z5643,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2530 113),Z6594,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z7719 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4815,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1736,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2707 49),(R (R (R Z6818 u68 68) u92 92) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3615⟩,⟨⟨(R u20 Z922 20),(R (R Z5157 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2062 104),(R Z6036 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6998,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3817⟩,⟨⟨(R u88 Z1211 88),(R Z5399 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2331,Z6328,Z2331,Z2331⟩,⟨(R u108 Z3105 108),(R Z7342 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1501,(R (R Z5677 u38 38) u102 102),Z1501,Z1501⟩,⟨(R u49 Z2548 49),Z6667,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),Z7765,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R (R Z5812 u38 38) u102 102),Z1808,Z1808⟩,⟨(R Z2777 u38 38),(R Z6839 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3649⟩,⟨⟨(R u20 Z985 20),Z5327,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2084,Z6092,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z7186 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3862⟩,⟨⟨Z1239,(R (R Z5477 u38 38) u102 102),Z1239,Z1239⟩,⟨Z2358,(R (R Z6450 u92 92) u94 94),Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z7450,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4334 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1290,(R (R Z5542 u38 38) u102 102),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6519 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u94 94),(R (R Z7641 u92 92) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4658 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1522,(R Z5737 u106 106),Z1522,Z1522⟩,⟨(R u113 Z2632 113),(R Z6722 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3399⟩,⟨⟨(R u15 Z731 15),Z5104,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1856 104),(R Z5970 u68 68),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2834 127),(R Z6882 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3719⟩,⟨⟨Z1075,(R (R Z5354 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2203,(R Z6200 u82 82),Z2203,Z2203⟩,⟨(R Z3014 u106 106),(R (R Z7244 u82 82) u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4468,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5598,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6559,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3250 127),(R Z7685 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4726,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z5770 u106 106),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨Z2681,(R Z6775 u68 68),Z2681,Z2681⟩,Z3524⟩,⟨⟨(R u15 Z768 15),Z5136,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z6007 u68 68),Z1977,Z1977⟩,⟨Z2886,Z6936,Z2886,Z2886⟩,Z3762⟩,⟨⟨Z1129,Z5379,Z1129,Z1129⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z6246 u92 92),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u127 Z3063 127),(R Z7290 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4154 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,Z4522,Z194,Z194⟩,⟨Z1464,(R Z5656 u106 106),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6615,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7728 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4825,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R Z1761 u102 102),(R (R (R Z5800 u38 38) u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨(R Z964 u84 84),(R (R Z5161 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2066 104),Z6051,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2921 49),Z7023,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3828⟩,⟨⟨(R u88 Z1218 88),Z5413,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2341,Z6340,Z2341,Z2341⟩,⟨(R u108 Z3114 108),(R Z7351 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4268⟩⟩,⟨⟨⟨Z268,(R (R Z4602 u38 38) u102 102),Z268,Z268⟩,⟨Z1505,Z5698,Z1505,Z1505⟩,⟨(R u113 Z2568 113),Z6692,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),Z7770,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5074,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,(R (R Z5816 u38 38) u102 102),Z1812,Z1812⟩,⟨Z2788,(R Z6845 u68 68),Z2788,Z2788⟩,Z3663⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R (R Z5331 u38 38) u102 102),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2095,(R Z6172 u82 82),Z2095,Z2095⟩,⟨Z2978,(R Z7192 u82 82),Z2978,Z2978⟩,Z3868⟩,⟨⟨Z1254,(R (R Z5512 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2367,(R Z6456 u92 92),Z2367,Z2367⟩,⟨Z3177,Z7485,Z3177,Z3177⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1297,(R (R Z5553 u38 38) u102 102),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6527 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u94 94),(R Z7648 u92 92),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z335 79),Z4676,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5752,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3465⟩,⟨⟨(R u15 Z739 15),Z5111,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1885,(R (R Z5983 u68 68) u92 92),Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R (R Z6906 u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩,⟨⟨Z1083,Z5361,Z1083,Z1083⟩,⟨(R u108 Z2218 108),(R Z6211 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,(R Z7248 u82 82),Z3018,Z3018⟩,Z4046⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4480 u38 38) u102 102),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1395,Z5606,Z1395,Z1395⟩,⟨(R u49 Z2515 49),Z6571,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),(R Z7693 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4757,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5779,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2694,(R (R Z6781 u68 68) u92 92),Z2694,Z2694⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5144,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),(R Z6018 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6971 u92 92) u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3767⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z5383 u38 38) u102 102) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2312,Z6272,Z2312,Z2312⟩,⟨(R Z3092 u44 44),Z7304,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4556 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1491,Z5661,Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6620,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z7732 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,(R (R Z4840 u38 38) u102 102),Z618,Z618⟩,⟨Z1770,(R (R Z5804 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2743 113),(R (R Z6828 u68 68) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩,⟨⟨Z969,(R Z5177 u106 106),Z969,Z969⟩,⟨(R u104 Z2076 104),Z6067,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2940 113),Z7036,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩,⟨⟨(R u88 Z1228 88),(R (R Z5422 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2345,(R Z6404 u92 92),Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R (R Z7423 u92 92) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4282⟩⟩,⟨⟨⟨Z281,(R (R Z4610 u38 38) u102 102),Z281,Z281⟩,⟨Z1509,(R (R Z5708 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2573 113),Z6700,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,Z7791,Z3320,Z3320⟩⟩,⟨⟨(R Z693 u10 10),Z5078,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1817,Z5863,Z1817,Z1817⟩,⟨(R Z2800 u102 102),(R Z6850 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3670⟩,⟨⟨Z1046,Z5335,Z1046,Z1046⟩,⟨Z2108,(R Z6184 u82 82),Z2108,Z2108⟩,⟨Z2986,(R Z7200 u82 82),Z2986,Z2986⟩,Z3876⟩,⟨⟨Z1264,Z5522,Z1264,Z1264⟩,⟨(R Z2374 u38 38),(R Z6482 u92 92),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3197,(R Z7577 u92 92),Z3197,Z3197⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4450,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1306,(R (R Z5557 u38 38) u102 102),Z1306,Z1306⟩,⟨Z2454,Z6536,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R Z7656 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4708,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5756 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u20 Z2654 20),(R (R Z6755 u68 68) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3495⟩,⟨⟨(R u79 Z750 79),(R (R Z5118 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R Z5991 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6914 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3745⟩,⟨⟨Z1093,(R Z5366 u106 106),Z1093,Z1093⟩,⟨(R u108 Z2274 108),(R Z6222 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3045 127),(R Z7255 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,(R (R Z5621 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6587,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z7702 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4785,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u84 84),(R Z6790 u68 68),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3591⟩,⟨⟨(R u20 Z875 20),(R (R Z5148 u38 38) u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 Z2010 104),(R Z6024 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2900 88),(R Z6988 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3794⟩,⟨⟨(R u88 Z1161 88),(R (R Z5387 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2327,(R Z6308 u94 94),Z2327,Z2327⟩,⟨(R Z3096 u44 44),(R Z7337 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4572,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1495 u94 94),Z5671,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),Z6659,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),Z7740,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4857,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,(R (R Z5808 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2753,(R (R Z6835 u68 68) u94 94),Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u20 Z978 20),Z5192,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6080,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2952 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3858⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5455 u38 38) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2351,Z6415,Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R Z7440 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4302⟩⟩,⟨⟨⟨Z294,(R (R Z4620 u38 38) u102 102),Z294,Z294⟩,⟨Z1513,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2596 49),Z6706,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,Z7812,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z704 74),Z5084,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1828,(R Z5955 u68 68),Z1828,Z1828⟩,⟨(R Z2804 u102 102),(R Z6855 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3686⟩,⟨⟨Z1053,Z5341,Z1053,Z1053⟩,⟨(R Z2133 u106 106),(R (R Z6190 u82 82) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,(R (R (R Z7227 u82 82) u92 92) u94 94),Z2995,Z2995⟩,Z3881⟩,⟨⟨Z1274,Z5531,Z1274,Z1274⟩,⟨Z2390,(R Z6492 u92 92),Z2390,Z2390⟩,⟨Z3208,(R Z7587 u94 94),Z3208,Z3208⟩,(R (R Z4388 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24436 ok24436)
