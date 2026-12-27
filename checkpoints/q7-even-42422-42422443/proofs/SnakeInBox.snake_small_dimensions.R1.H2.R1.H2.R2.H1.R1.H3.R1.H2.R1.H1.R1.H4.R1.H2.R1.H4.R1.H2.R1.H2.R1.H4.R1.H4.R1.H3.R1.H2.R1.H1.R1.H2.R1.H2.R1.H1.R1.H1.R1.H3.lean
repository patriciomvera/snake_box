import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 120959433146436) (lf 57349)) (node (lf 89464347826477860678582280) (lf 113254932742168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 133605361377491) (lf 9150539925943575281722) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 7231952413996934955016) (lf 16980549861) (lf 16980549861))) (node (node (lf 10470162564) (lf 954870335600754742) (lf 10470162564) (lf 10470162564)) (node (lf 135801968418983) (lf 7896071240443822080028) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 963886874261880908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 114359142055956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838675991) (lf 6862945479326081286160) (lf 5838675991) (lf 5838675991)) (node (lf 140750441922720) (lf 8265006128515753967656) (lf 140750441922720) (lf 140750441922720)) (node (lf 876645) (lf 108864469516324) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 801731996492890150) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 9150539902853831098384) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 954858784151928878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958123) (lf 14094426194) (lf 1958123) (lf 1958123)) (node (lf 3260741) (lf 16375513136) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 114362765934666) (lf 2483101701)) (node (lf 11142328850567662002190) (lf 1117005965339246616) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 64327672045589) (lf 963875879145537600) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 7748515291257270468616) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898505) (lf 113262784528456) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279021593) (lf 7896134290838605381660) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057741) (lf 8265105228598277226574) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105595) (lf 4026925092) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 7600842263873569800208) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 1134999473396219944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 122609103093808) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 114360350015526) (lf 3473693) (lf 3473693))) (node (node (lf 15101075617) (lf 981870486713761816) (lf 15101075617) (lf 15101075617)) (node (lf 44535523139655) (lf 9298167915131978907694) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958095) (lf 884831) (lf 1958095) (lf 1958095)) (node (lf 3391821) (lf 107764488110136) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 954870333050617872) (lf 14093746258) (lf 4765048839)) (node (lf 11289920815357025861650) (lf 6862945485923151052828) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098999269653364884) (lf 9298140903429819285568) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284712) (lf 9002956938666584981512) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422724115) (lf 981901280086278228) (lf 3422724115) (lf 3422724115)) (node (lf 12550824091) (lf 6862972514117985091624) (lf 12550824091) (lf 12550824091)) (node (lf 123709890928797) (lf 1564767) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067553) (lf 114354578489380) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 9297996761853464100880) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 9298140890235679752232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1564732) (lf 7449944167) (lf 7449944167)) (node (lf 3424553) (lf 120952453562416) (lf 3424553) (lf 3424553))) (node (node (lf 127005338443943) (lf 1134999473395925016) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 1116992771199664182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 9002677715489687502856) (lf 7852679251) (lf 7852679251)) (node (lf 3424597) (lf 909834881834975292) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40134926082057) (lf 878297596123529256) (lf 40134926082057) (lf 40134926082057)) (node (lf 134152768077972) (lf 7822203199355556839452) (lf 134152768077972) (lf 134152768077972)) (node (lf 51133398278219) (lf 1135020364117164104) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 945837291111579668) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 963849490866044944) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 8264961092519480180776) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 990866691188293640) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 990902974870536228) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 1134986279256653840) (lf 188431) (lf 188431)) (node (lf 57729796874309) (lf 9297996778346138517550) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 13289119814) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506491) (lf 1044943972181000240) (lf 3506491) (lf 3506491))) (node (node (lf 31339370061863) (lf 1135007169977434136) (lf 31339370061863) (lf 31339370061863)) (node (lf 15101206673) (lf 8265006138411358617658) (lf 15101206673) (lf 15101206673)) (node (lf 68727597867093) (lf 8560036922513145774088) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375457) (lf 14093533244) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155655) (lf 3277173) (lf 8560280149878373056580) (lf 155655)) (node (lf 128105521160329) (lf 123151745351704) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929188018558074372242) (lf 9298167921729048674362) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 101164197019656) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 102259682132003) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 85767007830044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 1135023662652096588) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754468946140) (lf 9932996628) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282159239) (lf 7600815242275805528080) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 927833887450136616) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1564708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 945847186716229670) (lf 3178773) (lf 3178773))) (node (node (lf 6509830173) (lf 8265123208911926280208) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921925) (lf 1116988373153185838) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792429645) (lf 990907373118521426) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211591) (lf 127550597431344) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 127556905664586) (lf 4630814725)) (node (lf 16040452263) (lf 1117009263874179096) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 1135012667535753280) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 9002893888271801679880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389090457605750792) (lf 136352529055816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106115288719529) (lf 8043735265026314502172) (lf 106115288719529) (lf 106115288719529)) (node (lf 51132995575837) (lf 9298276019115222040654) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105535) (lf 114354578391076) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 9150368766067990708240) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 9150512894450206359592) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258149) (lf 122607492366386) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 882803388063301680) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 783718697226534936) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465358) (lf 8264979114614571089974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 16376389748) (lf 16040911055) (lf 16040911055)) (node (lf 3440975) (lf 891813888537444408) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355786375) (lf 107214061027352) (lf 134155183489116) (lf 13355786375)) (node (lf 12550824083) (lf 7600815248872875294748) (lf 12550824083) (lf 12550824083)) (node (lf 12617996332616565440534) (lf 113254932774984) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315186360) (lf 134149546344456) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10134659219) (lf 1117010368419266646) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 7600842277067709333544) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 105012487651336) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657838145) (lf 134148203708452) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832345243) (lf 7822284257551779889168) (lf 14832345243) (lf 14832345243)) (node (lf 127007486173319) (lf 7084369475098456277038) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 1004413780731969604) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 891820483057057840) (lf 3244337) (lf 3244337))) (node (node (lf 127005875364007) (lf 95662612267032) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412365) (lf 1008906378532192310) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 74770817515528) (lf 16577896691) (lf 16577896691)) (node (lf 3473751) (lf 107759387836476) (lf 3473751) (lf 3473751)))) (node (node (node (lf 92918464454791) (lf 927848736896958504) (lf 92918464454791) (lf 92918464454791)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1008923970718318664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 1098959680723877908) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187332) (lf 6198808649475800924176) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35738221944865) (lf 837761894499958824) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332555735073) (lf 882810540257738772) (lf 53332555735073) (lf 53332555735073)) (node (lf 3285391) (lf 990906273405468708) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 981863889644388368) (lf 1319063) (lf 1319063)) (node (lf 12101424440460528091144) (lf 7896071250339426730030) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16712016103) (lf 1044943972181205062) (lf 16712016103) (lf 16712016103)) (node (lf 3326269) (lf 990902974870536240) (lf 3326269) (lf 3326269))) (node (node (lf 57728185999399) (lf 1008908577555300376) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227757764691) (lf 981886979388538938) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641320661) (lf 828737101985349640) (lf 136905641320661) (lf 136905641320661)) (node (lf 3490145) (lf 16375513148) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 8117477228414757322822) (lf 1204357)) (node (lf 1044936279962468488) (lf 116553870311448) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 954868679756546112) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 882780298319200264) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 927848738507571264) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558553) (lf 1134992876326420508) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 1008926169741606988) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 882796790993436708) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 8264898028930557345808) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630403) (lf 1116985074618269736) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 127556167467044) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 882796790993616934) (lf 3375385) (lf 3375385))) (node (node (lf 4362346513) (lf 9298275985030361579536) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 9150512897748741242926) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 1099000918718709842) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342663) (lf 7748515314347014651954) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1220741) (lf 3539327) (lf 127557308317776) (lf 1220741)) (node (lf 35737416622097) (lf 1008926169741606936) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 9298086860234290741312) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164280) (lf 111059801817096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956873) (lf 119859854393420) (lf 9731956873) (lf 9731956873)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983196) (lf 8265123247394833252438) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056383) (lf 7248150564) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 819734302119346192) (lf 14698111123) (lf 14698111123)) (node (lf 56630151028807) (lf 9150539916047970631720) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852564549) (lf 11946156082) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 936849882931986480) (lf 3178789) (lf 3178789))) (node (node (lf 10773348921001831055364) (lf 92363808899096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 7822284278442500816950) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248886993) (lf 6124985639985762959368) (lf 17248886993) (lf 17248886993)) (node (lf 3211601) (lf 936849884811231288) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 116561319460888) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 8264898035527627112476) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 123151745384520) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 81367081975828) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 756683904919994384) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656064114716) (lf 8264925063722461151272) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135030266232471708) (lf 891817738707189768) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050817) (lf 13153894436) (lf 17249050817) (lf 17249050817))) (node (node (lf 14832345237) (lf 9298023783451228373008) (lf 14832345237) (lf 14832345237)) (node (lf 1035945575395639430) (lf 7896026214343152943150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 13154115652) (lf 15638257831) (lf 15638257831)) (node (lf 3309875) (lf 13153894448) (lf 3309875) (lf 3309875))) (node (node (lf 1035923583082487942) (lf 1135002771930857496) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412305) (lf 9150512902146787754038) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 9127100424) (lf 16577880275) (lf 16577880275)) (node (lf 3391835) (lf 990900775847247932) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92368171745412) (lf 95662344003630) (lf 92368171745412) (lf 92368171745412)) (node (lf 93696104730989123407855638) (lf 9150404801462079504412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 1135030259721961544) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 7453367392674450538516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312389) (lf 702640711539064848) (lf 10537312389) (lf 10537312389)) (node (lf 96716463925156082222497824) (lf 9150422822457658785832) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 106390194929471084095471648) (lf 12819005460) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3383707) (lf 14093533220) (lf 3383707) (lf 3383707))) (node (node (lf 1269911) (lf 7822347307946563190800) (lf 1269911) (lf 1269911)) (node (lf 43435877294091) (lf 95662612480046) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638241449) (lf 13557555274) (lf 15638241449) (lf 15638241449)) (node (lf 3440961) (lf 114356457701424) (lf 3440961) (lf 3440961))) (node (node (lf 57727649128485) (lf 105558217064472) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438002440724053245970) (lf 954865381221695546) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662549) (lf 936823494652854280) (lf 16443662549) (lf 16443662549)) (node (lf 3342691) (lf 9002902928456405270596) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 127556637229126) (lf 1597587)) (node (lf 1925295) (lf 138546787221528) (lf 1925295) (lf 1925295)) (node (lf 46734814781461) (lf 1116998268757803072) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 9127297032) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 1008913531800387648) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 981870486714155036) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 1135030259721961548) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 91266713174052) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345598984) (lf 6862972500923845558288) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 46734412161093) (lf 963862685006004264) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 882796792805621798) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 7674728331454972461094) (lf 3522841) (lf 3522841))) (node (node (lf 12953329821) (lf 864776894657298456) (lf 12953329821) (lf 12953329821)) (node (lf 59929625501773) (lf 9298113871936450363438) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927759) (lf 15570821224) (lf 7449927759) (lf 7449927759)) (node (lf 3539273) (lf 11946262578) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2617319431) (lf 878297594512916496) (lf 9003002014245277368400) (lf 2617319431)) (node (lf 1369129474381381648) (lf 1135030259721961496) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 134705007206549) (lf 8265105220901695832128) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775456441) (lf 936823496532164616) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027071633) (lf 963883583041880142) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 9298167939321234718810) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 891813885987192868) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569883) (lf 837748700360425488) (lf 51131384569883) (lf 51131384569883)) (node (lf 56630687883271) (lf 9150548923247225389096) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241477) (lf 12348809272) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 1044936275599491120) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 963862685005709336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 9298023804341949300790) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181819088) (lf 7674512142180183867400) (lf 17181819088) (lf 17181819088)) (node (lf 3227987) (lf 12348915768) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852209157) (lf 107212853313564) (lf 40133852209157) (lf 40133852209157)) (node (lf 16443138197) (lf 6862972507520915324956) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553951382) (lf 963883575726948424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 9932406804) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 79169669234704) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 819747495990444072) (lf 516151) (lf 516151)) (node (lf 778327) (lf 12818907144) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 1098986069003108388) (lf 2105569) (lf 2105569))) (node (node (lf 778273) (lf 963849490866438160) (lf 778273) (lf 778273)) (node (lf 40136939708425) (lf 837765193034842158) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1044942872669577284) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 1098986069003108400) (lf 3506487) (lf 3506487))) (node (node (lf 26940786663461) (lf 927841584031383576) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 9298167919530025418806) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 1098953083654012936) (lf 16309182643) (lf 16309182643)) (node (lf 3178845) (lf 111057922768956) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1197998184555724811) (lf 963877534318641198) (lf 1197998184555724811) (lf 1197998184555724811)) (node (lf 101717107957911) (lf 9150422815860589019164) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 981897974504865868) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 108861583835156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 954848892909928580) (lf 9150287701274697891856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96718788228421268019740704) (lf 7600923341861002149928) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1013431976714698912) (lf 14965669924) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 884772) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 9150512881256066826256) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 981880382318772270) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 111057922941002) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 1098993765584617520) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061833) (lf 1008911876090232856) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092925651) (lf 1116994970222952506) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 1044909887320358920) (lf 136905641205973) (lf 136905641205973)) (node (lf 3309929) (lf 114362363281476) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 127556503011396) (lf 90117)) (node (lf 101716168335497) (lf 116553870278680) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092909203) (lf 8265105217603160948794) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549845) (lf 7305739390291907379208) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171471) (lf 1116999922186387510) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 8265006121918684200988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 981901273039798348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 115458653700116) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838921751) (lf 7084306408210998558736) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231119008) (lf 9150449844055423057960) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876647) (lf 111063492804644) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 828753594659766310) (lf 3440913) (lf 3440913))) (node (node (lf 2214830105) (lf 9298113855443775946768) (lf 2214830105) (lf 2214830105)) (node (lf 119860593516738) (lf 963865983540887598) (lf 119860593516738) (lf 119860593516738)) (node (lf 16846250187) (lf 14093639762) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 1044956066809086000) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 8117504252211544850506) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 1135020364117164056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 981890277923455040) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 107761266884616) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398537) (lf 117660831105096) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526455) (lf 8265069172313467502620) (lf 12953526455) (lf 12953526455)) (node (lf 53332555702301) (lf 9298122896727891165262) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105591) (lf 107756703318052) (lf 2105591) (lf 2105591))) (node (node (lf 3959644171) (lf 7822203192758487072784) (lf 3959644171) (lf 3959644171)) (node (lf 97926681115943859833552900) (lf 7896134297435675148328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1564720) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 120957419880486) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 1008892084880637976) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 61028331806735) (lf 9298276001523035996206) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958063) (lf 1826924) (lf 1958063) (lf 1958063)) (node (lf 3457357) (lf 8117450199120411656248) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 134154512400466) (lf 9597689991)) (node (lf 12550856883) (lf 7084306414808068325404) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 9150593972437638709312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360888) (lf 120955406614536) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570207763) (lf 1008922877850550356) (lf 5570207763) (lf 5570207763)) (node (lf 16845856947) (lf 7084333443002902364200) (lf 16845856947) (lf 16845856947)) (node (lf 139103322218653) (lf 860268901815189512) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 491556) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164998020239958042) (lf 864770298124697616) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217821735768159698950) (lf 9150593959243499175976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986815079) (lf 120952655151164) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 127550328635440) (lf 3359023) (lf 3359023))) (node (node (lf 100616656707719) (lf 819750793317302296) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 1135007169977581622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 747672307484622856) (lf 7852679219) (lf 7852679219)) (node (lf 3539285) (lf 936856480001851452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79790579942186610048679940) (lf 878307491728326696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 134152768077972) (lf 8264925057125391384604) (lf 134152768077972) (lf 134152768077972)) (node (lf 67626206978123) (lf 963886874261880904) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 9932505108) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 1008885487810838544) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564847) (lf 9150404808059149271080) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 1044909887320743944) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 111057922768932) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 927820693310636048) (lf 778263) (lf 778263)) (node (lf 44535120437257) (lf 864786790799114286) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 13288333382) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522875) (lf 108858899480624) (lf 3522875) (lf 3522875))) (node (node (lf 26940786663433) (lf 864793387331960856) (lf 26940786663433) (lf 26940786663433)) (node (lf 123159329751184) (lf 9150449853951027707962) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724918087124272316500) (lf 747672312182259720) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3408225) (lf 14764703804) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3309941) (lf 1044942872938086468) (lf 155659)) (node (lf 101166412513416) (lf 136347495497752) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206032956583854226) (lf 9298276008120105762874) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147495) (lf 8560117987306438590472) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239499) (lf 954870335869190202) (lf 3154239499) (lf 3154239499)) (node (lf 9076653868811560468630) (lf 927827290380369948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 981902372551442508) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105000128732) (lf 134150351650836) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14429642887) (lf 7822176171160722800656) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 954855485617012776) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 778276) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 11140464678) (lf 3277077) (lf 3277077))) (node (node (lf 2214797329) (lf 9150566924451595370512) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140427) (lf 1135002771931103278) (lf 51132727140427) (lf 51132727140427)) (node (lf 1639378441399517284) (lf 1004423677276291154) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227975) (lf 134148204101680) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122437) (lf 3441023) (lf 13556875338) (lf 1122437)) (node (lf 1071961176664227982) (lf 1135023662652096536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 7896134310629814681664) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515496) (lf 7674737322161552801800) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10035389090458612408334) (lf 138551552344136) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 136902151184567) (lf 8265096193911231774748) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 8265105231896812109908) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 393252) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 9297942718657935556624) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276495052932) (lf 9298086847040151207976) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 882810542271004722) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 945853783786012720) (lf 3440927) (lf 3440927))) (node (node (lf 1315073083908046852) (lf 819747494782369816) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100949364644900102929432590) (lf 864791188845625398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 120953527591004) (lf 16040911023) (lf 16040911023)) (node (lf 3457359) (lf 111063023042616) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 107214597963800) (lf 15570141288) (lf 11208351879)) (node (lf 16308986035) (lf 7822176177757792567324) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248672278) (lf 116553870311496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410180968632) (lf 8560280116893024223240) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10403094675) (lf 1008926176385433690) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 7822203205952626606120) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 860285394489851912) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050873) (lf 909834881834975268) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813397) (lf 7896071233846752313360) (lf 10805813397) (lf 10805813397)) (node (lf 1035945575865442498) (lf 819750794525327406) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 945863686705791044) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 909834881834975280) (lf 3309873) (lf 3309873))) (node (node (lf 127005875298439) (lf 954858784151683096) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523155985) (lf 1116992771199696950) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 882780298319003656) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 909835981346619452) (lf 3490135) (lf 3490135)))) (node (node (node (lf 92918464454789) (lf 954870334661230632) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339772796967) (lf 819740899189112860) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1008926169741606984) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019261) (lf 101165002326036) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537312403) (lf 6420169578360718196752) (lf 10537312403) (lf 10537312403)) (node (lf 70922862567473) (lf 837761894768394280) (lf 70922862567473) (lf 70922862567473)) (node (lf 12987084341976450695248) (lf 891817739512496148) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293443) (lf 1044949469739221028) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 1008885487811264528) (lf 1319055) (lf 1319055)) (node (lf 12101532530700077023240) (lf 8265006131814288850990) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257833) (lf 108864469827654) (lf 15638257833) (lf 15638257833)) (node (lf 3350935) (lf 111057922768944) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 1116994970222805016) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834460741651) (lf 1008908577555415098) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114419) (lf 74770817613832) (lf 16712114419) (lf 16712114419)) (node (lf 3514795) (lf 120953527566396) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 114362497499206) (lf 1597573)) (node (lf 1044936279962468488) (lf 117653516156952) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 963875879145504832) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 891787497708158984) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 954870336271843392) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023607) (lf 927827290380402716) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 1117012562409111628) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 11140382756) (lf 1056863) (lf 1056863))) (node (node (lf 10330320810210796666888) (lf 9150341744470226436112) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1663171) (lf 1134999473396187176) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 12818677796) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 909818389160493094) (lf 3408153) (lf 3408153))) (node (node (lf 6509830161) (lf 756690501989793816) (lf 6509830161) (lf 6509830161)) (node (lf 59929625469003) (lf 7896161322331974303790) (lf 59929625469003) (lf 59929625469003)) (node (lf 1639378441399468108) (lf 14765514844) (lf 1639378441399468108) (lf 1639378441399468108)) (node (lf 3375433) (lf 107764085456946) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1613957) (lf 107212047581200) (lf 13959528528) (lf 1613957)) (node (lf 35737416572945) (lf 1117012562409111576) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470319253) (lf 8265096213702441074752) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259417144) (lf 8117477194329896861704) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14026940559) (lf 123158389325900) (lf 14026940559) (lf 14026940559)) (node (lf 16711622825) (lf 8265123215508996046876) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 9150593984532266614870) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 134148203610148) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 7822239221555506102288) (lf 14698373275) (lf 14698373275)) (node (lf 56630687899719) (lf 9298113868637915480104) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564517) (lf 14966734898) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 945857082320945200) (lf 3195173) (lf 3195173))) (node (node (lf 1315106069256880132) (lf 92364077334552) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967751) (lf 7896071254737473241142) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753462165712) (lf 666607514862911496) (lf 140753462165712) (lf 140753462165712)) (node (lf 3244369) (lf 115461069619256) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 136352529055768) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322962) (lf 9150341751067296202780) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116066455) (lf 136347495530568) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 882786895388770324) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 783705503086870544) (lf 14161207443) (lf 14161207443)) (node (lf 1423205656265465884) (lf 9150368779262130241576) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1826911) (lf 909832137216704520) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 990899676335603748) (lf 2105593) (lf 2105593))) (node (node (lf 990879889489084564) (lf 79169938063376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 8264961095818015064110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 14966882372) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 990899676335603760) (lf 3326259) (lf 3326259))) (node (node (lf 1035927981128999046) (lf 864791188308672536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 53331750395977) (lf 9298122883533751631926) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 990866690986508296) (lf 16577880243) (lf 16577880243)) (node (lf 3473755) (lf 1098987168514752572) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92368641532038) (lf 107214061240366) (lf 92368641532038) (lf 92368641532038)) (node (lf 93696104730989123407757334) (lf 837755297430192156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1135043453861691464) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 107762072190996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525670533) (lf 702640711807500304) (lf 117108525670533) (lf 117108525670533)) (node (lf 96718788228421268288241712) (lf 9297996775047603634216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 12987084341976450596896) (lf 9932890132) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 990907372917112868) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 7896134284241535614992) (lf 1269903) (lf 1269903)) (node (lf 50032947060747) (lf 927837185985019950) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835899561) (lf 13556768842) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473729) (lf 14093533232) (lf 3473729) (lf 3473729))) (node (node (lf 31338833158153) (lf 927847081589604376) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020455122562727954) (lf 963872580610654266) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 945830694041813000) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178857) (lf 7674755369545411149892) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 106662426886276) (lf 3539321) (lf 13288439878) (lf 106662426886276)) (node (lf 1925307) (lf 954876376337989656) (lf 1925307) (lf 1925307)) (node (lf 64327135158293) (lf 1135012667535720512) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 74774038937608) (lf 16577880279) (lf 16577880279))) (node (node (lf 927837190414786694) (lf 1116999922857476160) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 35737953443865) (lf 1008892084881031196) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767885) (lf 1135043453861691468) (lf 53332555767885) (lf 53332555767885)) (node (lf 974959) (lf 1098969576328445988) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345582600) (lf 7084333429808762830864) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97926681115943860034904130) (lf 981877083783921704) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 12819152934) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 107763280150566) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 85766739034136) (lf 15100813469) (lf 15100813469)) (node (lf 59929625468997) (lf 8265105211006091182126) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 15570108511) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 12348522552) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 878307490117713936) (lf 1098992666073202768) (lf 4764803079)) (node (lf 1466419) (lf 1135043453861691416) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 9150548936441364922432) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283625) (lf 9002947931467330224136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 114909770817673) (lf 1008919579315667022) (lf 114909770817673) (lf 114909770817673)) (node (lf 33539064487963) (lf 9298167905236374257692) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733455517) (lf 9298276029010826690656) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445859000902036996286) (lf 936849882931986468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 837748700628860944) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 9298122875837170237480) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 14966784056) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 101162317971504) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120682653817520134) (lf 981877083783626776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 100060658991158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753462165712) (lf 7748299118475156291592) (lf 140753462165712) (lf 140753462165712)) (node (lf 3277139) (lf 134152767569976) (lf 3277139) (lf 3277139)))) (node (node (node (lf 22541666230281) (lf 954870333855924252) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443187349) (lf 7084333436405832597532) (lf 16443187349) (lf 16443187349)) (node (lf 1108007568553853078) (lf 981897974504865864) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 990873288056274964) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 79169937670160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 819747496258879528) (lf 516143) (lf 516143)) (node (lf 778319) (lf 9127583752) (lf 778319) (lf 778319)) (node (lf 2105537) (lf 13288128548) (lf 2105537) (lf 2105537))) (node (node (lf 221207) (lf 981863889644355600) (lf 221207) (lf 221207)) (node (lf 57729796874311) (lf 837765193303277614) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 107759388057668) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 936857579513495600) (lf 3522871) (lf 3522871))) (node (node (lf 31338833174565) (lf 954863182198259736) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396644407632502292552) (lf 864793387868880954) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9224480056519836713138) (lf 7231871349203642138632) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277149) (lf 13959299132) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1187973) (lf 1116999921649516590) (lf 1187973) (lf 1187973)) (node (lf 135802102669491) (lf 864776895194464284) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1008919572671742028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 111060607123476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 9297861653864642740240) (lf 1237015) (lf 1237015)) (node (lf 106115624272032) (lf 7822284270745919422504) (lf 106115624272032) (lf 106115624272032)) (node (lf 1153045214564941984) (lf 122607492284452) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 16375513124) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 9298086833846011674640) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 1008901980485648430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 122609103372362) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 14764703792) (lf 3178821) (lf 3178821))) (node (node (lf 57728186064937) (lf 1116998268757737496) (lf 57728186064937) (lf 57728186064937)) (node (lf 118211795902611) (lf 1135009369000869946) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114405) (lf 74774038839304) (lf 16712114405) (lf 16712114405)) (node (lf 3342697) (lf 936856481880997956) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 13154222148) (lf 155653)) (node (lf 128105521160359) (lf 117653516124184) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056162730178) (lf 8265123232001670463546) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443547861) (lf 7453313342881852227592) (lf 16443547861) (lf 16443547861))) (node (node (lf 1140973575) (lf 878307492936286266) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1008922871206674508) (lf 1810525) (lf 1810525)) (node (lf 140754468946164) (lf 120956211920916) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282159251) (lf 756683907067609104) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 9298023796645367906344) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 122609103093796) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 91263492030502) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 8043744265628499492880) (lf 2214830097) (lf 2214830097)) (node (lf 128656686538946) (lf 981880382318805038) (lf 128656686538946) (lf 128656686538946)) (node (lf 2056427) (lf 14966997074) (lf 2056427) (lf 2056427)) (node (lf 3342661) (lf 120953527566384) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 115462277578826) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 963886874261880856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509879364) (lf 1008911876090331200) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9150697582724241866934) (lf 8117450172732132589576) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035244966473436872712) (lf 119859854393416) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416639145) (lf 9150512887853136592924) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 9150593980134220103758) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 108856349163556) (lf 2105583) (lf 2105583))) (node (node (lf 6107127819) (lf 7895990169053459496976) (lf 6107127819) (lf 6107127819)) (node (lf 125358554259650) (lf 8043708250025619996712) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852597349) (lf 778288) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 127554489745446) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 1116978477548142616) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 837769591081353270) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 16376127604) (lf 16040943823) (lf 16040943823)) (node (lf 3359055) (lf 882806689282687032) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 1116999919636250640) (lf 127558113624156) (lf 10134560903)) (node (lf 12282388627) (lf 756690504137375772) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 9298167925027583557696) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315284664) (lf 127552476479496) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422773267) (lf 1117009268907638868) (lf 3422773267) (lf 3422773267)) (node (lf 16845856923) (lf 783718698971414568) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717661) (lf 666607518017028104) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034785) (lf 120952453562404) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361557) (lf 864770298393133072) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 9298167911833444024360) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 891820484734795844) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 7248248880) (lf 3522863) (lf 3522863))) (node (node (lf 127005875314855) (lf 864786790262095896) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 954863182198439990) (lf 1712209) (lf 1712209)) (node (lf 8255332403) (lf 74770012209160) (lf 8255332403) (lf 8255332403)) (node (lf 3359063) (lf 13153894460) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 107213658587176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16376021140) (lf 9150368772665060474908) (lf 16376021140) (lf 16376021140)) (node (lf 51133398212635) (lf 1008922871206674504) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 990873288056373268) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 1116971880478343184) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581121) (lf 9297978760649094119464) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 105012488142856) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 945870276460675108) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614215221262) (lf 954842291477512208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 864786791067549742) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 14966898758) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244349) (lf 936859778536783920) (lf 3244349) (lf 3244349))) (node (node (lf 57727649128487) (lf 102259413696536) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 102259682246714) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 9002758780282980319240) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3440993) (lf 15570108476) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 1098986069003436100) (lf 77978150488493595035746308)) (node (lf 127555698237606) (lf 138546787188760) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056095482002) (lf 105558217130048) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 828737105475076104) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 107215269199936) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 1008892084880998428) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 1008923970718318668) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754468896988) (lf 990873289130475540) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14429905047) (lf 7895963147455695224848) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 981877083783888936) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1826852) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 990883183661023270) (lf 3293461) (lf 3293461))) (node (node (lf 4362346521) (lf 9298140877041540218896) (lf 4362346521) (lf 4362346521)) (node (lf 59928820162635) (lf 7822347324439237607470) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639370194860933196) (lf 122609640243282) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3260743) (lf 101167015591986) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 115462680232016) (lf 10000343173)) (node (lf 35737416622121) (lf 1008923970718318616) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 8265069192104676802624) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 108860778528776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907429036952849072136) (lf 113262784528460) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 136901614297257) (lf 9150539909450900865052) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718491165) (lf 8265123246295321624660) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 120952453464100) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 7084369458605781860368) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 8043735271623384268840) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1004413779524010034) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 11945787440) (lf 3490079) (lf 3490079))) (node (node (lf 1315106069458231330) (lf 837761893560287256) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 114912858300615) (lf 864791189114060854) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 1099000919389798492) (lf 16040714415) (lf 16040714415)) (node (lf 3490127) (lf 114361557975096) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 107215269134360) (lf 134155988795496) (lf 13355835527)) (node (lf 16308920467) (lf 7895963154052764991516) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248573974) (lf 117653516157000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 1044909887589253128) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1135030259721961539) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 7895990182247599030312) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 882810539452432392) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105597) (lf 936856480001851428) (lf 2105597) (lf 2105597))) (node (node (lf 121506840682645) (lf 8265006115321614434320) (lf 121506840682645) (lf 121506840682645)) (node (lf 963883583311200390) (lf 819750794793762862) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 13153894463) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 936856480001851440) (lf 3162419) (lf 3162419))) (node (node (lf 819750800968704134) (lf 1008901980485435416) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 53331750412361) (lf 1135007169977614390) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 909801896485879816) (lf 16443662547) (lf 16443662547)) (node (lf 3539287) (lf 936857579513495612) (lf 3539287) (lf 3539287)))) (node (node (node (lf 79174032212100) (lf 963877533915988008) (lf 79174032212100) (lf 79174032212100)) (node (lf 30239992635415) (lf 7600878299267658596380) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 1117012562409111624) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727731888189) (lf 9932603412) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 117108525670547) (lf 6862891436130552741904) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953509409) (lf 8043618178033072422952) (lf 35737953509409) (lf 35737953509409)) (node (lf 12986944728738600452128) (lf 909808494965243924) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3318163) (lf 114356457701412) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 1116971880478769168) (lf 1564833) (lf 1564833)) (node (lf 12101532530700077006856) (lf 9150449847353957941294) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835915945) (lf 945866978798223434) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375425) (lf 13959299120) (lf 3375425) (lf 3375425))) (node (node (lf 31339370061861) (lf 1135009369000722456) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020456222141603906) (lf 1116994970222919738) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576213) (lf 882780298319101960) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539297) (lf 108864805060676) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 115462009143366) (lf 1204359)) (node (lf 127555698237576) (lf 123151745384472) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995624981) (lf 981890277923422272) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 909801896486076424) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 963877535526600768) (lf 11745222791) (lf 11745222791)) (node (lf 31339772715033) (lf 954848888547278876) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605901) (lf 1135026961187029068) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007735) (lf 990883183660941348) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598996) (lf 9297915697060171284496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1728707) (lf 927833887450169384) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 134153237332004) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 91266713354278) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 819740897712504856) (lf 6510092321) (lf 6510092321)) (node (lf 51132727140421) (lf 8265096203806836424750) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 14764728412) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 108863597101106) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 878287698908119056) (lf 134154378182736) (lf 13221666949)) (node (lf 1369129474381430824) (lf 1135026961187029016) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134705007206597) (lf 9150539929242110165056) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 114358336749576) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805715081) (lf 138546787221571) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184553) (lf 9150566931048665137180) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103322218715) (lf 9298167937122211463254) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 11945787428) (lf 2023615) (lf 2023615))) (node (node (lf 981886983818403986) (lf 9150404794865009737744) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 47833655336967) (lf 8043744278822639026216) (lf 47833655336967) (lf 47833655336967)) (node (lf 6778560549) (lf 122607492759602) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 12348489776) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 927833887449874456) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 8265006136212335362102) (lf 114912858267791) (lf 114912858267791)) (node (lf 17181819112) (lf 666607515668217864) (lf 17181819112) (lf 17181819112)) (node (lf 3162451) (lf 120958627840056) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 878307490923020316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416606357) (lf 9297915703657241051164) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951430) (lf 138546787221576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 936830091722522644) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 819734300642705424) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 9297942731852075089960) (lf 532543) (lf 532543)) (node (lf 794719) (lf 945860934235734024) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 1044942872669356068) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 927820693310603280) (lf 270359) (lf 270359)) (node (lf 44535120453701) (lf 9150404811357684154414) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 990899676537126980) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 1044942872669356080) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981531652230) (lf 100060390408216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388905489) (lf 8265123229802647207990) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315731) (lf 1044909887320260616) (lf 16846315731) (lf 16846315731)) (node (lf 3490139) (lf 13556596796) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92368641532036) (lf 927848737299611694) (lf 92368641532036) (lf 92368641532036)) (node (lf 93696104730988573316399126) (lf 837755297698627612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 954876376337989708) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 8117450179329202356244) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295474325) (lf 7822122127965194256400) (lf 14295474325) (lf 14295474325)) (node (lf 96718788228421268288241696) (lf 864783492264230952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890896033) (lf 14966489108) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 14764703780) (lf 3227913) (lf 3227913))) (node (node (lf 1564827) (lf 8043708236831480463376) (lf 1564827) (lf 1564827)) (node (lf 58829979607051) (lf 954858784151896110) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712016041) (lf 14966931530) (lf 16712016041) (lf 16712016041)) (node (lf 3506497) (lf 990907372917112880) (lf 3506497) (lf 3506497))) (node (node (lf 57728185999397) (lf 954868679756480536) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222074355730) (lf 981886979388571706) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 9127198728) (lf 139104933028053) (lf 139104933028053)) (node (lf 3211625) (lf 111063828348996) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 134153707094086) (lf 1089541)) (node (lf 15704998062) (lf 963883575726948376) (lf 15704998062) (lf 15704998062)) (node (lf 64327672045637) (lf 927847081589702720) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 1098953083654209544) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 1135014321366990912) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 1116978477548535836) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 7896161339924160348238) (lf 68725987057749) (lf 68725987057749)) (node (lf 974943) (lf 97859890708516) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 783705504831881232) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1008898681950797864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 11140849702) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 108862791794726) (lf 3391773) (lf 3391773))) (node (node (lf 12953329809) (lf 85767007469592) (lf 12953329809) (lf 12953329809)) (node (lf 12249052440094493458500) (lf 9150548926545760272430) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1958123) (lf 15571083368) (lf 1958123) (lf 1958123)) (node (lf 3244363) (lf 990893079265771576) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764852231) (lf 107212047974416) (lf 120960372670546) (lf 4764852231)) (node (lf 11289920815357227327522) (lf 6420223628153316507676) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098999269653364932) (lf 9298122889031309770816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238713) (lf 115457848393736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 936836693155233928) (lf 1117005970372755534) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550665754) (lf 9298275991627431346204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 14965792804) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 12348489764) (lf 2105473) (lf 2105473))) (node (node (lf 10478020867438799962132) (lf 7822257235954015617040) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98530627489893313900199942) (lf 8265123222106065813544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155989721284) (lf 107758515421244) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162407) (lf 107756703416368) (lf 3162407) (lf 3162407))) (node (node (lf 100617059377319) (lf 1008898681950502936) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 963870381587365942) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17181769936) (lf 81372987424776) (lf 17181769936) (lf 17181769936)) (node (lf 3293523) (lf 990893080339775544) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40133852274697) (lf 1008892084880957468) (lf 40133852274697) (lf 40133852274697)) (node (lf 12349489300) (lf 783712101901647900) (lf 12349489300) (lf 12349489300)) (node (lf 9076798001593970114710) (lf 1008919572671742024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 747678905225494548) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 927820693310210064) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 7600878305864728363048) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 14966390792) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 936859778536783908) (lf 17248821441) (lf 17248821441))) (node (node (lf 221199) (lf 1008885487811231760) (lf 221199) (lf 221199)) (node (lf 44535120453641) (lf 7822257252446690033710) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 122608700719172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 13288128560) (lf 3359035) (lf 3359035))) (node (node (lf 22542605918217) (lf 1008906378532012056) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206735) (lf 864793388137316410) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 91268592222216) (lf 2007157) (lf 2007157)) (node (lf 3293533) (lf 990906273405468732) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1286289) (lf 878307492667850806) (lf 1286289) (lf 1286289)) (node (lf 101717107859607) (lf 864776895462899740) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 1117005965339246668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 8117477200926966628372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910035) (lf 6420223621556246741008) (lf 1677910035) (lf 1677910035)) (node (lf 140750441922744) (lf 7896071247040891846696) (lf 140750441922744) (lf 140750441922744)) (node (lf 9445746397716005126304) (lf 12818284580) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522827) (lf 120953527566372) (lf 3522827) (lf 3522827))) (node (node (lf 1564815) (lf 7896161305839299887120) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 1116988373153153070) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 13959422032) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 15570108464) (lf 3195205) (lf 3195205))) (node (node (lf 57727649128457) (lf 1135012667535654936) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361361107) (lf 9150512904345811009594) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114389) (lf 7674647250169005228040) (lf 16712114389) (lf 16712114389)) (node (lf 3178861) (lf 9002947964452679057476) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 90119) (lf 3178869) (lf 134153572876356) (lf 90119)) (node (lf 128104447402121) (lf 119852807815192) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 9150593969139103825978) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 7674674271766769500168) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3154255887) (lf 107214866546746) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 9298023790048298139676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 1117009263874179148) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975708) (lf 127553281785876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 756683907336044560) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 92364077596712) (lf 565315) (lf 565315)) (node (lf 942187) (lf 122609640030244) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 882796790993518630) (lf 3490065) (lf 3490065))) (node (node (lf 4362346525) (lf 8265105194513416765456) (lf 4362346525) (lf 4362346525)) (node (lf 128657491845314) (lf 1008901980485681198) (lf 128657491845314) (lf 128657491845314)) (node (lf 1925323) (lf 990907379560972370) (lf 1925323) (lf 1925323)) (node (lf 3162439) (lf 1098999263142838320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 120959835799626) (lf 4630683653)) (node (lf 11745419407) (lf 1008922871206674456) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879316) (lf 1116998268757835840) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 882780301003620360) (lf 2039929) (lf 2039929))) (node (node (lf 10035389081661512728584) (lf 123158389325896) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16711622839) (lf 9298086840443081441308) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556749) (lf 9298167932724164952142) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105567) (lf 111055640854564) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 8264925050528321617936) (lf 6107389979) (lf 6107389979)) (node (lf 116561454579844) (lf 8265069178910537269288) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047258181) (lf 1826864) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 11140956198) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 1134992876326060056) (lf 319523) (lf 319523)) (node (lf 100948774286038799349235726) (lf 837769591349788726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 16375513183) (lf 16040943791) (lf 16040943791)) (node (lf 3408207) (lf 108863999754296) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 107212852920344) (lf 14764834908) (lf 11208302727)) (node (lf 16308953267) (lf 756690504405811228) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 9298276011418640646208) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 9127690248) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570453523) (lf 1135023667417153620) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078618) (lf 783718699239850024) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520916) (lf 105012487553032) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034753) (lf 7248248868) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572230805) (lf 7600923328666862616592) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 9298275998224501112872) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 909834883244310596) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 134148203708464) (lf 3211569) (lf 3211569))) (node (node (lf 100617059360903) (lf 95662343831576) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523156041) (lf 981884780365316150) (lf 44535523156041) (lf 44535523156041)) (node (lf 7718199347) (lf 828737101985251336) (lf 7718199347) (lf 7718199347)) (node (lf 3424599) (lf 990899676335603772) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869319544422404) (lf 107213658619944) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16376070292) (lf 9297942725255005323292) (lf 16376070292) (lf 16376070292)) (node (lf 104576584825608357357961290) (lf 981902372551442504) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 1044916484390125588) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 1134986279256260624) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222010417) (lf 7084387486198430908456) (lf 35738222010417) (lf 35738222010417)) (node (lf 70925010313297) (lf 105013292859412) (lf 70925010313297) (lf 70925010313297)) (node (lf 3260675) (lf 13959299108) (lf 3260675) (lf 3260675))) (node (node (lf 1319067) (lf 963849490866470928) (lf 1319067) (lf 1319067)) (node (lf 57729796874249) (lf 7822284274044454305838) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757233557544) (lf 990900782491205702) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3277117) (lf 13556596784) (lf 3277117) (lf 3277117))) (node (node (lf 31338833174537) (lf 102259682131992) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 954865381221662778) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 801715503818473480) (lf 139104933028083) (lf 139104933028083)) (node (lf 3473761) (lf 884796) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 111063962566726) (lf 1106053)) (node (lf 127554691580040) (lf 113254932774936) (lf 127554691580040) (lf 127554691580040)) (node (lf 1744981) (lf 927847081589669952) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 9002839845076273135624) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 107215269232704) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558569) (lf 1116978477548503068) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294605) (lf 1117010363385823308) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056887) (lf 91263491948580) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 8043537100045640073232) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1008898681950765096) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 120959097602084) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 101166210285606) (lf 3326229) (lf 3326229))) (node (node (lf 6509830169) (lf 9298167898639304491024) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688581) (lf 7896134300734210031662) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639378441399517260) (lf 1098993770618060882) (lf 1639378441399517260) (lf 1639378441399517260)) (node (lf 3293511) (lf 7674728338052042227762) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 120960238452816) (lf 13221568645)) (node (lf 26941189333009) (lf 1117010363385823256) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319301) (lf 9150512907644345892928) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259515448) (lf 8117459179931387346952) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035389090458612408328) (lf 116561319460940) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12953526441) (lf 9298113862040845713436) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715726983244) (lf 9298167936022699835476) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056415) (lf 127550328537124) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 819734301850910736) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 8265096200508301541416) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 12819251250) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 882806686598234160) (lf 3522847) (lf 3522847))) (node (node (lf 10773348921001831055364) (lf 864783491727163416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967755) (lf 7600923349557583544374) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040927441) (lf 666607514057605128) (lf 16040927441) (lf 16040927441)) (node (lf 3539279) (lf 8117504242315940200504) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 13086818328) (lf 16375513196) (lf 11208417415)) (node (lf 133602945163411) (lf 8043537106642709839900) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 119852807848008) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 747678904554389524) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 702640708586242064) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311901) (lf 8043564134837543878696) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703452) (lf 882780300131205128) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050849) (lf 945863679390810148) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832378013) (lf 9150449830861283524624) (lf 14832378013) (lf 14832378013)) (node (lf 1035941177349128326) (lf 7822239238048180518958) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 13154902084) (lf 15638257863) (lf 15638257863)) (node (lf 3195187) (lf 945863679390810160) (lf 3195187) (lf 3195187))) (node (node (lf 1035927981531660455) (lf 1116988373152940056) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535523123217) (lf 8265069186607118663734) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 936823494652755976) (lf 16443662515) (lf 16443662515)) (node (lf 3359067) (lf 13288128572) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756683911430455428) (lf 878307492130979886) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93696104730989123407855654) (lf 8264961085922410414108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 1117015860944044104) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 990873288056471572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14295408787) (lf 7084252365015470014480) (lf 14295408787) (lf 14295408787)) (node (lf 70922862534705) (lf 8264979106917989695528) (lf 70922862534705) (lf 70922862534705)) (node (lf 12987084341976450695200) (lf 945837291984273428) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 1098992666072973348) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 1134986279256686608) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 9298023799943902789678) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 1004418179181199434) (lf 16712016101) (lf 16712016101)) (node (lf 3408193) (lf 1044949469739221040) (lf 3408193) (lf 3408193))) (node (node (lf 26940786647049) (lf 105557948629016) (lf 26940786647049) (lf 26940786647049)) (node (lf 102157552558725185994768402) (lf 1135009369000837178) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549875) (lf 909801896485978120) (lf 16980549875) (lf 16980549875)) (node (lf 3162467) (lf 8117459212916736180292) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 120959567364166) (lf 1597575)) (node (lf 1532079) (lf 136347495530520) (lf 1532079) (lf 1532079)) (node (lf 64327135158341) (lf 1008911876090298432) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 936823494652952584) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 981891934036115520) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 963856087936237596) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398229021) (lf 1117015860944044108) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007727) (lf 1044926379994693668) (lf 1007727) (lf 1007727))) (node (node (lf 10330428896601853558792) (lf 6715398548333900709904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613893) (lf 954855485617045544) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 134155384815652) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 1098969576328626214) (lf 3490073) (lf 3490073))) (node (node (lf 10805813393) (lf 837755296490422296) (lf 10805813393) (lf 10805813393)) (node (lf 59928820162629) (lf 9150539919346505515054) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960527) (lf 14967079004) (lf 7449960527) (lf 7449960527)) (node (lf 3457353) (lf 111062620389426) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 878294295977984016) (lf 990906274479308880) (lf 1105927)) (node (lf 1369121227842846736) (lf 1117015860944044056) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510330671253) (lf 9298113881832055013440) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 8560226073697495678984) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14026940553) (lf 954876383787122766) (lf 14026940553) (lf 14026940553)) (node (lf 1116998273120780456) (lf 9298140883638609985564) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123709890977949) (lf 9150593986731289870426) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 882806686598234148) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 7084387473004291375120) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 8265105207707556298792) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 12819300408) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 990893079265738800) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 954855485616750616) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 9150449851752004452406) (lf 131405532717255) (lf 131405532717255)) (node (lf 15973810384) (lf 7231790284410349322248) (lf 15973810384) (lf 15973810384)) (node (lf 3195219) (lf 127555697705016) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1122313) (lf 107212853280796) (lf 1122313) (lf 1122313)) (node (lf 16443187379) (lf 6715398554930970476572) (lf 16443187379) (lf 16443187379)) (node (lf 999917328870719638) (lf 954876376337989704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 945837291111481364) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 864770297587499024) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 7084369471799921393704) (lf 516155) (lf 516155)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 107759387836452) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 954842291477479440) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 7084387489496965791790) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1044942878508122180) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 107759387836464) (lf 3424567) (lf 3424567))) (node (node (lf 1384489) (lf 100060658843672) (lf 1384489) (lf 1384489)) (node (lf 53331750395921) (lf 9150593966940080570422) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 74774038741000) (lf 16846315699) (lf 16846315699)) (node (lf 3539291) (lf 990902974870536252) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5033287691) (lf 954870335063883822) (lf 5033287691) (lf 5033287691)) (node (lf 101717107957927) (lf 8264979100320919928860) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 963883575726948428) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 882786898073387028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295408773) (lf 8264843985735028801552) (lf 14295408773) (lf 14295408773)) (node (lf 96718788228421268288176160) (lf 864783492532666408) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564942032) (lf 12818186276) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260681) (lf 15570108452) (lf 3260681) (lf 3260681))) (node (node (lf 1826971) (lf 8265069165716397735952) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 963865983540854830) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117020816129425576) (lf 990902975072010314) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522881) (lf 115455969345584) (lf 3522881) (lf 3522881))) (node (node (lf 57727112224777) (lf 963875879145439256) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953392339) (lf 1008908577555447866) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582645) (lf 990866690986606600) (lf 16980582645) (lf 16980582645)) (node (lf 3228009) (lf 8117477227315245695044) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 8560280150977884684358) (lf 1409359877)) (node (lf 1433647) (lf 1008919572671741976) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 954868679756578880) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 7453367386077380771848) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854089) (lf 13086851144) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524816023577) (lf 1134992876326453276) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 9298113889528636407886) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138689183988937637950) (lf 101158828245028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 783705505100316688) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 1116985074618302504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1089999768121016514) (lf 14966636582) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3440925) (lf 111061815083046) (lf 3440925) (lf 3440925))) (node (node (lf 15100813457) (lf 954848888546885656) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 9150593962542034059310) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 1564780) (lf 1958119) (lf 1958119)) (node (lf 3375437) (lf 7674728341350577111096) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764917767) (lf 927848735286345744) (lf 127557442535506) (lf 4764917767)) (node (lf 11289920813158002606098) (lf 6715371533333206204444) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 990909030104334484) (lf 8265123235300205346880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956185273) (lf 8117513223126915891208) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 963886881576763476) (lf 1204243) (lf 1204243)) (node (lf 11585104751533025091610) (lf 6715398561528040243240) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139103322218709) (lf 14965792816) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067577) (lf 1044936275599491108) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875818004) (lf 9150422809263519252496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217785703672605851654) (lf 9150566937645734903848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 122609640030268) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 491568) (lf 3211559) (lf 3211559))) (node (node (lf 96218610196615) (lf 1116985074618007576) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 1008906378532159542) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 8117233999950018412552) (lf 1990771) (lf 1990771)) (node (lf 3342675) (lf 891820483057057852) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926016521) (lf 1008913529384468508) (lf 40134926016521) (lf 40134926016521)) (node (lf 16376070322) (lf 783712102170083356) (lf 16376070322) (lf 16376070322)) (node (lf 1794139) (lf 1117005965339246664) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 882786895388868628) (lf 16846315707) (lf 16846315707))) (node (node (lf 46730922074131) (lf 954842291477086224) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564859) (lf 7822239234749645635624) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 990896930509520904) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 13556596772) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 1116971880478736400) (lf 778267) (lf 778267)) (node (lf 57729259986953) (lf 9150422825756193669166) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 909835989198389318) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 990900775847247920) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241189) (lf 1116992771199516696) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448465) (lf 7600923351756606799930) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867109) (lf 8117315064743311228936) (lf 68727597867109) (lf 68727597867109)) (node (lf 3318163) (lf 114356457701436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1286277) (lf 107214598111286) (lf 1286277) (lf 1286277)) (node (lf 135802102669479) (lf 7600923335263932383260) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1135020364117164108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 909808495837659156) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 6715371526736136437776) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620231119008) (lf 8043645199630836695080) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564843680) (lf 107764957872164) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375377) (lf 127550597431332) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 8265096187314162008080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 1135002771931070510) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 14966980688) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 884784) (lf 3227973) (lf 3227973))) (node (node (lf 57728185999369) (lf 5100863512) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410819158163) (lf 8265096210403906191418) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461525) (lf 97865662087176) (lf 139104664461525) (lf 139104664461525)) (node (lf 3244397) (lf 115461874925636) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p32197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a40d846ef83ba1bb60d786e980ca1b9639986e3903e1bca2c8c0b700dd159e2d185b88177148405d8fb70a723af47d081a5005206cc7cd87390dda1e0c39b86e910121cd437287ff01763edc29c8fa1060e3af401485371f763ee429086730ace0c8c2c88f8d0afa3eaa2b3c0bb1f6e14dc7dd85391f423ee429085110a1a0e441cd8fab1f6a3e341c390dd08da17047d94477816e020205dc0bb1c123af40fb856708ee3eac2908fb90afa06bc39a86e50ffe162c7dc90cd1f7619cc7cd464b8cb61aea323c64b0d46191a2b3c0211d7911de8668fbb0a2214342b38309061a3e9c7d98fb9070e0e142368477075a3ed47d68671073222d4370c6cd0d05159e05d8e090a42144428686f11f423af47dc81f7070a00cc0d787310e761b8437787bf0f0e159c8658fac8acf02ec70483670a2214341c3845f219a3eec29087330e6a1b8c37287f50ffe15942b385030a0a15142a38fa71e1e014c00d80bf0b1a0e647da846d1f660fcc2f0858aa197434c1d6835f1f4d431e86c87348de3144428686f1070d42b63e288290e211bc68568fb5219a3eec7c680bb1c120d94863877b0dc21e1c18b85110a1a142c1c290d31f5a0e54625843d088a0f9423c83f701ba3134378803700764382378c0bb219a3eec7048365218e1dec3708787073e1df437186f30a22142c83d8fa70de20d44080805300ce07ac78746f181763824288850b1a6e34ec69c8fa708920d441dc87c500a2014c378817f1e1e1c440c081eb022a019a856d0cd1f763e3405d8e0906ca431c3be86e30de61dec37087b52196117c23690ad1f6639ac2e083f3001200c40a88081013a3af40fb8064a197144428683869f1b108c20e84171cd63ed47d980cf1f19431e29085110a1a0c8420e841721960e1a85fd0830ef53e36288850f081e105c85f47fd8a121ff440e87ee817743347dd80bb0a2243547d0802f0036431c2e085c31f6603647c650c98ce210842f250c79d7a431c73590d51f4200bc7dc90cd1f76148428890e32191431e75e90cd1f7602ec28890d51f4200bc00d80cd1f1a170c2908fb921a206b486390e3881e0c9a0d6c1a5035943468688ebca1ab00ac86a87390dda1e0c75e8029060e02ec8668fbb0a42144400d90e31cd6108c190836121763eb2871c0bf0e721bb43c187310dc21ed418390cd1f76148406680cf1f1a3ecc2e1841707e20c8422390e2a1ab435475e50e38a22142c1ab90e186a23e9a86fc0b71f591c2e3c086e90e16039a05dc0471e1e069c2908ebd03be3ee405d81aca1b71dfc86cc80f0ffd1cf68458faa817714340248fa70a8a011c78787310dc21cf401b81a703be06e410f821d0e6a1b943b287ef0612011402190cd0abe14842888d371a7614f486c835b1f5a436c284857d1f560e1c099817f0176083403950dd8ce6179286dc2b9002a003c7dd85c11f663e6c133867305a210c409b80f8a1b31ccc37187f500923e9c86bc5450ac94356014852121a9433675e853b1f4200a40d28fb90a42433486881b0a1ab06bc868c1f11e69433639c86ed0f061cc437087871d7a14ec7d08029060e14dc7db85210a2214348668e6b21a20c7c1c8839b072e3eac7da8fad02a200c404080b71c120e14869c39f075a3e9c2a2803b067d434629d8fa10a6e3edc288850b1a6e34ec1b0835706ca3eb47d38e0900920d3c01683b50036422405d806ca19b1ce437687831d7a14ec7d08029060e14dc7db8521219a3eac1c8831f06c20d5c1b28fad1f4e3824867c049005642ea866c53b1f42144428690cf219a0e1a867cebd0a763e8401483070a6e3edc29085110a160c8c190839706ae0d947d68fa71c120eb4024834ea19b106420f90cb9f6a11b47d950c9804a069485990c79f361cdc33990c58dd220242f250c38c46043414350c1834a06ca85fcfb308da102a3cdc79b103a1dea85ec57d0b1942ee05b806ca173054407c50b78a62009c2118322a16b106c06180e6a16714cc0d950b18c46043422c50af83120594277872710521f82856c45f08da3ecc18685c101860fca855c0e721531cdc853c8030e15429639a86e50ffe1632851c6370c761aea850c0330651427e080860d213b046484dc63321331c5c3f58818a12f16842dc50958b4608aa849c2d901fe183c139863321231d54414881080eb196423f407380ea003c039508f89ba13fa845c313211516f62a882050b2709f42c7c04f03a514062c985010b1d16de2db86a50b7942362be83930b21422e2c38384a113032c064817ea0ff41fc39e43bf8b5a0efa82ac4e30b5a0f0a346c145029605fc06490548d171a2c350868ca0ab020400d814502964152843c4e3077d1e3e3ef878ea10b20743cd50838dc21e1a840c78720ff20743f947a3900a1e8a21dc30f087541f61c98f528f771ba43dd507b8a8a0cfa83cc6e30fe941de29c90728f131b8c3c4473f8e7e207c3a75075903e1cfa839c30f065110ee29d843b065541c640e873ca0df1f9c382c8050e0941b6083810b003541ae084810500350c0616e8300a0d31964096847ea0cf021c11880aca0cb014c0e9506383320c0217bc2d505ed4186034806b0035417e7d084111f65417600b851703a9416e1ab83651c5906be0d281aea0b31aa4350812b058d25de1e983d5078e25da82bc04b20ab013c0bf505380660caa828c19505e9) (ReplayFast.packedGroup 6 0x135c23347278ef21c9a03cc77900f11dde3bc87768ec71de43b1475b8ef21d6a3a2c7790e891c663bc871882cb1fac0b247238fd61c8a3d6c7eb0f591dae3f587d48e0f1fac38347178fd61c5a3b4c76b0ed11cee3b5873a8df71dac37d47538ed61d4a006c7df00191f763ef87dc8f7b1f7c3de47ab900a1eaa3cbc8050f2d1f0640a87c08f8f20543e34795902a1e52404c82310411f4641187d08f43208c3d0475f90461d7a396c8290e591bae41486ea8f9f20a43e747c590521f123d2c8290f491d76414875c8eab20a43aa4803900620223edc8030fb51d9e40187668f67203c3d9479d901e1e723b2c80f0ec91d2640787488f63207c3d84747903e1d1a284c81d0a111b7e40e86de8f6b20743da469f905a1a7a3f8c8310d3d1fbe417869e8e5f20ac34f472d904e1a7a284c7ef0a111cae3f8850882cb1cb40b247278e5e059237ec72b02c91bae393816480f31bf403c400d8dd60032373c6e700191b7e36f800c8367069429581b2a2df00d421b832a857b0b5c15e42bf85ae0afa234c4d708d1112e26c844a88931364224444d89b211321d3c4db074d0eae26d83aa86f30c2c1bc437d86160df21bbc30b06ed0fce18683f2a2db135427744eb89aa13aa276c4d509d9452e0ca914a80eb137c03a42ff85ba0bfa72dc2df1cb544ae18a912aa1a31b2486850fd8bb243f285bc307216d1ffe0cd87fe86530c3c19450a1861e428284ac2e3212941a625e90688787138c1e150538626414a23dc4df08f50c9e187832686570c3c1954325861e0c921c1c31307050e061898380877b138c1de43bb89c60eea1e0c4e307810a16170828485130b84144428b85c20a2a202c3150809103618a840c880f0c54203435186220d4222ec4e108b9116e270845a88b3138422c428385c20a0a143c2e1050d418e16f9062869f0c441a7434b86220d2a1a6c31106990e161898384870f0c4c1c3440b862a102a22ac4e108a9115e270845685fb0b7417e42fb85ba0bea27dc4dd09f5120e26f848288ff137c23f447d89be11f2240c4df090113e626e84f889ef137427b44fd89ba13f21a9c31106a5449618a9124a2d7066488150b189c242c2861c2e1218545a60199076887700d421d51678b4616ea8b2c11522c71f9438ac8150e291ca63948164a2c3009c1904741902a1d023e5c7eb0f951d5e40a8756a2bf012c0bf515d8b4616d28adc05b1bd145662f183210f06202a8abc0c1225d45560cc8300a2a71c3440551518096453c0e8435380a6156c1a9514f812a006a190c3070641453628b801703a1452e26a86c909dd452625f84faa28b1b2424f80e1227243bc8a24e839d06106c20b8e729d073a0c2118ffea237452488d89b105222b6288dc29b223545264f78bab052a2bd2204c3150811451e1718091212945160c382c9023e0502392c7790e4944ce0ca91329d9f049c32983e708d1395e72b8ecf1ca6105476944f389aa13ca8a1c5510aed45062cf859d0a3d44fe0c4849f227b135436284ef0c5644ee3f28813902a204a89cc4d50312127c27749aba27244ec4d78293135544ee14f829915ad44e61508297053a274a897c307004e0394865832088131764204512da25e44b27bcc6cd0d0939a67ac8e6908323de2204c0d9081144de505805b12bd44d64fd82c913d544ce26a86c909de435417b51318626161c28f42c785be0b1a897d12f05360a44571512f96060a545db512d93be26fc14789faa257033c20551299de210447685127808e074a892c4df09c21012891c5590aaa1aea11fc1a9047d300620c8e22955b2ab460082c918693bce18a80cf0811396e32d82c69caf3bcc72b84111cb53bce20f84191de544866138a9d05922fe288fc6cd11690bfe36882fea23b0c54204511b93aa0a3c4f747f98ff21be63ef86f8a23315440e75117810e088a115c2e3045516ae16e819905f5169e2d585a70a3d0c76183831ca22b4454801835f1fd944561b283592031444e5be8c190462257a888c6ab0d421922887c52d06451e0e3ef8782a21b030c012841b216642a4072470d8fbe1c32885c2a10bc5432e3c2870f8ed61c3a3f4c5130a2a199a38ec6c90592061c09382d70fc21f8c3f4882910461fac3ae871d0eea432c0a09051047603741468260a0cb156c832510985ba1e1e36e8786a20f1b4434451058dba068418051038da20c02880c6c305e943fe0ce83008d1b01f4346804b003540ee18383970a5a0c7a27fc6dd09fd18fe31c863f0d75403610c83868e9b20743a644ff89ba068427f4ed99db214cc297900c9db33b5c2958ed89d2307bc0f18e909ffb3a8c0ee8f069ff73ff47fd853120753ff6295852d1ff943f606c840c84e30b6413850fb8dc61df2868c2d521a143e6011831ea1ef3fe41cd902e849f006c835824f050d43d6270906d003604a40bf474390521d0a879ce5103ba3972878c4d509e204fc877c7e321db208c38e4f718cae195428f4f659ee20e447b250eb8b060e12181c2dd060543a60ae80aaa1cf196425e8688a1cb048423543bf89c602641df50e38b06147a870c4d5032a434427890d58eea434e3f587e8a1a3065417c50cd8062422400d50cb8ca6049c15e4f8d85be198c45ac59d0d751ffe26e84c109f51fd626f82df0cca1aea194c03506511e1e0d083028de7108c06080e68de30a6c14a8bac8363)) (q (ReplayFast.packedGroup 6 0xbe215ec11f0ca20af295bc62105154ad6360848b09e1408e244836f0792408a959c6c9255d4ac60c983d124554abe0c983d909e54ab6308810304e54aae25281429d8f0404306844a9c373b1c70d81ef1e8949f639d872aa35b08ec2ee82649d3f28ec74f89ea9f133e2472681ef1dfd3ce60ce82fa9d5f07cc7574ebf85621b5c1814e0b823e0b347054e9f859a46b2705d27d23e537a66f48e0b1d7e07bc79c4e0b83fa07dc74f4de99bd2382c0f88dc6a0f741ec8b652a989e64a843ad87eca54f41ac00d8245050d4a9612482c6a54741b422d5189a31245b2949c299252509d611d8274a5430a6494fc0ff0c1e09ca94ec10d08b94a6e24589a6a533063c08c5297831e468a94ac60d0c5d4a4e07f9288a523127454f40d381ae034c0bf4ab78942128c2448ab6a51f0fdc22a528da51a1284252899ca51b286425189a6a5170fdc2214aaf8942128c24d8aaea5131b148eec18f23b94a1e0cd84c109f11e1e17082a90f0d4a1616f812b02fd487e02e921e85ff066415782fea50716b404c83c0a4a7040c929475f8ebe1dba8c5c19523154a0632991a6a4ff0f241eb83d312a949f69258142a1d30614383872321d120562d68099045620540df81c106a20f0a93dc1030c2205943ac8270a4f302540e3822aa4ef064c8e980aca4eb0fdc22c5273807206ea92cc5ad24b149c602e81188dbb1b7427d526f8e2e1d62936d24b028149ae9358ab9095a325a935c4a509422a72934c6ab0c3a188c779847ea4cf00b403652658f561f9a931c49d031e4432930c10d08b544368b6910d0cf51fc63ad87f0a4bf02240438b90a21f1b04887525da29e08aa92dc315062611f292cc0990455495e0958152a4ab058405652538c2209c2928d249023147968f287a8a49f04c40bf524d890205cc843524b8e461d828d6c11f0ca246b40a152498e2a1bf28d5d1ab0cf5491e1fb90b08427015c0da855f04251ac63588688a48b066c27c520f85be483a921c02d21d6006a920c02d22e948fe886916ca47b05cc05e523b805e0c9a91cc7150ee20be2389c18301c2046c389813ea4370624070921b2271461e0ca9186a46f04cc1634f659eca3d3291ac0e1027d48ce3e887e2a4630bdc917c143245b1c8c3ba522b811202aa914d1d50641489e36c908ea44b1b342b352238f8a1f8427950ff8db643fa8c6c6cf23190afe08f82bea44304a400d42bf859a0afa90fc0ff0231440e0ce9102a43b1f443d3521ba2c6046a90cc6a30d561a2290bc6cf0cb61a2290ac61b0d75484e1b792118b360ea2907c65f058e174e2e986baa41b0664905c6db0601482683c8732a40f1dd486984f2a40b161410e52038cb212d43445201823e0b240a151ff859e1b0c17b51fd8f2a0daa8fdc18523ea46d616691b4a3f3021c11880aaa3ef15c42da51f5894a1b0427851f3823e0afe32882bea3e314ec19551ef8cfa47b6404876ea3d7157c8ae51e98f2e1f9a8f3c1bd051205e484a51e58f8e11328f1c05d015947860ae82bea3bf064c02e91dd89e6458c08c51db80660c9a8ecc057036a083a8ebc7150e05475639d8784a3a741bc27951d18e861bfa8e7c4b509f54736329836f08d5472e17a91c9a2f604628e3d06b0511471604683aaa387199424151c181c204528dfc07b003546f6241848107ee13428ddc32f237318448dbc103089946d6328811f0fc21d7415f51b18462021c8d851b3806202028d8c2f7231e02aa8d7c7cf0e3546b633e91ab8e4a20928d4c1270ca60afa8d3c12708d5443e88784f0a1d343a40a151a58aa207428d1c101023146860cd908ea33f04b4240519d80be02b28cdc55b06a14666327846aa32f04cc3328480a32b03840a051938d66116a8c8c1130e321f5a8c7c7070ee946362619178a3171b2417b5189a1de050a8c3c6c905ee461686a84f0a307050c87784f0a3031964240517f833e13ea389d0ed0e2545f60cf908ea2f71c5c3ba5179833613ea8bbc32f06d545d6875806ea2e7048432783e787ce11a28b8c7a50dfd088e2cd8222a2b31e941d551498a9e15da734ce831cd144b629c8324a23f1eec3c051178c9e11a2887c67d221b20243f15101810e02b287cc6eb0fc143c60cc8302a1d7010c022817ea1cb05943f750e18b420f0286ec53122b14326327880ea167022405650af8d82424e252916ca0f71d8c3f6468d80621a3238ec48d0e39093e170824ea0cf13548574ffd831243c2377c0210ddd3a467488ffc89df1b1427750518a564322806c53321b93b3e16a90e093570a64849483189ba4522417c4d71d9d20b632b911e90570b6c88b4829935644b2413c2d52201208e0d2910c90430c1c887481f860e43e240ec6db0b712056189900c901f135c8724805861241ea3f5c025216506c60d281b08fbf0c4c87546f3804e1bca2c8c02b0b2106ae0d281aa85f30b5417c422185b608823eac19120cd13c626a84f086770c2419d434186120d02139c2d904e506ee0d381ba8373069c0dc422385b6088a1bdc30b06f509d616c827484df0b64137422585b60892120c1a9048108f60d4823c8ef30b5482842f585aa0bd2179c2d505e50bc616a82f0863f0c1c18f431b860e0c6a191c30706450fc618683f0867b0c2419e433f86120cfa1a1c30906850fb618683ec87eb0c341fa43ef861a0fba235c4d708d50ea626d83a888cf) (ReplayFast.packedGroup 6 0xb344f14ce58afa14b467245c58b8a1944120519b80a6466a94dc4d5093a1784277913b0c5d26864d0929b13454d1e36986488c971b34325534583fa15929a1c04103714d062bb85a10c7d4cfe2a8930c8f7b153c1a747098f6a1c223a8c7bd0ea14cf636986410d6616ca98ad31507d94cee32c847a8fd706943f553398b0e0e1a99ac6690a014cce26384d1025a120a988c1f726214c9e2a2835f00760cfa990c35f20354c3613b81d2a613151c939529d834a1efc39d87eaa463180434250c58c464a7285cc50d075a0e123b2d0c105a21d9439a4d57818e09046ab90c09b1f07640d74d8788da44aa6b5c2cd0bc9359e36382f51a2618ba6b0c23f1aaf1d343984d4b830e48c2695d3330645332e0638cca9a3714d401490c09997171c1f94cc39a12353c014853521821cd486c9327199615e46cf8cc31ae13456363862f05f2344e3bb881a8ea709043a9872a9a1f1b1c17c4d018e9a08fa67fc50d0a32181a16ec2df05c20b7467eca6b175a0b245d34cf78a0a08fa675d071037133a6015808099cf00440404ce58646436c2c64cd983ba06ba66ac5dd051a099a665c2df05c60872663c6290bc5330e1c8858c8fef1ae435485b48ed342940d646f78b9a4472169c677261103a60d791d5063d019e68d82e105c64c843fb9119040e355c03380e91a9e0b4c0148023198d0b4e17082e30aa207540079119040e4c3416e87691a0233dc6638d1506b233f417382d3013a02040a88cc318190b4e17082e32232081c2a881d5001e33f4663930d1a020d6401b81d700ca1bdc37d87670f0a0b4c665881f0a5a344a665c2e105c615440ea8015001e01f4661843901f1330e687839b1a250b4e16e8081128a04dc0a880f505a6343c25389488ed3348c29a82e105c644640eb81af0e6e1d9c39c87830ed20b841719119040e33623b4d30d1ac20c8440f876905ce35023b4c2e105c615440ea800f002a103c07c87691a81208e5d5829918311da609b82d3094e05446c940e980ce355c6a782e105c6446410382050aa2075400a8037001e075c6848cf1005214d40d787390e1a1be466a8cc301ca03a406080c3026e208c3b48cca99ab1064411825c9987043c66c482385be0b8497b82530b9e363a3b4c063013a0202033cd5705c20b8c2a881d5006e003c88c81d7040e4c343b488230a62019c6808cc719ce0d64011810f08464b0487d832080cf019c66c810f19e1019e2988029035e1ce437c870d00ce02740318cc30846039406080c319964bdc66a40678a6200a40d787390df21c340338cd8999b04dc040406780ce0d640408ceb026e108c074482399fe333467485330042043c0d787390e1a1be4031809d010204dc41180e31a96030497b8d2a8ed3355c3b48d4e99bf054404047698bba0b84171855103aa00dc007911903ae0814103930d21721da420e8417266a361a3b4c53119be008c6728321218a1e1404e873b0ed2020409b81af19fa33dc68782e70cea0b4a672c0230a620d646808d67035e1ce43c18323073635aa66fc531198e337c01481af0e721e0c191839b19c942e629882e105c615440ea8015006e003c88c81d7040e4c3485c81510102027466c8d61218b008c19090fb00c935861ac8d60a173103c85c4d5785c20b8c88c82051a6d3446862878c8fef4c843fb8d110a52149c67f4d119aae14d468853378d8e26aa3e4c7ab0f914cd697b825ea60700a498153338f0a1cec86053318e7606b23fbcd1b26421fda997c2df05c24c8e0668252a627040494a92dfa13204528abc42322ad4b0601d80669abf009408781f32581334e91481ae99a348240d647f79b324c4c3fb8d4f1b3e4cbc993802919a24c346698d5f25be0d5c0eb932299a34c3417082e30a7e15140ea804719a14cbe2be83910052340e85290c08fef4c4c9868cff198e3404689835725be15140eb85650fee43649938d03265b0e4485e531385be0b84171931303ae073c289821ca6274c4c684932b804206c4994c54506be4822993c2df05c64c962c3821ca64748240d75321a1420b8c16f931f8a1a0872828d2e520a14c7639881aca41348242b2531b942e4c5e98b8bcaa633144c1c2531785220a6461353158f761e32989d30d1ac14c4601081b0a61f235414988d6801b003439c527fa4fe25dc62e83cb12b94c3617082e32617156c02981d4a61314bc86090c721194c1e29c916ea60b0eb48455303a452430219dc54506754c062368386a5ff01241a852f98a764be297ec7590e2e045297dc5cd0c0d4be621a8324a5ef0b7c17092f581b2176412952f3a1b2162a978c3df01794bbe2e180c125de08fc3a8874d0e1a201c885d10b01c94bbe14a829701ca454c2f1434186be151401d8340a5db009407290a9035d4bae2a78350a5d3171c06383f0a5cf1aa435a8644a5cb200c39b52e3805e41ca970c5cd22554b7e17082e3008e073296ec3dd244d43861ef90e0a5b70b5c328872ca5b31d543b652d7a3aa06ba2ebc6d30aea16d22e9c5d70ba54b565da8bab07b224b233ec6510cf94b4e01281aaa5a306140a152cf8a764282966c6d922fd4b2e11582190382147a964c19f07c2489a963c171090548460469210a58b1a8c35985b4a5871834080844ca583019c372c6e5035d4afe099866508fd4436360910ca57b1b5432252bb89821b548bc52b9a31e))) (q (q (ReplayFast.packedGroup 6 0x462a17d01306b23fe21a1c549068550b61c88820a643391c990904aa8570084988835f00761ba2a14c6c5284f046484c862ea84b04341445423865e404aa10c2af2211507e01481aea63b41c498e4ceb99d61cc2a0ec01500d9506e8028357203550662f08634a82f0f643629410a82b1ab4a09c6a50d1103a601480e8a5e74bcc39a5411832613cca07d06f014d4d0e2a49342a81b0f3c02e8e34a81705a48475409830e0b3c413540781a6102aa02ce47200a0d6480d52318f9e473238bc6ad0d4a48c208dc63510321c5c08bc11b02aa045a0a0c15b0281500e196845aa8034fdc02985ad27214ffe000831ea7fb27fc606829f18a54fee0979060a7f31b1c8e54efd805e01b2771c6c527953b4e7698ee31dae0e3c77e53f780a607426eacdc303ca375284dcdd103c63a4a83fc60f2136487a0dcc547037241fc2b252d98d8e063496c53f5831a4fc29f9c6ad0d4a4f4282dce4520b6388a9f8c2f526a74d4c3b853ef8d4a1acc32453ed9dee079474953d3831a0f349e953eb808e01141454eb98d8a3ade0c784f29b8f3adc75c8dc6a7d30e4440f53e781fe47729f2c3b300a60d3a8fed1fd0f5145de6e88ed106b23b6a3c9c32f22ee11343e28792a5b34a8496c82f49d730d6475c51e9a3d213ca9f1c01f1b95472e0c691ca84e7204440d87550eee09cc0aa82f4a7c306349e953df81a205fa9eec19527954f6e8b284f2a7b30cbc22653d7832a4f4a9ead14b21aa1de29e9c6c9240e1de23fcc7f900c94f4625f8682833b067418153cf81a610329e6c6a50d6619029e5c76309e54f2630786329dc33b441c88ede9da73b8476983931d953b861c8839b1dc143ee01190faa78f04cc24153c580921ef287dc06521f6207a9e1d13b09e54f0609582c6a3e7183c8f98632a773183c3aa93b8875f0ebc1c253bf820247729dec049069d4eee2e180c104814ee6408862ea61b143c2858277261a005412940638042018a232c1a908c91eee20d87ba8ed314bc3b44d578b8e355a965c5a7259549ee26c927a849f14741274cc78a4a331a94dc6bf253533961c88ce4a68b148c9a253298a5a4ca2955c1892555498e3609262a43f062c90f51b1832246c28efc3d923bd34ae29a8d2aa76f00940d744078a4e101a325c2df0c95484e0469212a39b049c8e651f9832247e28b9c49322e513be26a84eea76b1b144d553b38a6a4eca9c7c109271d4c260f59308857b0b3415e51ff830e47fa8fac18923e920c636788308ef31b243bc52e188664b82870c09321c141a626f9068a76700a418f53b18a6a107c69541fb9bd207b40fd8dd4a75f2c541e88b1ca6f3149c0149378a4c3188c93053ad8a96153435d53ab8a724b8a9d1c4bb27454ea63078270a74f12dc92253a589e249941d553a387ee4e7a9d0c0110172053c040539f825a11fa9cec061052a4a629cdc6b30d5a176c8a0539980a20d329cbd39706c60d747f653979c5a0d5471153958afe0e029c9c20900e54e462a9834e98f701340bf497792ee4e444b583cf18f54e461ec83cd12c54e3e0e182889d5f07e40ff8eaea71b02241e883a68dcb09540a9406383ba1b94031538b831a04529c4c3110ab63dc29c3c187032206344675385832a063451b5383a7060e6c1c88fd6a7073f1c1c98fc0a703167c0ea45a58b4a147a767c6c91d9d1b760d086dca6ff173c3034d2b805234aa9b9c6cb0c81493e26f924ea6c706240a0535b8312050a900c1872401488e3629294a157170c11f4d338d8a063c9118ec6880f0d5c8b04309a59e0d4c184937109be138c9b98d530a4e42ac67a840726b634346d18d851a66069401485c726c614243bd831f07224dd61c18d74a6c715e42be93751ae94d6e855825919e944962e6840ca157354c6c5835326e6149c01383210efa41e49b885651a1a07c46934dad804a42ac0d74d91816e0f8a6c5cd8b1b22354c2118da89b23364420793629b23362c20c8d529b173644207850f224a14ec9ad8d8a9b23103c1924d8b9b2236b420d8d8a9b23108420a8d908f1f1e3c39c537d89ba138c1f14477805611da9bdc15109914de60fa81ae99a700a466946fb8df61e42203c433080d4dde29481f10ac94dd626f84e307014dce1ab8d52a69b10ac9a653718a8e15141a946ef80721bba9b7c1370cd2132a0dcc547007207ac0dc536d8a4e0c7c9b5c3611afd4da60ca86c905f243548a550e5953a123464b46e7a492044a232c30b26c2031c373446388ca118c872435389c2138c68f83531ac94d9e016820326cb011c0385363a69a36129b0c46119951c2e385831ca3e7204c39751538082152419f47bb8b82454c85a46e78f761b9a3b1d13b0c6517162e1870f0a621bcc06085e502421714120849908d20b343eb876323e54d7e3e386fca6bb0a8484f47b9872215f43dc87bb0f3a1e041be800310414d6e35786a709ba137c34284c6a6b3204c37e52c18dca4b029abc4df09c60e0a9aac69109e14d4e4098632a6a3138426f90fca5af00a496b8322a2a7454c2f24a3981ea054a51ac2870512091c0e2c1c50a3d26864d08a391462129451a4a39891a126451c534f86ca0d7c6a98d65069a0d2c007850b20e5101e27084df080d4d362e69124880f033c20350fd862a43f29a5c04906994d2630681010d8e0a7c17c87710e2a1f1c4098119089a0d7c31949e3859e) (ReplayFast.packedGroup 6 0x3f3c1af8e18866f0cdc61d901f01161b140c784f325521f943f08bb30f8e1e94a79408b93f627144f9899913ee1b14a7540658d6601ec2d7820f0b42167ca3e914b036a085414680b301720f14964859d070a01f404e81d70d721ab435b85950e960b54045850f0a7a0a94302825b04ae18049c084d1006e0054027905b1dd644740bf86e9023a0ba417587f109aa13cc3f287e10fda1c543e7806529ed022e0eb809d0b424b241e285af042a0a342cf947d0d6601ec107914b0e9606d405980b90b3a0e1403e86b90d5a1adc2ca82a52702417401b804f0a3e05fc08e9491043a092c91b84cd05aa416c37482e905d61fc426a84f30fca1f843f687150f9e53dc06e82650be21734032ca05177a4a64393801f00ca1bd437187490e6608dc969808b1dbe3ad47788ef51cae1192502ca03141a28144cd9173140d53dea7f8bbd02291fc63f882cf29ed2ef608080ff177953fe4d08a091ffa266a374cfe51d861ba470c54918bde3de2951d38f049d452ea5192a28e97416c19b40bd82d202f237cc02919c90cde11c83370df21d2a396c9f903062a0a19bcc1313de303c60c8337182d19b6364819509aa0b5435686a50b2a183431988191022206c869872d0eee452c17a84850cda1a24a4854fd989a0f2462c54fb8a96155410754f9879a0f2444f48bb916622ec1e388a6a9ef32d46388bd91742522465350fb8a5a43ea3f8cab1156629bc55d84d90fe1407ea7b8c4298772dac61c8c2d011a53e25dbcc19187630bc8f28bb6a013407c1ac9008a9f3305c61691e5176953de5b68c19187630bca698bb6a9e72eaca1c8baea75f4ebca798908a9eb00d4218832aa9e70f2448354f192220f3448454ef809a0d3aa1cc60d065e50e422654ed89462c5aa75c18929594996932916ca47b059c91e54e982e20a1aa73c57f070948fea73923f183a0f3460654e7985a30941e38c16a9cb226444783c91121538614c94e0a9c70a7c25193d4a99b0a7ca2a4141853e0502955d4cd0e21459624f9164a0cf12340909066a1df129487792aaa5bf4b7c31954e18d7e060c07094df8bc251caa6ec4bf0db9536e1519108a3bb015c8ee54d984964f02109c2990425535e426829910f9535630186848ec751bc306876286d30f3c0c5805d06d11ea6359938f218604349c894a108b9112677381d91e410da61978101238a1ea438a87950f8e044c1b48419089152b61e6832f29aa13ca9b1c49f01c2062c02e83d909da52b43f1815b26c5535693291c4a9a702341e691e4a12342449e454d183260f4427954cf83de3772a66c1210dd5494e3639252828303840c682cf0956209c3b887750e2a1c8c0a0547381fe183ca3954cb82d2116291bc24b246d44ee14382850212074205ec1790179084e0c7946f22761b1410954c987f21162a63c1d5041553162fb8644a2c7458c8b654c38bda1a0aa60c18f253552fe0709472a97b04aca5dc243058d52e689d86308283050408a54b78d5a1a9434246e980421ba498854b5855206722d4c5fd0c8916962d485a4a8eb062ca3a54b384960b1aa58c6bf0bc218baa57c3cf23c952b624f80e109da458c08954ab9ce639e41ac8dbca9530acc2f592bca4a7494ca1f43fd87fa11eaa53c03101f1529622c845502160d3aa51c31506221152a50c3150bb2147a109d2a92526084c9e4549f855e0bf2a4ec247050d4fb601580709e4b184408186ad0d661f1c3ab8f24a4a718343e288110c6518d631a93ec866f063ca3787e50f8e1c543068101089a4a2408a8337003e019231ac1f10c693c96225925307ca08ec2ed463583b23c92318c6350d1e18c2a4dc60d0c6507ee0fd81f91bd1525e3609496a933178433d409b813605faa4bc4a109d54ab695684eca89f116ca278454a92b49949095493a92231c465383c719315246a4883d3079a31faa48cc5507923182a47d0311ff20d5c809548da39a487690e9212a73b03fc9ce548b831e03fc8b25363a1da4d8aa44c08d23cb040c8f2548789822dd2a42d48507920f4c500548593fe0f34507523f87920f4c607467da47e19f29f0c29f27c14796197861123c9520e07f94809bc307c40ec8de0a9031b048ee547f854a02eaa3ed3e5277a083a3f8c64f0fe151ee0f78ef6a8f307f40f181ef1d2d4fce2ff93f2a4c7063c94d85e10d2a498aa3bc2a528d112f625e919ea8eb0174a2b5473a5be18baa38c3e30b6d51be36284f2a8db005404d5165a2ca13b2a35c243120151a612190c2a8cf043414553af89ca0f5c9d754658206112aa31c0ff0e2a204c08c81fd279151860de820ca6b7063c0c58910a1df43bc8b652ada1de4d6a37dc03b06821bec03247f185b218443f892aca8bf1b0424e916ca8bb090c132545b82ce11fa8f2d1e507555166362808928214f7e09793df058d515e080943f215b42b408c5455894a0b3c9ea5453854a099aa28c2932791513e083840aa89b39cc73c83571d0d512e0de9449854a0832a1fc101287d511e1218e5a9c6f38dc0fe81f11b9d511607f93a8a88708ec9d44eeb890211ec098911c9c6f3bac0f78e36a30b1b248c28778a8831b14954543f865e183422652a9831e4aa2a1ec0fb280550ee11d8264a87305841d5505ba22a416aa1bc2af03391fe601d87f921ad50d630782990c6550ce9248114a8631b248ee509d8c1e03fc84e5099a132)) (q (ReplayFast.packedGroup 6 0x1940eb86a5047201fc2b885af0b3a168483991a1281a0e14232540d8d5a0c449cdc21d29b2147a3a3c359203908e69cd85af0d4a423c0b384ff04721d1a89ac30f104e22323a3c59d0ae2082410e93f5049645041888747111908e69cd85af04721a948478167046216bc2b882090a9616842ce86b3043a4fd489a94a1049652948a0834b104e21ca4c5c98b04623064a068c2e93172df4a068b9084731a949cd85af211e059c032859d0ae2082410e93f5049645041888239107924fe49f923713154fee11889cca7bf27ec11889cea26b167489a821c866f209c19b88d8a73708242a5806503ae15c42d7859d0b4206748508385069e1196232882724fe0cdc4a952a98602059c9fa52a38c1e4fc245ecff920660e44810474b9c6a1d2c7d64337870a0cda456c8ad0b421ba40328a05117a51c2464cb7b0462257245ec6a5293e075c2d78571117a44d419b88c8a26b0c3c019832b228217c4125939b0862099219bc33701461192464c6ad12be250c478895d107a0a7ca2a91412922258245ec59f0b421ab49ca88bba46e44c2456c5a10dd20194a3887478b5e45a441342398d5a1acc2d78571104e0c3c019832b228217c412582650862176a0cec00f010101ae35686a52985019603e806480d322eca7c88a107a622b2032d2c900ca01a42d093910b3a167c0ce8239016e4774954866d202601ac5048a1f065e28b2035c6b3033a01942d08239016e19b4464828d00d61d1c4278c3a8e8f01942d0859f0b3a067435294b5047202dc8ee92a90cda23242ca808b05ce3f6a336d4851412287c1e38a14844b0234112423980ca067435294b50b4202740eb866d226a477497188bd053e08e491f87471ff21ccc68d8ee6917b16842cf859d00d24e448ee92a90d6601ac45e88c911760a9461d48bda3ba4b8c45e85b691930a947d648bd8d8a063c02b855f0412427c7d6950b29f919b6032819d00d216849c8859d0b3e44d48ee92a90cda31bc6528c9719660f1ca11466d80ca16842cf859d033a1a94a5a913523ba4aa4359866d051a01ac2ca818f117a4a8c8a048bd913621ec45e88a911920bbca565135816e0192336c6a5296a01a42d09391226a477497185b70cda0824a858c6ea5530a943d4466da5c616742cf85a10b6e157c10487a92a163eb43368c18a3bb15c42db51358b5e01a42d0939103ae51fc971908b054a5444954419da26a0a3403280690d4a06748ee85a1272201ac9fd884b27bd54262be8768932b26641498994a86f047c956484ba9ae0a4c42553fb8d4a0a340ce85a10b2a28dc50589a510a6273c51089fb142e395ca42808d05de128c9d2832f232628ba89ac6a5286e01948ee91350b421ab4a86884f1412266c4f789ff0d8a395ca4284a309e21fb43bb82f5059227949fd9508aa1b0194a8a80690b424e442d7950caa2b02dc2db51358b421ab43528a37134a273c5109437142e128c50583cd0312214c4fd86c909e21f843f687a50eee484c17a8a33226a04cca84550fa8aa2a4a8eec6a5286e019403485a1272201ac2ca91dd2a1e0a6414f8a69176a2eac5a48baf10fa060c36294ad23262ecaa87d50f00c9544e35f8c44aa233e9c7db83571f41543e05b85b722d208242ce85a1070a01a49c881d72a164aa28eec06523ba4f7c441c89b0522220a9efc0b1016a4f7aa86c2092756542a8eec0690b424e4405b85b7041245a4a858bc1183231bc6298c5f01fe0f2436491dca32741b48c9550b9f5a3e841aa8fa6aa135424163467d894a19f2a84c24920c147a68f4836aaa0f00a40128e72a7bf4f7c83055058d8e0bd29efc6b90d5a1adc9ef8a04aa072a0c5f082cd188954062468c22a9ef53dc54f94ff859629d2a7bd45505922feaa79cc99184a0b3c54d54eb819e03e2a3ec6030d0d29ce1658a72a61341c498453fda7fa120aa17c09307794fc636393f0a7fb12041ff84d0811f023c02a53f58d5a0b1c502539780421bb29a9c6c727e90cde6e88e311c8e0cdc71152a99d7a3eac7dc8fa1066f14bc19b52a5809e4e028b9c03b00723c7280fd01f22e60d9c1ad8e2ca2e739141ae9018a03f38d4809835f20613bae35692a51409395e0ca8189031e266261dd38f254d2ef68008e4306b2405a5a8cfe51f8a0d9470c4a058b020872413d397285e38d23f8ce351ff20d94818474b821e3a0237ac44309911ba62a9834a8dc7023c08480548c0b083c10a82a5270101963529437259216842ce838500f601f42cf81d700ca16dc05e855f22d215c4302834b08ca4e5c91f86e327fa1ba4504829f18dd1ba6a4283c9053e317a371c59d0b3e1684356866d117631a45048a8d18de147c0c686c7292231c416788270c1a4d4a336d4fd0cda317c1e48c528c0b16dc2b885a10b3a167c35994a3294a116ca509391002a147c1fc85cd01f20992232cee72066404c8108e351ff214bc1ac8337872203a2032d2c900f601f42ce859f0b4202740eb86b90d6e165435983c50b5e02e40598215041e51f414681b52296019485092cf054a4e04027817f066e04742ca84650c0a0ba41758717043a04cc16087f104ca13cc06e87e50e2a53da302d3d7177e282496c8c6e88cb165438b821d02660b04266826501ba119417482eb0fe213cc3f287e10e2a1d0c302928d2716058408080ff044a2d42302d017208a0d7c72144659fca) (q (ReplayFast.packedGroup 6 0x4f1e0469432975329bc1648ba89bab37549e354af95ea2c4414f89b0a90b095c145547f93662bdc1488adaa8f32c7c57b829315b545960c480e122c951c66fd81f71d6151be7d68e0906ce3eda9f2c55527ca416a9a4c061023137860c693489bab51e46f08dd4a453346c29a802924513a5e74b82b6a8b326cc58f829f15ed44be0618419225d475668d91d52765402e1338e9784ee09920ffc1ff03ce07cc74b4eff8a5a149c77f4edd8a5214bc29a900a9c8315540e84e299dda0e4476e4dc19c5236dc6dd84171b8138a6714842308323902714ce2908363882a1bcf511f02108c7315423806210b4a754df99bf207d46e2540b8b8217929fec41719c94fee2fb8576a7e737d478593df83ba3aaa9eecf5d1ea20d646fa530fa61e3db29e5cf5d1bea0d7c7be53c79bea3df40f58f0aa55b06249564f558a5207dc9cb4f4d9eaa37c47b783651e993d567aa836106ce37b27aacdf906c63d5206cc0d904c9018e01c8062a74b37d475581f71ef94e6e7048ebd03ba3c3a38bc7170bde450292fc2c924bd4e5671a8ee703ba3c829c0c4bf09f94dce2fb9372a61f37d41b18f50a1bb009c21190dc8f2717643c952d5804a36da7b1c6ad0d4a16742d085a3259201f43428689070a0874301883309920c549e34f619eae3d8c1ac8dfa9eb73d747a883571ef93d261c683971e9530266048f491eaa0d547b04c099e9a3d6c1ab8f6e8e5b302439652a5853e2852951c189286d49962468c82a4bf047c6a54be98242047c5f44a71853251ca4cac99514e148d693292128e5b395c3964baf8d8e2ebc17c52078c1a4fc24cac29f132947663598553294a1ba2441c29f13b9212e425888281d314d4074519585260a7c4eb484b90960a7ca6b51938c1e09ba8c5d2a117693d261ad83611e91460e90390d08c533cd47be86291f013f5e0c192349f8f065436484f321aa462a51ac2a514690716152810d284a52740e24fc19f8e0e541c58fc09f8f3f5c1c48fc69813395c0c68187134529de60482cb059e29da604cc0905922aea538ca71052226928afc6ad0d4a1a1438b85ef0b4d44d68da91f4a21b49d42664c0b82624ff2441c88310a529e660582cb059e29e2605cabd0592302a875c23118692116422896ca1331b149e19222a12721d44a8507b89721a0a689c1931a25417625286c120f540e62f0849d22193bae25b91789a27128c8c14baf9a2618c24c8c0410375262e1188ba0926f040484c9294926b0634165808a91df0b2c7cd48ed8956465243dc6bf212521d647688ef059a24da302c16909f5022e307829927e2157c07f829910e90196045806510f624d40cd8604909312dc8cf460580fe212400b8604927f27e49fd88e2926b01942d0808b28e123e6363951280d712fc9f9806b228123b616582cf11d91816265860490eb4b648ec93f8909321d415286b90d6e28140958eeb003643ac10794fb109123860c6818311dd2376256896a91ab064ca3748bb832a13ca456c215041a011c265487b811601940ce8ce90c0921e6165896e90eb1acc61d8215041a011c9c048498d721adc952915f03a92116613884384622e2241fd40f09e120ce35694910e2e45023b1c6c50ec51ea64a28943078e251a3c9c0d908150fe693f897712a5022e352949f01150cde1e783d518390bbe35686b30473090ca7482c68117022c11c855f0ae216bc2d082ef066e0fe43d49141281a21ec419884d112a224402e860d02020f3c3c948338462212443a8879053e51d219bc59d0ae208e42a58065066d0d0e307829327e10bbe2ce85af0ae2022c11c854b0abe019435682ef0686235c419939b2282233c9c3949111ce0b3c3d488d7261e4a8c46a434385de16842d78571011608e42a5855f00ca0d0c1fc87a9228220fc14f883a8f531a94359940b29390d0e2ce83378d5a0d0c9cd83368687005c82e84cb04150cde0ce8ce9298d0bbe2d0859d0ae208e42a580650d5a1acc4a788e5108a24a44bc82d5031a45049cd84db011a524447c8991059e0bbc19b872921da050c256896c866f03ec07f949d12690bbe090811f127d0bb60208342811708e42a5806503ae1acc045938f24be132c17685710b5e16742d083f9069e0bbc3d490a1066d1ea6356829f115a44d49cd42ef93164f7a176c06504721acc045938f0996497c2a585950ae216742d083f90f52210c46b88d911a6237447188e105de0bb4a56484380ca1ab414f88ad10764e6a3d4c0650d5a2394422939b1159132e015806c87f3152c2b8859d0b421ea2045c2390a9601940eb86ad0ae216bc2ce85a1272a22ec4218baf10964e6c04582930462270a045c5a10d5a165435989f313de27e40459141079e5294a4883f9080217344fe89f5099626842f09038975f0a7c14c8bab175e2ed496a805d28b1210e2d0859527be210c4c5888300564ef48c9539580ca497c987d395261e0a7c14c892ca72b253c47282911269497e2d085af0ae208e42a5806503ae22ee3568fad1f723af493f87690afa3eac9ca88bb2649494e36093a49723064c5c84bb78d8e4f725cec1930c1e2e4636283d9279521ee44d823110f5210e92f884304622edc61783cf1831210e92f8b5516fa2e44a578b9c907f210c41f883b108a20f49298832a82306741a7540d90e608c444644658d8a01741ec91df02c2504211cc2090a96) (ReplayFast.packedGroup 6 0x135c26a8cad1b06105c20d8d51065633ca4c2d2270db2135c26c83c522fa2612916d5250c2e532a913c3c512ea48b422c8169244d47be8f782f4a45b0f14633c6a318cd322e968922d05e9319e35985b8930b261464583d518cd556e367955aa1c70384aca4975ab421b644ba4c798efe366a4bad5a12b460f1418a878b09ae134c26c917d211e05b463c89750b42175484383c12b4a0f548718c8aab4b134c2ea831509ae13644c290e3889e0d1487186ba98f3136c26b8c5b0b424ce4843497589b6135c63c83d512e9568e1e2816b244d568626b84d50f163244ac3959fa1423542acec17908b935de6bb8c68ab37196424151c38266470a6bbc3d5191935b61c68d5a99db0e5420b8389084635dc67694231ad9197632e86610a3d56662d09086ab2f14cc20986752815565614f92df8d3a05640b1869325bd35a66b483551ab1564e04983c0865700d4195511f8a62447a650c4db09b213546468ca118d20f54870898692fb318c1ea897c99c70d8c67155918a9a186c28f558f98fe178463e4d87806602023bfcda10efe361c6a8477f86c20e5c3bf400389b6135c001558d82e21162abbc6d509ed361e3c590a08fb3360c1f687bf2aee342a257c3770fb212ba3c5cd870f15554e3699558a6071b54aac4d878a7233be1e285b69043005407c479d89b61354aa9478b9aa2369c3c5879d072a36523cec8210eff1dfc685478b99de342a001c78b21061e743bd837900060c7a677cda7104256341c485210052447c287850d2606108c6c38ceeab1b1484014958d063d33be676930119dd56363c2873b1a35562e216912a9b0f103c20e8d951b06361c6b944af89ae1354257511f882e0c8488f83ed89ae13642e083ecab13354485bc3611b3520866a8851106c60d54ac38da119b6358c6858049005220846c1958b216e5622ac5c0490a221e1439d87eb2b1333ccac1c02d2b05208626b84d9082e1704ac48820895f19c42575589a23e0fb2ac3c3971b410dde26d84d70afa0dda19dc4db09b20ceaac2c40f064d0fbe26b84d901860fba3ecd0850fb1560e067801aab031b6427b557f809201c2aa9cc492aa631423bfc4db09aa1dfaabec5c7047d55ee36882fc86fb15f41be4d8f8a6a363aabcc3ad29f91bb60108081013a1bb2abbc73b262149fe339852b0b1546160ca918487f30fe493f8c5107a23122abac2e10c321aea9aec18b00b64d72a7ec05329f955ce2b785690a3d415e82b81d4a9fb156c1a746358c6a53f2ab8c61f08b555be289850d0aed49b6327836f0242203c8d792d0a497047c15f924b25a13a36522805b133539fe08f926d057d39de7468e77071e39fa2eac5d50ba21aeaab6c61b0d76175422e477fa7661dfc1ed54ef8f7a153ca778053212955ae2a881d2aad3060c0c288da8f6727fc4a9805b160d1dfe3d9877eaacf172c2e486baaacb08148a15563864a14e48ae50ab8b86031c855875107e146761198191079e4672a68c0eb01e2453a69dc6d30acd300e65a82cb1805088e04682229a6f34ec69b817ea1af1b641f08566a1031dc43ba87c721a64b0ca6890d72102201230ac6150c26147aab0c2f902c21dc438a9270aabf06441489239243d45ee14d917aaabb1b5c15890f0a573064495c555b897e13daaacc6170c81555e0c8805b04664ae695c80acaaab0f74aa9c5a10db216ea8bdc05b04664a648bd90d0aaa3040430686c705f21dc438a87c710264e2c763841b0c5d49c60c59270aa9f0a7c868445188a255360288350aa97185c22d5549845a0b3c6a5501f904e44b480f55478a2614642058015069d55166fa8f7d06ca3d42374c34b0dd2550e2ab86ba8e8f401c3a38e48aa83466c11585ad0dd154fe00d914f008e08aa892c445224a10faa9ec19105ed42a695c80aa81c700940d790a901c52ebe0c88baea31f0644053918f05e954ee024806e9eeb3d4c1b28df69ccb3d4c7ba84191cc954e6207831923b63fe2a9bc035064d54d62c18380aa671ab435085b4aa6317dc345552f8d8e460e0ca9182aa5b1ab4a95c6a10b7154a62b785691ee1549e2b585711ee10c261848d9caa4b1b5484755238aea1b4c2dd400d834a077401c800d03555486826835f20393e4606180c11f2129061658a40a8b30c44a2c551f95d229141648af4aa3b0a6c14789dcaa0729fc5ef82cd186153665218b05059a2b9a53bca772a0553262119228a93b31c460b82cf15193bfe29a8efea8470544a1153818d9e4e0247cc6c511f123860c588e0a923186ca6454798caa5242a22c61d2939509614c9444a46f199491b51c58b364712a00c65f29b112f632c84bca7ef188ca1247538ab64fda1d7c57f075d118e26b8462835306a43a9534189c64d029c8c6ad0d4a152c9c88684a7f751e4a0093fb184d5006147829d17954fee14b8baca72318049fd45558aaa50021d9c3b32721546e14d829d1451546678d81db1da151662a9851ea1cb51648729519184d439614e82a113e10c6e86d831a89fb067c27e4c93a1ca324aa8cc29b142d545e008801500e1544e7a88f6d06aa3d72a88ca4715d60b2457b550d8582035409a550b80924e42a7eceab1efa077c78554fb808e3902a7cc17108fd11e623c8134a9d72d745b382c914c153a601380291ca9535e14e8a36a98f0b245fb54c38aaa073a5d9c101176552d65da829513f1))))) (q (q (q (ReplayFast.packedGroup 6 0x4be40ac407582c6136c26b83b900ea316a0acc3c52b02065a03ac401078a065c9d383b902c60edc34c84db02be056434984d907da145403a8a8b078a065c22984ff02c60edc2ee869909b6057c0ac86930bc60fdc62b8c61181e23b450045e3878a065c22984ff02c60edc2ee869909b6057c0ac869309b230ac6518a1d11da32b21f6c3c5032e4e9c22984ff02c60edc34c84db02be056434984d907da172c2e685e318562a8434e84b314591a766518c9d0bba1e2a2f1c1630bc50fb61e284d90d2605640af84db0d320edc0b1819700ea0c54229865d0a3e0fb425983f712e231da229c6cf096a13da1f6c3c509b21a4c0ac815f09b61a641db8163032e01d422984ff0bba181c36a84f708da1a741f687088f1723b450e4709983a31fc50788ed18e91a760cb86d5033605b40b184db09a613645508617116901d6229819b02ce13fc2ee80750d3a12cc303922d193a30ac6518a1d11da2a8234ec47f0d4213da03ac4b500e9114e84784f92a4a1a042598606886b00ac00d419789aa136c0b18c5d0772065c85043b982c6114cac493c518f1065e1db85370a76142c0b184db09aa31743c593bd12e5058e1db83c502c614dc2db4163878a1dfc35181972946058c4be87090d4a1a841db843507ee147c1bf83b8832f2094384877f076e065c21ac6d30d9a181a0cbc77f0d9a328421a8163032e1dfc65084d909aa323421a8cb50db630e455884ad059e350a21ac4d9194213541db84350d39209665084d909aa0edc29d869d930a32320b1c77f0db2135426b877f104a058c51884d509ae0a7c36d8c3e82c732843bf84d709aa058c3668cb882c7209434e881b0eee20443aa8ca10efe1a8426b815902c613545598c3f12f65412559c6db0efd1a761db85dd0d3a1a4c317497b859e0b2c5598c0520b252f411d93a917a920963bf86d90efe135c26a86d3196d1c263bf86d90e1119ee33d91ed2a091c2626a870909ae0f143bf86a518d6146464883d51312024c1c390868e130edc2e6877f0d4a1a841e283b90e1220944bd8c030efe1a841db85cd0e1211fc0b886a309b2135422c8c8c98071dfc1e286a1076e17343848a2d88fe059c27c48258be20eda384c3b70be21dfc1db86810d32056434984d909aa1c2465084d1196a32ac2ee86d30db632cc61c94011806316441287772a0a0a7c51643b987760ee48434ca18db21dfa384c77f076e173428e86a308b241b436c83b70b4a1a042688137003a17342e785bf09b203c46988d831aa233cc060841907e21c240734c8bab3a0f020cbc12d01ea054c26a84d9032e35dc4c34c818abe201a634c1330cca0b1a62cc67b094e3232476c2cf11d9288e2a792fe92e725cc6718d5892f70edc6ca83951aa214ec82949798a6e16ca4b9c36106ce333a4b8c9711aaa0e5c6d548ed895646ac4764971872a0e646ad479d8a6e181a3c5cd6906c20d6c6a2477f878a425a2d2c53b064910066a883b71b4214dc1e28397216e1e721f6c97b1af20e246ad43b7876e0f146609096876f0edc1f683c5198213dc259917d09b610044b88c7507aa315a200c3b7078a3304847816907da13dc25a8485234245f44b984ff0efe369c26d840124c2552c4bc85a5186232a455390e31445169626d815f02b21a4c2f08c2f154a28845e882cf0522322a200cda70f160fb41db83c5198225cc1888401076e0f1466083ed09ee12cc3c583250b491006847816d09ee12d426d84d32b1e185c916846f0802450435d45a59b4e1e2c1f683b7078a330427b8ced08da16948b78c6892f70e341cb8d4692f325ec2f0897892fb14541a28ca092e70edc36c83c5076e136c26c917d12fa25cc63b83d518b125f61db83ed078a13dc259917d09b235b44be8c809adb0edc1e2908f02d60fb427b84b30f16369c19285a52b3133b66768d6d1a8d330636c83b6995b3274259958098d333cc20d8d8292eb04c400d45a59aa2105c20e8d8308da36521dbc78b09b613541db8c5d0b4a31e49718d6306ba336a2f1c40112e916962f185a492eb186ca5245e38efe41fa2d2c4d509b60edc62e878b069e4ef42f143b787da1e2c6d384d309aa0f141db831512ea0fdc2008c6918ca1694650844f068a197428f837f210e05f435d84d309aa20b43698c710bc231ba650c5a507760f041bf81792ae2147a634c3b707da25d41fb878b18d20c9463ccd5106aa358a634c975076e0fb41fb878b064a31e44ba8345076e113c1f683150f16134c6608d5106c6336c2d08c690aee082410393f70cba32b435d4c698da6197435d497589b21354634877f12e90ede3bf84d909aa0edc6348975994225d483fc54f1b3525d63c5835125fe178e007907308a735441b18cda876f0fb41e285e308a61acc35683b7258e1162229c3c50bc60d1418883ed0f1619741e285e312ea114c858878b09a605ec35d90a10da632b63bf8da702b2135436686db130a32646128bc91b4219cc1a18c96930b561c6a84975878a178c1a2831107da1e2c22c86ab0c360ee4843837f0a3d0ee60b983b90905178e22b845502f21acc1e043ed9b4e1e2c4ba898509ae1354656877f09b232c48588bd507da32dc2f184d709aa0374518829925bd201e14c907e87db25d43c583ed01ba178e850844287db25d4313840f0f16369c6c18cf30b820fb43da88070652354429885e2995b) (ReplayFast.packedGroup 6 0x184408090ad236d367e7688ef108323962678c10719e136662e6840a8be73b7477f8ed70a463b522f3c5e70be6147a6c9d259211536466c8822f045a25226c8cb670466248a6c0c46d088535e660584cc9aef14c48ab4d71846608b448f4d6d82d608aa6b4d37f04b9356e1e58b269ab3009c18f4d4b9f5a0e5c7dc4d4781d23af26a2c389072240ca6a0cfdb07123f5269bc5a300c927d6481829311fd1e563ca89f49a5f14d46694d238daa185c3244d13812208aa684c0930b420f7c8434cf18c2e116251dc3dd212d28ce366915c945f188ca334341a62a0d02239c58308e60e1a510c56f0c29277e1d8838290a711cca9a480d805a011c1038070901710dca9b4761a1720eb4839800f26320d3a332c3ad069d16260de822a88fb1994a5d4347895a382a0a1c11f059a050a169c5a1068e0f0213ac1f7285505f6033817b02fa05b40ba82d31a5e4bdc6c082751b26350423e8cf104aa09646848d371b4a076cacb85332662203223ecd0905a634bc97b8d8104ea364c20a8d410276030c033817b02fa05b40ba802501ce429c38687371016565c6d282571a6e076c96942759a8211f46d282d31a5e4bdc6c082751a9e367c339876119e234242e0841b0b111d86997850f22dd162629980250bca4b9486042d39a12350413a8d4f00ce0b7c17193251ae20b4c0128cf1043a367c2868d230a5e07640d6873521b245bc6c9867721190b4e17182df264a35c46cf857d0616350411d82751a9e019c0d3852f05a643046c9873b08fa369413285c30e56151c9838d9888fb09d497c8d4e84eb367c17182df264a35c41c8857d00ce342469181d90ed1038e2709214815f02bc366915d01c609d42a8847d13f645ac87f957b033a0a8c0e9447d81c626fc10b89eb015e1b348ae82750aa211f43008f790cb228cc0939225142e19341e2823311ca435c1ef8a37270a28843648a2684eb038c4df9147212a09d4472447d815e038c366857722b909d6119816b241627ea0abc5150a1e15da071c0af0b46214ca3c86cd22ba15ac10c8d12815f28ec0578a3702ae27ec3b088e501c6269416784a5042e492c4f540e382ae27ec3b088e5046626fc0579385146e28ec2d18853026e09d40b5822b042e06fc4f586510596053c0a5807f142e006c1eb84a1017e443c7628e6f0b12038a13ac15713f61d844728233137e02bc51d82750ec223940578a37013228841e8815713f64e1451d83e308f909d69c28a370d82168c17188530456085c0da81bd037e27ac4ef82cb00fe285c87a801b07ae128451780eb09e2461408186110fca0a343ab827504b91d863b0807d13491d8651d815713f602bc51b84a5042e27ac15f87611a871c8c90041579476085c4f581570fc21d7490682bf1349055e0578a370b46055c90689a482af28ec8fa83c5103902be057821713d6435c4728a3b220a27ec1198157137d28a62e9825282af1b648ae85710ad6168c2dc8a0b07ba53bc510910513f60b2c50b84dd05c6214c10c908b0a3e559c0ab909502f255b4517832f1fa63f2c338836f24963f4451984b71349055e2b89565145102be86b88e5147644144fd86c30322285c05789a502ae085c74f4a2985c628a468981c10ad60832689d1f70a3d28a6ab385d304bd02be0cd86d922f21ffc96e92c9142e282c24284b71452288447283cb063228cc1b780af0f3e0e72057c7a50f9e484c8e680af139d11f650b8a2108fa28dc676c6d9234111f625086c109e21f843e7847d241a27ea23ec4a10462273c23e821713d6473451984bb145254e4505447d815e0b2c7ee4157947612b44d2413182620ffc23e40af842e27aa054c0a902ae02ba675c171058d32ce36181210932352a513c48906de289a515c61d048e0a2a513c4f1246611aa512c39120f9286e36b82b505f91e563ca8a2914231b5c15882fc933f079c0f586328f2b43fc46f8cb314561b448828a270f2a0f141e8909714351e56906899f196628ac3689105144e28443628ce3051a482c0b48cb7136e43fc46f818509e21f943f387950e0a33b44e5915d0abe1d8c6758a2499db48344cf90ff11be06141178087015533ae5138a0300be2e441b58609280532ce6598669196e26dc87f88df241a267c27284a5140601cc02f84d11c85338e36d82fc999f197ca594cc187ae344a65bc6db293d32ce8828a26995b02642ea94069423128c5084cab8bee191a651c6190c913286447801a993b045c0c6923898f33f049c18fde98ef031cabe4c5d8a5206b23c7c78f22a531660c6955091db08b44764c578f264b8412f4c2b9f423ecc20c8e6a8f171e2c7f64c05a4c21d4c9fb4c0385c61b642d186ba97ab18641434ab3848a0a0a550c539229128c68a085b4945b0f749224a1d859a2f724c2c6d30b7125f67449005083241024bdc18d0322238a4b9c77521a64acc3b888130f8e1c5414f86c525860404a4d922322f64a64292803b210125c62cd948891db0a3c0db8f02916b2a5464484a51909209626e84e31b211ade35b86a70b691e2e80e841720291c2605d8fbb1f66105c20d8fa122de39aa34ec0c308361a662e083f28d27078c9ef45e399d606ba229c6db0b6910063a9809929f90fb6096819b096e054a1dcc16906050ede9558114832f17e42f4851e82c706248c4415f8a9e0d2a0acc5cd085e181a03ac075076e)) (q (ReplayFast.packedGroup 6 0x2244426c36f10bd0e8e1d283a28cf3017442643a5862219e41d290e111320624360888f095a01bc4378313062a2244a7284f10fc21f8c3d290ed2426225c8e18143110919e609b80132592020227ec311062616841ee83ba80df220403784fd21fe215486b8899113a218489a867890c301bc87f90d71082539227ec06f21fe220442a8841112201bc44586cf111e22bc44b836f092e13f425f889310bf223c187831310be223227ec30f06220c4c27e8ff7202202dc4308e32915f12d43d1488b8032005c0098ca11132220442a84a3031201bc10b8885108222441e484ed0fc21f3c8e688970f4612e44498f630cb2137c17186cd22ba3de435d855f0bba428c304913f1135220603e806e90bf0c647fa485b84fe074a3ebc6c121dd1f4e1898315110e470c452430382ce0c0a037c06f241a004c04047a386260c5499d47278e4e12ac25288c28e4f216c24e885e80df168c0378679842e22121d1c8550db21ffc1d143a580263332037c3a500de2264009907f01010e9603788991076223c33c889d074a062c42646798026130c04043a5890a0e9442a83a7859a492a1d2c48505ae210444883cb0112136c188831510b2225c1b791cd024e1f4c3eb87270f5603ec1d3888d08ae0cbc44a406f90762104448888f07961474288830f06220c4c18a8193111612144408897238622143d188af113a1b0432884f10fc643b440488b3074a01bc44d814310aa12ec44986070bc219e41c88ff080df1e8c420889111660e94272883b111e0f2c00b8013062222dc2ba888d07c6218c037805f1c5522ce445848510762104448888f0796064c457889d0d8213c43f083150626220444b91c3110a022426d925325b622cc44a832f111922de369915c91671824a5148b186220c54307860d10fa431444a48af862a0c4c44088972386221416b84df1116121441d81931082224444783cb0112136c17186cd20d2196425c88550d76224c08f88af11361b147fe80e1109922beaba861710fa225408190f909d91e8e44584851076064c4208891111e0f2c04487a30d220ea43d287e109d91e8e41d88411122223c1e5888b090a02240c987a3073a13c441f87e10f4a21849c647a38f3e1e8c3d287e726aa0ea2440c83b032613944208891111e0f2c44083e30acd222e4208891111e004c189808105fe225c244836f204d2206244884111221af427882170fc248c4442487785fe225a435c24304bd21861ac888c90b312dc17f48418b5a0c441898099078520e630c9346906f05c40b481528dcb1b94119822d10711b9641b823110c1020e1d180830dca1de63bc88410a3a005c288830f00260c4418a903d202e40045de841706ae01c482490450aea181a428c6172945211e81e9001082e4122420c6cd0d121ab42dc86cd0d121ab403e865b0a360c4418983e3078620d604c821c8ef30bfc3bc88cb091e22ca3bcc2ff0936121c458472f8b420eea372c3a30106217c372849b10b11b961879001063221621d1c0830032005c1878013259a41fc41a885700da211c07c805d07461b9471284191b7d1b9620a84111b6d0e8e18783151b7638fc20f8e2085ff04b492d419986be3fba041c85b010604b4460812b111605cc08e907f11864834449819900fa21020ccc6c9032a194c0cc88b707a2289c457419986220c4c2d083c28107020c83f88c2810721443bc80831116511c72d88810332224c8be868b0d9217742fb88c5277246aa0ccc6d103321b92041c8510ef2063c45f925b1182135c188831305ae049c329808311260bfc368955d22a621ac87888c501ba0a84151825b0d8a04549ed88810d0e1c4438a83c50c1e1ab4375872f07760e8c45b4083a4b623040418489115d020e364925b1182194c09382d710a21de40c788bf09ae21dc8b687e10f9e1bac8d39413010522fe188831501fe04048b748778ca6049c16b818f09ae0c4418a86ab0d5a45b43f087cf234e020c37580fb0202117445f408386220c4c04183c3116e0dbc457477990a2496c46088c7091646244458779118a5574449807d059621049ea9133051a0a4414d8231110221ac43b861923cd1de68c4888b24b62304463848b10a2063c27787ed0eee483444982cb053e1de282ac09920a9462692d88c1118e122c428818f2312224caae88c509de1f943ab91ab20b245528d5c23b0486509444046e58dca43c28c4c8c710a201f4420925b1182122c8be88af07ae3b3c118821710ed45f614f829105362314440886b297a1ab42eb516f9102431445f516b8a1614542b48a30a2af04a40758152a2a706640a951498546338a829d0531639443e8329258a21b0f5c60650f5985208cc4b750e38d8a309a85cc9650466307a85bc96b04663092856c4ab15354236150829d13f940e61659038a10344342684d719ae22d941178944958b2bd41188ac49e073c0c483507f8db245e283ed4551489414e523945516414106121828aa03b0f7c2db4fdf80924fb27eed1fd23893f4e2b191e895531224251849b15513f465b88b4d273a27227e5c5570c2e4bfa7e0c4a109362cca7ddc38702fa493a7d9c25304b93c0e57b8231158d3bfe24e8b209dbb51544744d6d8b9a0992180cd6d06013b5e5818af105962d1a76acaff15ce473457c4ecb8d96192274fc151248939be1cb838d1d9536ae07582649b4b) (q (ReplayFast.packedGroup 6 0xfa6146830f10c63f12037c06f061e0fa471183eb03ae40141898ff50afa3b4428bc0210a5e42940d743e9861e01bc71183e90a2e07bc768451790ce0fae187806f06223fb41f485110a2e0fac82d86ed0aee21443728311061e0fac0378e2307d207bc8bb46e580260c44436832f10d2210487080810dca483404146ed80de0c3c0098fc50dda43fc90680808ddb020c188830f07d6416c0eb831300de3fd4a02857d1c463fb418a8fff07d20c141738fa1040a45dc78d81a5004214bc2a481af0e6214242e085c7200e095c7c944bd8a92178a1f5c3eb107a12f442b86ed0fa6047c96490ff114e020c36484a30592058a376c3eb107a0c3c03783131fea0c441b790e1114112f644583eb861e01bc71183131fea0fa4009809d01463fe404083eb10824834a0643eb91420f8c1b78859114901be1f483eb097a020c376883d00de32dc43246ed897a43fc04144bd87d6227c1f584bd10ae1bb416487d310e6221a376c87d03ae0fac00983110dd921ce1f584bd10ae125c0c380130102220410b887291030c4c9648d09114e228403486c9246912f644082e507d60fa418984bd231a229445386c9032a12248b687e10f9e223c8e688a110822232440c87d03ae0fac455888111221f4c45282cb05fe1214442489187d622ac440887d03ae0b941f48495110a0b2c447c887042e2236a06888b80fa20f2442c3151d863f847f1853502a2334c20c8e6c910321f40eb83eb00260c4442b82cf0ddb3b0c7e78e190a6a00ec376487f86260c5476f84611de121f61f583e910ca217c119914d107a085c03e888710ae0b2443bcec303de3862037c233045e01bc439486f85ce020c17ec6d705f9218e671878b85ce020a28dc52d26590fae28d8311061e0fa48bb83eb0f16217c43183591bba0f3483887311b1d1e2e1f5830f0622416c2888313062a21bcab2863d280a21dc1ac900f0f16339243bc313062a38f471893fd1c9121be187831122ee14d41f583e9062621bc7188e0903da06bc39a90d9265a5012437c30f062245dc1f4831306b207bc437451b84d20c44187905b07d2005c28b91770a360d6443b887d03a5146e187831122ee14d41f5887f04d2416c1f480170a2e37fc28d81d303aa08140378e0905ce386228dc3151c7a031c2e383111c5a0fa428d885f1bba06bc39890710e9a4d0c120821f0572087243fc30f062245dc189886306b238c418a8311061e220412b82551b8221fc6954881805214d418a886306b238f4188830f07d238240f681af0e6e200c44082591c92386420b85c1201a5012440c0290a6a0fa443183591c1207b40d787390f060c4c71883151c7a0c3c1888dbd18020c8c43fc3912809218e188830f07d20c4c716900f22ee07bc431487d840a07547d3806f05ce3f3a43bc3e9062238b478e81e3062621be8078863a036213e2be83910ed11a4e121828505061aac67543eb804600a46e843e99d5637d4187831127ba1a4c0eb8f5100463d7401d83151ee614d44278f350416357c731886304d2431445183e91f02105c69743e9861e3d4429a83151ee634bc0d7825907d20fac3988d011e59218e00b851710fe075403782912581213e1878f510a6a37d418893dd0d26075c7ae803b062a3dcc14682b3054a0abc9cb8d2f115221fc041884f082e1064363819128e51a4e00b85110a2e2194755869303ee07cc7858f7d1e6a074c153914290c314b49f4485fa1360764a6748559c4638c41c88e46909b14d40d7483b86260c541c7841120491de67a880e91d5519e67a883911ecd13f635586a10c89130e36594c4879b15244c843a3861e0c54136ce83200e3a2c20c9042833f1aac34240838032005c0098ca1033e22641e68855031209b41e2808307462274037886f06220c4c25184ed0fc21e9427e88972426130c44844fd80de146c18983150cf1130e0498f6307850f3603e808284db22340cf889901060e8c44e830f06220c4ca178891079a223c1368855097a225c1b790231fe6131418c889284db223c0cf8899111a0c440418313285e22441e6806f10de02342cd84d50746227416d851d0032005c1878517062a062425184ed0fc21e941d59213065e225c44a91c30f4612e426190c504a6224c08e81d510fa0c643758f1904da3e3a0cfc3a3113a22bc44b8083111e067c188831309fa0f8404144fda85e4e04448884d1125020e00c80170026020c65044c386260c54acd40838746227441d80130102020c44984c5074b180c3454083826e0e94207808311190e961d2889b11620c4c1d1889d097a225c24786cd00de21bc261815111321b140c9877909e21f843d29213112216842da855f111a44f466a8b90874b0e8c44e806f10de0c3c18a95310bee0544a5b85d710c608bc73443a390be13f41d18899074a2154242848b10ed217e1d188608ef30f141e8872f112113f61d183a510aa13f4449885f0ef2223242fc4fd074619a4037851b06260c542638679a386087227ec3a510aa01bc437831309fa12ec44788970cf220ec6848891292a217a33cc3a3113201bc43786c103262234043867889fb0e8c44c86c100de21bc187831109fa20ec0438193107e015c5de888c90c30f1439794e48cf319e441f472f86220c4c397485f8746525c44c44fd874a01f442a43a3874a215442c8897111e0e8c260889309fa) (ReplayFast.packedGroup 6 0x49ea127c61d049d21ee0c1887a91570a6490f48a98c2652a2453c29125b1229636394509147024c843482b83221bfc38287430ee620ac348889e9143016c052489f84620be244eceb911370a6443187e49133125ca4648978d9e480a44ac77505e10036010800c91271b643ff489187263892447c1010d820a843069429253219d48b1488d83ba37aa445c1e71d25221e04492b8910b12948c34881811221a243fc2cb2a7921f614d955690e70f64a97486f890a41fa343c6590d0d21b678b8ec903ba3872434c6c72571219e0c1905d05790c0e35586a306060b1a34dc32f0f4a1f141d5869b27b1201640292b290cb1b149e448638c1e03fc38a875710260454a12862f01ba46b242cc551040e449a42bc0270a624bba428c09325e121360a891b2909731c4546849918d5198e002865f0cc655ca420c10f1be920f62cd94d290771b248c1480d8faa47444154805a0de1f523e9c61905111efe360916c8f7306d434943b789ae03841db472f8c1e1cba3d1c65b1ef11e2e30782930c5d1d7e7c28a251ed11d3e7b185b88e5f0a64a60472b8ca2065481c472781c250ca376d3831fb23f241c78fea8d3303fc14c9249243d15267128e2f06ae392a28ecf630b6914462b18297172114260c793da88c316842da43f39a6e16d21f5c5251a2220121d1c24304b90df62cd94ac86eb08b4899435b853a515219ac1b504450cce37f80a686630a7ca0443158d864ae2189c32f23890c461b790c8861f07740ec8de6860b1d7c15e42ff82ee1aea037c06f03da0784749406f9d56076c78540198a6a507a00bc6190509004e1358c770e9e41d41e6400b9f9e0d5c7f2400580de005c0098005001600641f5806d00de0c4417f82091f4e0d5486f42ff861e01ba00cc00b05fe01bc00b8013062201b403881d706260cc476d85350052213439c8783062a0c4480a806f003202dc80983890646103c20c83051cf10cc60378013000a005c0388333040e075c036828d00160d5419a8f6d1e423b9c014884d0e6241c41e682691e723f6c437884a8627005c009806f00da0a341898f670dda0cc219ac37d00dd0cce0378013000a005c036800b061f0c3c188833506aa0cca19ac00b06220014037830f20320d84199c0b7291d0cc61898fd48083136426b83f48017002c17f8041081e0064182c151294d002e187900500820e8c1878ed12a0e103c1898ff50a3a1444297857d21821cd486c800b0c0e19a42c5400b800a0c3c1898ff5062a3ffc76880412a0e0e8c1828851001610542e38f9304ae30ac2308fc480170c3c1888fed00de0cc419985490a8a22e478d90031082002a020c30f1da21c9c18a830f1ffe1a6406385c71da206941898ff506223fb400283050082541c86087310f6a332c1f88333066a0dd42844041861e0fcc80383151ffe1a642e38ed1034a0c4c7fa83111fda0014037830506b63e84020880d200615140fa81ad0e6214242be900480833b4478d9519263a01021f9c315061e3ffc34c8ed106263fd41888fed000a01bc182853307e639cc1ad8fa10e5606b40fa9519101a400a395c315061e3ffc2e3806f0e621cdc3a6880318ee331c1359003101a3c6a1adc30f06223fb40378017002601b4038820920060d6c05b8ff88d330c3c182800506223fb41898ff5062a3ffc7688f930e5e401c1f98e73061e095434c43f38b8214cc0d280250fd6030c398873b0f6a0fc41f98333066a1cac1bac3750dbd1cbe12b830f0d333f147d0806f002e004c397806c88c321bc7a84415834a14bc2be927d218101060208549037609ac12c8f9285ff004c00b806f05fe01b21f4c53525ad0bfe002806f061e0c4417f8ed11db60d5405b8ee685ff0fa4002806f002e0c3c0098313062a01c40eb86991fea3ffc230841505fe10f421f82591f26332c3df873b035a1c9e297900485ff0c4c18a88c10f46496c17f847b118e059c35084fb0e4d105618a830f1ffe104c20a90071ce6096c82f8fc50e5f3d44376cf390f151a660378013002e01c40eb8311062a14d401481af0e721e0c34c8323082240541aa80b720591a660378313071e0e5405b902087d30014037830f0622400480b8355205e0df605b806f002e004c036431d87ae064ca0784ec8107352c7d040698d82419a002c31307d2020c76f800507223be2005c207229900160378069010602dc1898edf07d20c3c18a800b000a009c72c872f1dea21fc89486990f723be2005c06f00d2020c05b83e9061e0c54376872f1dea44a443f83131dbe0c743bd90850f6a1a64005837d1df11cbe0098cde8d330c5477883131dbe21fc9b086991d6a096477d46ed80de01a404180b7062a3bc41f4830f002639646cf80c3063a1e143878ccd01cd020e03483e92452346c39c8783276601bc1878013062a02dc04086ed01060e444be46ed90760c4c0a886e5a04e0e44823406987d20c4c37692291a361ce43c193b310761b940348151205e0e248134069802601a404046e5862a020c1c486e52059020e1898315204a106473d406986220c4ca17808320424b240344083862601f442b8311285e22841b790ff0fa6350416480828ddb0c4476d83131dbe3b9c1d0872f11411b9620c8e8087d30c3c7a883e907d701bc00b801300e10fa61878ed106223fb403781d707d23e8410182091e36400c2a4852919a1)))) (q (q (ReplayFast.packedGroup 6 0x274683939682ef35fc6868cdd18f633e46ce8a391aca45a46a98d2709be138c1c181771891349e26f84e307124dd2683c1ef1a4d33e69b881f7262214a49044c7b99ba13842718c7b269e367263dd16918f5339669f93511a5131ee51c8c7b1ac932b6102933e990707bc28b4c7b99ba0d646a94a918a6e18f4ab24a3989c2138c0af470b804e1c2a353c5c10b861a9c68349e389c2137c69690fd1add1abe27084df1a6a43f46c646a7a6a233ea1c0c9e3152107960f281df19f105de1d08d7482df0e04242816f02ee1a9c51c8c7a8d4f1abc353947c8703320c1c04ca5aa0229f264ec0f522a532564b7848b12d11246611848b1851121e590848b16350e061c084dd09be121c6488c9909223212641c4850d5e1a9c3444487990612742438c94990732242458c828a1304042844c7b8702137426f8be11932324424c8a9a97c32f8454f848b15312f8624684a5192928c6518849f24c928c654c848715290e065f084e309be28c41c08d7497c30e4c1c786b722d23572518c6a726ae28c45f08d7b071e35725f0c39b07263522518c50d0a3245a4518479f8d66175a235c12106de0e743cf87a50f9e0ea434b846a8667062c1994bd789423b3a5e7c5ad09c60b8c656408b831a022a5e3d1dd14e732cc2dc4a6d8d9a16e2534c5fb0c89295e36091de93c729cc53d499793c6265c16589988c231844a3243b985964f52181c2a3060608e414386a1077128de36b83b917a9277625091848bf717ec2f5851e93571b3441985b8910708c41198ad090a31d4c930484f818610641f8481b8aea32aa40bc6170c891c960c980aa8e3f0614256814288fb038464e443f87ee115a1f0d21d06210dc61ff80ed087d0dae0288c7a860f04cc23e41bb870e160c34441a78c32130a0bac097003505c603f8c0281cb0e5c07440018002002407240fd8ade198c32e813480c7032c2af85710ad615d4600923d0b6216bc38f820500c60a34018923d07c20f140b38851028a032c0b98171023a037487f825b02ea1cb400d908b01fa086c02a82ff1ef204d41a58609089e11ec24281bb034e3b8c62341bb94ee2f820d3c6c11ffa3b8c542406382e61c7c10290950196300491e85af0b620f840b388510aea15ac2b8809d00c505d60ba817302e2006c28f80fd00aa038c1a54063854a08148b481d70abe213c1468031078a0514065817302e2529c12d8255081e006c01b80550696111c0318ed91da206b439887b501fa0bfc2278fff25d23e4a07ec65d058a04d2031c0dd023a0cb484580631ba2008c77c807999ca3b7a031c2e50e5a069c69780190a6a00a4695873120e2018c03c87ed103622ec44186c7114a18cc30581ba80f30c1c39287192716058407f80fd0dbe01e41c78371027e29b2031c06306d61e5c3f388171176220c45289dc909f075c15282e5078a0514065811d01ba529c396908b14ae26ac7478f151e22213c789471f806203740658145180248f42d883e1078a059c4288575023a157c79c801b041606d40e181bf294e1c7c51b8a6914af295c4d18ab9266e29ba52bc8bf0d9222ec3f287e110261d0c52b8865134a03fc2844a5794ae08945364a378e5a26ac51b89f9185a310c5b58bb501fe0a6426d82db278d28de71787e10fc61d0c876813f09462d941128c1c93570b3c4d586c911763ff43f287e1094612344098743146e31f41128b88946f46544528631179a2f1c2ee8a1f8cb21a124d5c88313562ea45ec865b29a926ae36388a5135620444e68a1f0e860892441c2d517ae2e7c6528a370522023426d8e3e8e3f1cb4712813d0e3e43b43ab87e30ede38cc16a88bb179e136c4418bd7173e28dc148808d1c7f03fca19488384e6220ca824e339c5e27e48c58c429c5f13b427984a321c538967128a6994d2266454182131509389645f93d7157209cc53742258b360892710cc2d16d62ed44b88c389c3b296c5348a7f12e22a025e7cbcf06863292139c6c7114a0a4c30782729bcf20b428f43338112040402e869b0665370625984fb02d249d22f3c5510a6e18ec85195670b0a147a2a9c5532a85001600285e69b7f00148b54dbb800a49726dbc00522bd28860028a209b470014ac14197800a065a21ac00508691976002865c9b1f0014ac84a31800a28c24bac00512e935f6002953e9ac300149104d5f800a549a6a5c0052a51185600286149a830014a684d11800a471a680c0052ae51c5e0028716946b001451a41c5800a0712035c00500d520ce00288329877001461d4cdf800a4b2a66ac005254d334e00290cc8b4f00142d34cd1800a490a666c005237d331e0029150996700148a0468d800a1a32650c0051ee131ae002906a980700148364c01800a418200dc0050035147e002851e8df3368c6a986f91ae92f866228a831cfe2f825dec10128612e4633885009567200c853910a944f03042e18d60932b1ab42dd42ff82ea0bfa33ec1890cf91f5e0c487d6913f064444f487f8d8621fa188c49506211446307851093230b3c65949778cb241ea1fcc97707f125f6044919c91771b2445d42d3812e0b4a2c4c5a30b1125ee36d8566919706544bd48c789ba300a462c105156501d603a8d7c918700148a748c1852a518a41fc193107d19f6360867c917f0b944ca48b9853e4d4a37dc35f0df522ce35f941891630a7c9fc48af85b2) (ReplayFast.packedGroup 6 0x38341ac8fa893e7506c82549d393a627dc4e2883d13e52d7e5cf8a65174644d45af4e0b8d9a16d26c6c17d1b191476366851c932b1a844ca4df980020d426f3c1f903c237726d6c1351b2d36a6019850d20e536761a985e49b2f02e4059817e9b1b18840f24643854e17ec3214d8b95ea2c4c83e8b0e9b0b2bd49eb8b0e9aff17ec9e64d7d8c320a9c76546158b460b8c369861503c935ee14994549aef0a445724d7594aa2c144e08b47168a538c5904d6f86a6074a13ec1a3056e09f40bf446b892e11aa683c65f0a3d187e0078d0681c7038c30f851e9ad725b446d8945114e24c26b2cbab18324a7c4f74d5d831e235a6a9c11f02c518ce319829917593526211842120011886310861d0a3d160e2c181e49a7f3bdc76883571db533466e88ef706ca3b42374c6e91f890d76668835d1c260d54708435d86ba0d8c7df4d359abe1a22696c01f0df51fe60be817e8a4f008c29387f89a534fbc2eb4d278c32190a42dc55910b5348636688330b69347e0da806702fe31ac2f24d1b8bee345e36586849a1b074c6b08c6b02fd341e00a8d7c9a0b05cc0b5815299f7053c0a4817e99f30d7c3fc4cf58c9613841324ce592da25942f0896e99bb48f466740bf817e36b2669c5f104cd0946128851e99a33f3470b83591f851b463688300997f0a949854cbd96c6271c14f8b7c87130e240744cb1a7de16ea63dc4e10c96097a066c0cd003530ee33886771e8d3026497895f0526250a23dc65d08f52f8670e8a7a9723249c116894c959b18f42bb82b70a9a5212299c533276d2ade8638b9095674afc9924a7192b208c46094a299806115a0cbc617294900660cb801893c73cd475e81d91e1d11262248f6c90af08c4566484f923a250c116890481fb00542b480fc89031974240482d845e08cc5b447fd8afa0c2c29585c10ffa42f2331c2df0cc60792412cf231dea07647bd47cda9e20f3c1ec8b268eb70d8c0f780e48dd338641ac8fce8c670a4414f8bca8b873024a858f4c8b3345a42db45979eca3d247b583891ead15861ef90968577041406d4271851e06dc41541a987b220ea062c60d0d8e479437491bb0526040c2cc85970f9a1f143ad8777102209c4a8292950c66170c06282bb0ac206a23d8c6090d4647ac77147858ae2147a3c0c6d30aea45723beceb921aa553a387c6c50326017c7e9470b9b1e452a373c2d901fe1b9a181c24306051be636791ce88e3113c23784710de7079400083b28dd3136c16c810326be46ea35dc04f009605fa298c53122c11ade0a2817e8d5f0a9461d44dd81721372353c22914091a3630385c90b9616bc2d881e486d714bc0d6400180020daa2f3c0010bcd154e00085528cfb00046f3409b8002026a337c0011451175600085d48c970004ab3463f80021ba22f2c00120ad174e00091748b8b0004aba450580024eb2271c0010c95138600085d289bf000494244dd8002334a069c00101a5134e0008cd087b70004920437b8002483a1bcc00110590d4e0009122867f00043464309800218fa120c001214507ee0008f8c83eb000484441e580021aea0bfc00102fd077e1468eaf03f637e20bbc6bf293105be0708a70807f08b4117894a807b00042ea93ce80331854322400980020dac1a74007956e2f82000c007081e00040b78d9709ba137c9bd8cf4800f001c6ce8d0d0d6e20941e2936b18f634bc0eb8d1f02ee00ac9b24007904a1adc0bb84e3278a001c1aa8d64800f343491486b680034d5c35b800108320c5c37c8d0c8003349c41286b70012001c1cb838926ae00044f140098d6e14c467c802708460c843c088030f0a1c3c2ee8cdc800f001c35b853119f2009c21183210f0a1cec00480011a3633ea000c6b70a6233e4013842306421e0440187850e1e1dec3a680010abe00640bb805709ba138426f85c31aee030442b86f3048243742f28d6b03061afc2e2909f0cfa32c2004c23b0d5d001e35b853119f2009c21183210f02200c3c2870f0ef61d340b780070b8635dc06086f3048217940c18e0a800f00f435b853119f2009c21183210f02200c3bd90852106138c0bb8001278a20949ab89e30afa00242f285051aca0e841bd8007067d0026004803d8d6e14c467c802708460c843c088030f0a1c3c3bd87b50002157c00c817700ae030c2e090b5281644bc559884f21ba060c337909e801319cc6724001a6ae34140008d9d0032079465e8825078a1adc0138d9d1a0e4db43be87b10f02200c3bd90852106149c9b88cf906a60c246c583a11a2e0cfc3538007001200fc01e85e506f21c2c03483da800320941e286b7004e3674683936d0efa41e43c2870f0ef642148419371003233e40fa937703be0d4c6c583a1067e001c004803f007a00041bc870b030604840bb805709a632fc9284d059a0a367441283c50d6e009c683936d0efa41e49b88cf926ee3482693c16f1b2e36a49a68d849a0f1adc6938824803300646864cf98d6e20940bb84e109c633e200cc8250d6e05dc27084e3003233e61aa934b1ac9006635b80190e721e0c0138825207603a41c493571af520964128d7e99bb1adc211802701ba0c5c0b78d9709ba137c1f290b52816110c9b74c7b8d6e077c6974825904a05da51cc047040e469235bcd5302ee4eac35b417798f633746868cf91b3a28e46b2803b02ee45a46a9853526fa)) (q (ReplayFast.packedGroup 6 0x157c2b58571040a16c42d791470bca161410d852703ca300c3eb844f1b2e0cb43de8063002a19bc09a826508f6177424284ed0fca1f8440987a50c622d7c8e28ca9185e0ee45fe45e58ae215ac10e851f199e018c67a45278a3216147a481e4811f0f7c84580b9078a05f403d807d03ae139404e92c52a66083ca7e914b017a302c66681bf0d761794099808f071336a410e40bd89ca2fba047d4fd036a05f403e84e5013a416c2938c0b199a1aec09987df0702128c55740079b7e01f40eb84e50b6e02f491e8c672a5a47742cc856b040a451c6e98d09011e057c84091bd000e409c8008ef5208e3514a84408f80fa1394413808f199a04c46bc9027200240bc1c48ef49ba73c749924527a0b6139426680071c86400480b852720893596601845897df133400390451dea405c13a8e42955f395c2768aaf0fca1d5c6b24aafa30a0e04167883d85922fba3efcaaf27ae1f7a3ebc07b1806365c047845701ae33322f2c3c527ae53f40da8e570fae1f7c41e811d09421efc2f287e50a161d5c850905b1ac936fe10495149aff0acc184cc7f0611327e6a5863d1ef1320e36680059b7e16d42ce800498ff440c15b85f70a3a352c7bc4131890a001c098898496fb2df40db8bc097c32f7453e82cd185107766e98df71e1a07747564163a7ae058c53d4aafa9ee1f7a4c2c4e5155e31fa4b8c22d0b2d1f7e5d68b65184230344b88c1c8faf4f5c41e87d717c10c2618483fda1fe0ada184c6d31b7e261403e83fd07be17642b785af02fa0c243ef865d20ba001c82390271ef6390c2be8c9f19063bd264fc39122d2400263fc8b5093a127c54f4bb389422e3c2518a67218229524eccc0d13b23c425c7c4a109462a1a591c58513a705f41844985816e0ff22ecc6d31afe16d21fed0ff0bb231fc4c294e707fa168ca61859909ca48fc71a8f6d20423fe47908d4503c62bda2eccc9f18fe4f144c2859d1e4a21648a3805707fa43fc272828d247e139441e89d30d8252049f38bb287fb31fc1fe923d193e15bc4c2859d0b46530c591945923b217649fa4b2380f648f405e808f0b461674680801b049a4fd24eccb07045a2dc21fecc7f05ca1b24272828d00ae01f464f93ab0c7a15bc9e28859228e2614356859d1966539c79289d91646403c7e883fd171d3f46364819522da4da43f2822d0e2a3f42591c3c91179276635689d907fa2c8a792c56f00f61c2a64fc6d320f90ff624283fd000d31fe3698560971f139494688b524364a42591c9d91646543c63f49d98d9206548b689d926d12c8e250849b193d27663f289d9164608b45c749d98e2a3c9494b89d8a1af357c0f24355a9fa153c9fb834a81d33eb47d38fa11d7a0d540744f8f9f1e4fda86ac2471965038e07181e4a19b352c18450c98da636fa83dc55f1abe41ec3184e5b8d9a196c7bc868904ae180c72d813309913c163668688911b3a844468f04a18308b441d50b58b46530a853cd0704a539fe8448f349bbf390c77a81ef1ef5374e73f8ddf03b2374a852c85f27e5428e7618d2b1f89426e7a88d2b1d55278e0fe81f11ba101be03789e2a11338240f78ebca10f0b3c9eb507d9afe16ea83dc5dd1ef141d60c191c081e303ac078801a8d37040434d4e2b865e38aa34dc1190d361c426bfc59d0b3e35fa837c5cf19650c6e296831b0b1941b6016951701f141ae97990c083b707cc0ed8ddca0d306d40e7835380ce0d4a517d3990ea64adc1a5441586161052428c851145d3f667ec89ef053a282a833cb13161e129452250618912128c52750238942408a82fc40904d9417696484cc98632c1414a8bb8907b306c6188bb9187a20f45b749d393de274c4fc4c91937a2c041488ae095bf2bec1488ade95532be41e48b00946328c46488c8509262a6a518caa914612c9e5708ad1166e2c9c1e38970a0af415c523849b1495415e24f94eca0a71b1c92f503d967a125c528503983be37a262ccb4713822c145998b3b053e3162816c64b0c0d408e2568a50a02b040445850118b4653ea807d05315ed23b65b88b0711da2eea7fece911bd93fde12282ba9fe731ac15b4ff18a1614543034fef85420a6c5424feb980631ac7a44fd985420a6c60c4fd3a9ae27e27e6c2a717a13f2629d9072958f2b6c58e8b15158e20f458c45a58bfa16927e1c993148629449e98a489f7f53f41a59399256d3ea65178f8fa9fa49827c6c66f04c53dc66288c5515121294628918718193d0e1b28dfa9bd73d0c6f583651e793d96086862320813d262a68624934f265c4d34f2386c643ea78ecccf22613a966e28ea506b23a8a78cc8231416275414989ee9e2f3df41b08f5097a34b149a34005800a4f32425c00710951d3e366874e9047208c148829f178119b691f866d05220a7c77d8bc1078e2f4278ac0271ca13c4e10395149e23303441d8c509df74c6c319919513e118ce31993169de3062c47b4ed985420a6447f4ecb81fe4bf49504ec98c124fc275ac94312be229c4974eaf82f216f41154e9591d201745224e93922601745884e838c420a2a740c44f03c9392e725820a9cff07bc0f18e949cf3450c95b4e698aa21aec6864e5982fa0792725c5510bc938fe1498b4a9c67192c2ea84429c5f17340cb4e25871e40aa70eccc301a5385e31186ae9c27153cab84d0785be07940fd8d069c1b05f400449f79f4a) (q (ReplayFast.packedGroup 6 0x310a21fcb0116860a7c4de4273859e01c2074ce431ef607f48224063800e0a9403140b18d7e19ea031c00700f6018c05b8f1318ce3442031c00700f60b84357820b0502319c0e180b9016633340fa825c80133e9c704803b04e5001e00480e9016201ec0039479042a26ac2b58571017202cc105851f19be086c0ea8d1f002a018c7d94403a2d208521c6cfb11f3e0e6c7d740e9800e0024058807b01d2300c3a785710ad60e3410581b500ce100c35186b318ce186c2b080b31b2e337ca7e806303aa00543368133087e19bc34682628cdb01ec6018d8f00fa086c6d6440380f635948a5805326163334048840319bd03a6004874f071a05f400380b122d215c42b5855f03ae3ce410581b52336438407485b10b5e149c63d851e84e73ee47d08e091d7a3e9c2978359272d03a641380e9104619b44f78a0b13aa3db41738272816300243a7916900f602dc05a80b118ce21746008e1d1ac9217605b80090e9e45a41c681d7000e3ce451190e101d23bec33690331ff20e44845902081d3020c07448598baa11623a7c009000e545410a454d8a764b8a1c6c007001215d4694406f8bb62aec2538aaa8013001c79c8009071a20a2004c00900de0e342a6807d0d9a0b8c9128217228e55ac2a8858f2286005429b8a1f1b59153603791190e9e0e3403d80090d9a15840038f392ade0e1405d85770a9e15348a589a327362b1c476474f816e1d3a1c6c007001201bc1c684c28e9f1d3c004438d9a9618dc7bc406f8a3a00260038f39001220a442e806f228e55ac00a8551042e168c1718009000e0e342d885770cde1f5e29b825e871b01bc8a3885d10b2001c73f838c80df01bc0038f39001220a2037c00900fa21740038f3900de27a4037838d801201f40038f390fae3eb44668fb9071a1cf24f4c3df2ade0e144f44a679f7a3e8c1cb8fae8faf002403e885d000e3ce48708aa101062332224c0d502fd01be003885d223201ba004c07d10ba1b4c2b4856f00120b8c2d19147043216e4ab5858f08921852004c009150621742d787d70da615848b4856f0ad201f40038f392116299c31b8d070bca05f4120947f0cba13343764a67a23645a4369864509fa185c3098a21158e086c2f286ed1af2094c12f400990ba01f43698561150616bc05c87d714ce2a340048007223245a479c911b1bce4f72546c06703ce078466440098ad21b4c0af87bd0012185c07e82fe9507299c3eb86d30ac221748b4856f000e3ce463385b90b3a191488d882723b21734a2c4a6f8b7216744f547d794ce217488c807d000e3ce49cd89eb04361f5a534d067161e461457a47278e4e29da533c6d3016e16e42ce885d000e27aa532c0bb2285298e56f89b693d715a436989ea94b327c414789d693b70a6c14789da94831b4c32249fb963a4f5c57b49eb944229a242ed01d10ba545403e80071e7240e4414908b13d323344d1c0bb1f723eac85083911f4125c65228b13059e2bd2128d3d704a123b64768c0c8faf17947cd4727a9ee2f8235cc7d70e4d179635c85e4919b4fec807485d800e2f42412cc3113f91f7e6bb89c08faf08b416782c916c11c9e1168a590596299a35cd4d9059e0b2457945e594aa290452145db895212b465740c5818a13260389409030e12b4917447b98e231445bd8b0f182e2a3436184ad2a910ff60c386c323dd03161168ba080e3298c1168a50800f01c4062813500f601f4366856122064b24003828d0e5a1d3ca3c851d1cb645a4059856b0ae2357c8458cdf1ef21774301817d0cfa18247f58d97023a0ff423d89f916d62ed45418c2d186603fc16d84db011a1c9a23dc2d5175211ec1648c0713d22ffc36380ff297d11ee4d18ab91546132407f907b09b64d62062c071018a08242b8856b08f60b7c10d851f199e48f403185af0b6233d223dc007259201c4062857500fa0abc8b48205228e29dc99283fd9fce3f141fe83911fa9031696490ff00fa1cb403d8071000e027415985db041e407496285b729fa452c1e2847b04ea29dc10b80c51c41176e6df8070818b031426482cf194e02345d044c994c6023455140c589920b3c5ec88cd194e32d40628cba899329bc42e8ab91546031455842759fca3b0c70c82751f9d11eea4e8a09177e31bc0458c1687fb2f2450a8c250116325a038cc7f00e10e2e3458a1f099109461168b8680e301c41fe82510ade18e403e86d307160b8c2d191471d5e08642b386152ad6112607e8d96871715bc1c585af19663374502438b8da6198c10e85851cb101c61fe86d30ac209442b7863d0c7215a403d807d2592001c42c80b7016a02c403891470b72011435c859d29ce32cc0bf90ff278a45a42ed95132296216410e824b02660994266847b29e63b4c593844903b220941c58f1e8bb7314460b8b7b12e22c3a23dd06d081e11ec63c90a288f71334216865d0bb50c266618cf484a317641fe40078612001c6df813500f601f43668561220613941468e570e9e51e47b1851d1cb60f1405980b90ad615c46af82050a3e337c7bc86890c0612140be84ed0cfa149c3f287e10fc63fac3eb88130f4a43b40bf832d20f60474128847b027e27ec0708c3488f74f5455682c91fae27aa128ca65238a2a9209ac5751905023e10d8251058d001e1848dbf00f601f46bf90ff09ca0a3472b817d000e0f141ef908b011e) (ReplayFast.packedGroup 6 0x2abe1b38363200507a60f481e71c892a9e55389b0955b0a541508bc0955737441af8eda95532344489829f12052a9e56c8299162127564ea829714152a9689d9118934716042c282408987346c35584c28b1f163c22d41f583ea529a445cdf503e63aaa0edc1db1115115e35d91a488ab42c4832845508ae15642c741cd93463742085cc05039a1d4c0e7810b2ae1222e4458dd094cf299c5f182cd188d2a8e62a8c0d059e2a22546cbfb18520b2454f4a8596262bd4541c2cb15d12a0660d8c17091630521fec2cf07f929fe6128bf705963262533ca791509298e1218ceb2081296614687d30f1528de0be81f4946317f422244499efe3d441cb8f6c81a3034422449e1894a2782517c65d03c915762cf855c94471b5465149e9899a44922c1cd81088915fe2bf858293c3045c0c79162937317146b749b593720cbc4da49db89a24a2c26649d985360a3c4f049a19b26212a4bad10f2505233688e826c8fbf1f7c41241c984320722427cf171ed920ae415932490974ce46349324905731a41c1480d8822410a402c9b515ba0a4457c47d785962bba3c5ca6313b62ec414a87948e5b0b3c5ed47279cba3c1c20c8f088e1f018ca3f46f59f023d4420e8f7a8de341148008357202d1b8e80091d51de919ee7fc91d51dcd169e2d3822a8cc73f64a5745dba4f2006a2ccc243058e1aac820451d9d42475479e41c98392147a206c445088612cc20644dd9f023dec7a8841d21350c6e2be831a88ff103c82f447b800e01ca210c6c3110d0f7e0108cd887931b4c331416f830605ba199c3cf06650da62cd8368858b1afc1624271846209c21dbc3d90e1d0e9e363878a86e312ec1b84399846220aa1c6c4ad074d071631181c486eb0624857435d8d8a44e2155c2ab146d0d4e0da835285ff060c1db42c58532537a13fc231101909e636c8a3a837307ac0dc4275a75e2c72139cc271852178460f4251930a176c5554225848e09720b1cd711e0504be150894e811f04bc047413381ea46ca098d001200e1084739410f871a299a077d2f50436528206ad0051ff20e6480040bd9b2202f2062c3d9100902f657d890b04622b2a059c84f045e08cc5b1407b84663032038caff15862b9c13c8af8800f4b2400340638de22962003c00700c604240828ccc80c7018c00380d5054e2f52031c00700f631ac06a806301de01c4059851d01fa233429b87a281671b3400382e100f631ac6cb80b300fa035403185a324f2006c8ae84dd12ea035c8b480fd0a6e1bd4345407193d2035400380ef07be018c08790ff10a228bc170807b18d6365c098812f199a1b8c03e8133099a058c13f828d018a1cb404e82c5044a02f4a4e867b279609cc0388cb919322d1424b8dde844b16bc2d882fe82c70a1c96287d701f904c606a800701de0f7c031810f21fe214451780c500f631ac1e2807d0e5a27a42f28a77119a4b142b0828b051a06d439383c909da1f843f687430eee09d4a81821d044a14345b190a120b50316087800705c201ec63580ef1b2e04741ef83c521fe27a403e80d500c6214470c8f3f1fce04c40628307070613347ea8fe3109626841c980610cd90316396825102c611ec062867a826328bc146843f050e4b148b48374821f001c170807b18d603bc6cb80b307be43fc4f4807d00c6085c2d192790036422c26e8975099a043c09885e4821f133470c8f3f1d863f9c7ea8fe31cda07bc1c989a1021e403a077c00700f631ac87f89e900fa0354031923d0b6e54b46338599058e55bc07e8561051614dc1468f7904ca0874353809124f2006c07780cf09a211fc8588387144655041ae813194ee04c46ef475199961d4463b48f983de38d2476cb690ec62db2264cc29094a29f2128c4c9201d0316062825082c74f5c0b188f90d82311a0b1d3d70e5a13cc3f287e10f8e1e940b18bb3251a276460e8c27287e30820b1d3d7255a058c4768a81150a296c2cd94388ac331ac143443f8ac210fa1bad0e50e5a0dd45c7928d09420a6c6ba4375a55a13b43f287c706ea4f748bb81ed149a294c524943f13250dd665e8a7b06ea2912264c4c91ae927a600380b701aa018c4f44a2398f228c47f149e998ce4fac9f646b9a8f6391233dcc391602310c4fc8c2d00c2515a1e4cbb3094612841e48aa684eb1ae486840fd9cf215da06ac67b04ea001c170861900fa02cc03d8c6b017205fc06a8ccd1f9a1b4c2d780fd03c919ee13a86d3000e16dc2dc856f21a909e61e3948c84eb09d48708007203a0f7c6338d0904f219ec029807b19a919ee2a7828927ee04241a8427984ee09e492c9041264909d6031800704ea09141218ccd0cf616bcab792790439268e0f68df48cf7018c03d800718d619ec1218c670512091466681c7119a09d2476d3d514fe354c5ef44c9a04613249ea8aa915ce4a8c52144c9a0462d0c5288b0115de414c08f84c8919b55bc10e485d9c0e07bc75d438d871a0e541cc8fa484eb19ec79c800700f631ac03e8063013a5454962828929fa1474121827490470a7c521467b80c6001c13b91470cf655bc3a7c243043919ee0038277051a01ec635807d00c60b842db9515078a365c08e90ff0a3a090c3968dd50bca35d43368a6920463f0c956834715dd19b6872900e8c372cc457d829f136d0d762f2835d1b1509d681c85e504e915867e9829b0542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fe1bd83288bdb3d4c6fb83591ebd178e01380231b6916a665086848b1f000400d45018d9a34d227ec501218e0daa097c12f155110f6003816287ff357c37043eb92a630341188b70872b180c37043558b820faa1a7c91512060b2c480431f85862d82173cf471e8a19c47a042898afe0e1a034c10100d10a0e0c7889c84eb2444481891507722402130c90327ae244211ac90312223b7448a40178416005a0ffc90311d20b3c48a41fb87aa0f4c48840d581aa0e541cb904683d3436c18f41e189c2192c13041b9984a4a9464b419787fe4e7a0bdc18511c5057e0c98189119d042e53c827481ef283c8e289c8802f005c96293472a6603dc003815f2212231c3a9905b0cc6042a0afc017258a4d1c2db83c501ee057c8ae86db0d9a05ec331882917c201fc10b90390bca2d420bdcde91f6e38247d083651b0a085c542415f8ea6416c0af816d99c6198a0afc00702be3cd207bc017258a4d1c2db80f707ba44240b688290cc607fc82d40f7802e4b149a3800702da07a407b828902d205e417d9095155210fc3318bfd2a8905b600b80071e6a3edc7048fb91e1e3e8429183650372087c0afcce3016503de6718828819f17b42ff851e80e312fc1d2405580fe344200ccca11ef1005e8b48009850615a45fd816d0506002436c91090032005c27d81690fa6296488d870f2a620c643ef84a7200100f65fb88d0802f00f400c8009221205b41418007002e4af430c8a2122361e2c13c82190e1e057c18c81e1100a4f747f6832f050a243200bc03d003205b4141800900aa0b8400b85cf1346340202ac637090a442436c911b0f1627ac2ce8279043207ec0af870f0632353c0f081e50cc201c417393dc807b0064004910902da0a0c2b4856f0db2185c9fb92bd22361e2c11a89eb0bd616bc1ee84f502f61c3c5d981970632353c238401980120a0c36c82790b52057c00c84fb02d205ac02a85fd146210f406780f70035006600486d9050615bc2b48007003208642d4851909660d3c973859d0b7213d413c803d0ffe46ca1a7c5fd050505b68b4858f00120d541ee828302da057c27e410b9e6a02ce059810a82db0f742d785690ade1b640038617032e4af42e68d0102f62ecc1a7865d09f605b4120417b8c2e552ca27817b145d0d3e1a78bb3001e12dc040458f80121b643ff835507ba0a0c2b48007282213f6004835507ba163a1aac00905061b645374283a2d20a0a142c85715f90a0e00486d9000e13f414285a30ace0f74a778157221220a433190e524c249e414191430a6e0d5430d8319039a388c7f68aa900ba26d21aac7ff17b10a0e884882902ae55bc11588c502f2230c14482830c4214dc1aa861b006211fa1aac0f708190a1627e800922121b64003882905c20a142a881d1001e012c0ce819b22f2052473442858012442427e88290cc655bc36c80070bc616bc1ee90e506aa20c414285370e9e097a5f8cbf7053e2b7a142d56f0aee363431082850512090c0b4882509f520c6331861b0632076c71193dd155201745fb48259062209227ec0bb09f92f666738bd9081913f600484fd07ba15dc2a7858f800e38247d08fa706b2163a27ec0bb228613f254aca95183e0b245f848599c26147c6c78858981714bc681461b8c36546c3ca82a118692396325879c825f239414d812e91cb235c14e88e4980f27641508996980b168c2ed4ac59fd23f1420b8fe089fb076c79a8e091e1e00e456243298436147a0f3c32904cd002600481e713d6167436984fd0b8a1464600c21b17ff097c991826683cf05f48648b2683c3079c0f081f91bb5079e6f681e71e0d2fee0da806717fe16bc2f38bfa97ff15bc86486d31a76319c2dc9119227641bc3224bfb8da613f432285c5144208640e74ac59f423ee47d6808301463c8a11ad0c90da616e484b8e2f1965042e5628904801345a40048bfb228615442908537000e338c0e68aa9105210fc331810b22ee4f740d687350e922ff410f823505cf0b9c3744bfd95be2fdc14f805d1586021ca0b410ba336188c085803104cd2fee67180091052198cab785e319c6001c41483e324b22fba5fbc9af046226a25f7c6930439178e9fb8c67104e0a242a7954c8013338c05d8577228614fc2a78f351c123c3c0f191731f7202ec75e852f0042178c8508fa71c123e84004835904622bd22c7cfa11f7207342c74be381d60cfa33cc6791efd2b7e581823115a5163e75e8adf1a5e0e441cd8fab1f6a0e0c426846d1855042e085858f20ca2f862d18bdfa4f233520f6c1ed03f2373a5ecc03101022f06076801a8b1f49842c74bb58b4636ea457c087115d0cae29c832a956f14bc55b81ae97670d2caa3819697530a0412e4a79a75e356c48847bb8ce61eea533c52f2a0e27b697981ae934f351c7d04997932e269c4fe82c913d9276653c8a66904b12cc3f447df904a27643ef4b69871e3daa01ec443081a51b401e4b618b0a199a0ffd4fd03fd2d7e2a783c2964f268c2fd4afb800e0f8a4fac9f512252bbe2a78df8911746d41ba48419e6a210473141cd9cfe073473f81f911152b7e75e91d51f412b761e08ac7812e46920f9cea91be207cc79845a98c2e16a255cc5050a3d076e0ed939a9563188414441ffa7ee0d2c9cc8557051107a60f481ff1bb92abe58387f1920a0f5c58743618fe22abc72283611c45) (ReplayFast.packedGroup 6 0x23f4483890906fa484c081890e86fb001c482890700d6242c18c89090f4e1e84081890f091e0dbc1ce42c787ca5292081c4b52825007e003801f1a42245200fc007058e16dc1e28669020616d4229801f11a10b1e00386d322ba23f42da85a1121202342ce8595219216dc1e2890523ca190c47f4103800e168c47e82db0d4a165448a85b72a660b1c08188e90a1223440c1910506f90b1e00389130b4224242ca85248207244c30686bf09b21d643f786511202418c0958913297a23fc4fa82c70206510a284c0071226183448186c30b4623f416d85a11212167c2ca84d9258a155428487ef051a27d4328946b2275155600385a1121216542db8525878a1f2c3d6943912090df600389110b4623f42d08909122a1b041be89048a1316dc1e2800728121dd43d691c5065e241200fc0071206063435e86d90da62444489812f117614243b19099177a1f9400f85250f8e33e496144dd8a9e1992237c46f1b9e00b49b386350ef23d6c4278049217511be63c8f511d5605f426e83e90ef236449ee825b1f021bd420b8f730b6216bc23744dd9ea23aac0be81d7214a2a447c084dd1a56475420b930f27ba3dcc2aa85b108dd373e35c95450ef136fe003808099b3107c66c4db589660fdc6e084fb0d56516a6d4c5e12972517a6c8d30f0ef1230e46180b29b0b0abc0394d81915649bca124d339a6608c46bfc93111b6022c4b64d7994be23cc1188a7c96ef08c45bf479584621e52206ce33081929c65388b769187230c05e4ae9960e2ba45228905071a2c4a4e3c9c711b208c44f74d77a20a0ada6b8d1b3109a45e256ccb0f13622c4456c8d6f8d8a0a0a6b6c943059e25826b4c185027d35767a18f569ab712fc3454d5387263fd2699cb89169a022c4e44c3b8cea30ec7c545d19f0a19cc7c3431f89c20c7c0f245839a66397a2abc5832671113e22785570ba21892342c6cf0d09154e2a983509a9f38a47664ab5956a294a6a3ce4b04290b06029801a81a30344160866e88bb038c22e46b1812a29e2354c6a90d6134ce73383651b650d861b092eb104d347e1d9905a99b30e6c1f44c938736389223ac47507051ae69d289e30d7125062728941192527e64658cd8929b232c4fc818b129934460bc80db02e905ee0c1817a9a13016c6f849f9919633644fc4d03aad2057c54d4ceb9ffa3a446e581d91bb5224671388911c3d33761cd83911cf90fee1fd8d64988f06f492c4c45a86e2522620cc471889124624884a11881311e6238c3d1a6627f266cc1931ab9333e488849d122933369c3899890bb30944b58231170d07ce0be864a83db07cc0f6885c999708bc5b64abda4d62af464d48fb82fa1752251c4a5094625ba47bc8f711e6128447d4cc986a60752047c08f043932fe0c580a6997b05f447241cb8396335261fcc3f092a3092620c491091231025c2c231170932e68118cb914a932ee5f080da90633fc497d8830807f00fc4924c9591fe242c4888903122a244c4fa860f032a4a6a4c6ced515ed26264c68989197625aa4c6c98d1929229e16588a6997712544c74abda4d62af42518cba9973128c5a2498d894212244c64cb5820245ea657cd6904cd32a6a8e94b4994f1b3c9e841978976065a5e0c2a508f5218e14c8862959b14dc56645278b02149a321c6190c851a3629b868c911f063c44744638c1e118a55acb3f091a2d0a343c0f31781057e0c7815e8c3b1b3c25a86868a2b145430e913a867f06d4033833e81c71a8c0714a3593522b4c14f8ac29283128c2448ab4829b3594601814c90eb188451a446f885a11ba1dfd09310ea250416488fa87770efc3a983ba993354847244c7f837e006a63dc17d0a0931e6104847a8017002c7e24c7780225072621c175078130d63078c3381fe509a618cead07d23d4a617c04907650536351814c985b40bc7fc838f20412a2e4438a8a88e305f42384c2b856611ea605cdff1f260d647ca4bfd8d9e45fa5fdce511a56397a04ad541012a02641a64be39eea3e0a5f0c42b25f52f6653d849718292ece0b584fa90ef21dc79f4b8f9c92105c71e4b619b264c92554cb4716861294529446f8baa11ba551ceb511b12a169c3950494f34ce482a4a6f9cca3dcc2088f5094d3008c0138dae901b10244068264828f051c23c4a5980fe006a4a4cf511a5e3aaa49ec1b500ce2f8a47accbf0ea513268cd90b126150ef65c784c887770ef41dd80971c811f5e4e6805b15a11cb671b8ea91ede07dc6f8438187021f5c39682b9059a0e0245acdd50bc91e3e3c781aa908f418481e414d81c611620a3c14d028e05fa237d58b08de3a04406483d929223d4164893c851731ac145482193de29ec60c94e1175520362ea8ef28957203425584a91641203652a84a7148d104e20988468faf20f460d44138fae107420947d7901a401a35aca031616016c4ab46b3968a1f5c580425184a222d223cc00f1041035e06b847881c71aac35986b501c5104e2098ffe94631e4c6b6840a945f2a8c7b849b593ce0b2c50c49a5853a2692471cc25298e2a6a2c6c1b500ce053c0a486bb0137053c0a4809a83d307a42c648cf800e231623085b691870c640b1489d846228f242bc57d181520c632e8482900b2c7477f8b1688c311841f147d392e229a23c5c9070e9f07ec1ec8b1c8cc326148568c988c571b149e186c50c55)) (q (ReplayFast.packedGroup 6 0x69e0d381c1800e23ca0d3c7a7151a069c1718a9c834f1e9c5468d210f4e2a3436682710382069c34441c194fa1b1c13883c50f4e2a346af9511151208cc14e805f2a5e221c0e08a9a84e31e9c4d58a8c8237018c53e8bdd023e1e9c54680070d9a51e44a282ff19fa0d7454a811b112e308c329849304e22f1ca8890e500b61c4a138cc23000e251453e83dd181a01741f38c2121621e4c7d4411b80c644841ae8a9514fa038400389450f4e2a3436688e305260e2c36282710b6e1774a8890e50abe016c08d435d800e25143d38a8d14fa060c0319121074a01c424288e3052613bc1389225181a1f9ca888b6502c60f64030870522010bfe00389450f4e2a34031912114fa2f7416b80ff05320bfc54a807111c61b148ef8c0c85ff0a6407f8007128a060c07090751d961c540da87e506ba309444b8c2305fe021c0448b6524b23072031c7a7151a17dc23388e300c63de2233cc0d0f4e2a3453e85f70c3a1a146ad8655152a119c262912d2a2211ec4f8806101c2388c6de912b171d119e3d38c8315190f9e080818309260f9c070919080c71e9c5468659194a30342338c2114fa06242f784ed0fca1c544f8800704e2352c4a295111afa018c23045ef878a352c2db44678f4e2a3436585f71a965562171c6cb0bee20cc7bc8d4b0b690a4e00387a7151a46cc41986cd0b6a189c47182712a222514a3c8c0d15f655bc288821d19fa49640e48537201509c63d38a8d14fa51e436681891a4204d45e39121078a05f423341a78f4e2a341e2848514fa001c47981a7051a09c452382331d9e2a6c119828d078a0f745448a9300be02244348a9d193e320a138ca7d032229d416a87a7151a0f1415982a5133a448453586c701fe0a0c54d84b51532135c09388630dfa02240e0c3dd1525069e53e87a7151a0f1447981c1148e0b8c52f91f9052609c454e81a719f907060e085ee85c70b8c53e88f303221e9c5468a470466213413385dd0cfe1a042fb8db72242079414e86091a2917be674820a85270f1453e88f323f21c143b986c7113e09be14f899c838329f44798ce714ea1e9c54683c5090a06d413784bf096a2a5454c81c114be47e437f83990f9e2134417826714622a5c2fb90b1117d07063d38a8d097e2a5453e81bd038229ac3e4912105261c2430085ef0fa3086428f4709896a12fc1338c570e111f262fb88a917fd09be0da8a7d11e606443d38a8d078a121447186c909e21f943f387570e0a47e452f81bd14d609bc40d8a9c84df339c0ce860f052609bc11d825d0062006a3d3c7a729fe29f23d3c2cf143917564ab8c4b07ae319222ac2e30a1202542ea84548f1f15ac10a4531884614c2392d143002d19ee024806c8a53081c23d41f78a5207dc995465788da4ce2312c17108b1174e0ba8d208ae752dc70544c58d9615b42b985a888e702ac392894c87c7006c0e18252876305f40dd419f8d46067a120c8270cf506ee340867f0c962ae20bac007231a05d41f189aa82ff54b47bc41758ba606ec262912d0b420e7c36690e7241a001c334807f0292053c661817f1ef214140f282410a6e192c7f5851f0aee33ec2bc81d7178e0ec404c8175076a11cc3118d9d14521e4c12e93930c4a1e3c533865707d63aaa3c7cef91e4e406ca83878e8caf299c7704625a2ee299ca0244738c4a10147fb417f8ba606ec262912d1986053c0a485a10cb6195c239883502fe0f0c0b88aee8d5325941ec8c848377168436690e70d161a2429b8ca10376153c68283c28ba71b3400387c302a210ec35486891a6a352c03f814b028a174c3d347c382a21a2a3d3c5372286096c00b47a19a9654ca3bcc05d120d1d6629789ec8deb39dc66e8e75072639c2379c20d08f503260648d968cfb075c23d90388ccb25ccaa746438db64572315c6c715151556207911d0825149629b81e51abe40b2284d25929dd0c3e74e830f1e010f9e09083e689d7224c57d44678d9a157c2b585710cfa16a430485dd0c55118e3608a5702c249da15ac2b5103511860809270884b11ec6fa43af8f920c4a1cec0890d350d3e0809348860b01cc6fa42c783160174363829f2ac24ae213ac30523fd09867d083e91d7904763018976820743dc819401f800e007c08e8912803f040c2db83c5000e189c468801f0b6a114c366812f12223ae43f2875704c208d41a790590476090ca1288fe803f001c08189110b6e0f144688eb90fc21e949ad82751216007c96285950b42168c48488fd238a0b6c0469211065a1b14486845b24c24a3c07d88ff058e118c4874275873a001c081840f0c4e54cc1d78d21199e325413a94bd04690ebe1ce85b7078a001c08189110d8a234475b87e10f4a1f9438a801f121a4b14229920d0b42168c474890911fa41d4a1e91c4873b001c313828d19c604ba163c6c509d61f9440988ff1db24a4c4328d2d2915047600381030b6e1b4c2304103800e007c48686d90b6a167c2ce8103122617ec98141038db216d42cf8595000e4b14a9988c711fa16dc48383dd1212007c48683c50fee040c48a811d058e243a08ec6bf05b6136c1e2836f092a484c32787a70f5a1fbc3e8860f23320c4423388ff023a23a41f290c503361bca163c9071b82242c16388e906fb0ebc42442c7894e241418c85e106fa0b1c212437d8f861ddc4688331220a240a081c007118e) (ReplayFast.packedGroup 6 0x44c49c8213050616ec4b0428380d202c4464911305960492109c113127202cc69b85b9078a01a405888c9222623c41648124822702cc69b85b9078a044c478821302ee3482109c069016223248898d6d024b4f844e34113816634dc06fc12b022216d2058c06922261b1c0598d3705aa1b641f585b9078a0f7406f8125123a255447884db0b3646344b080b112b6484c32784950f565234262869f1272044c497412581be02cc69b86d900d208c452e918d16fe04945ac81ad82560fcc088c5710ad617fa06fc0b31a6e1b642dc83dd078a0fac0348111035a08c406f8b7316f22dfc24b836f07e605dc5ac9201235e4a020d6c0b31a6e1b642dc83c507ba04441f5891d12c225541f98177127206b444c895a835b02cc69b86d90b720f141ee8111112e25820bbc57105be1e8c69a821b037504461f580690162044448e895507c2256a088c4ad059e08c45b9926d16f101a605983e31a6e250c0348a6d0b721b6460b8177221a04420bbcc1702ee306a088c94301660f8c69b80690b721b6460b8193222629b460d86bf09e21f8c8768111181a29ec4a18c170326306c8ee814317b6086c2e1824b246e212c2668468822302cc1f18d3700d216e436c8c17222629b460d86bf022101a605983e3222634dc5b183c500d2306c36694790b6a34d42af85710ad605d424280190a3e29ec1f5817d0bba180c292821b182218245ed913f182e0f7444b8c0f291a3052034c3c507c6444c5b182db01661afc0348c1701620f741f58c15181e135c32784950b36484ca4687ab17b6131434f8bab02271834152946914e101a61f191130d7e0f1427280690223044c5d580d18506271a034ca7b12860f148fa91b517b61f94252819307c6444c35f80b31a6e2d8c043883f00ae03446088069054a271c4318baa81a319a420780d1054a2082068c2df042a1e3c2d885710d1a17fc435825f02ce05cc0684069822201a460b411196c61b6451d80b10ffe0fac6078c1507c229ea034c9c72226250c46a84e516c60b6c04380b304262eac0898a7b236a2f6c1839469182a01a453840b18166044405880b302220fac4a181ad0316271a0d6c6d9035a2f6c1a38eeb14f506b669b86d90fea0c1c91b821b07e615c46c78f48822315d415988ac8163037c05983eb0db2075c88989c7031a0a7c77588f1059e12b4a04814101621dc43b689570bbe1c543ab875d09663e7476282a5035a24bc5518731284a03fc377874d02220afc9dd40df8db208c41f1889716fe04945ac83071696037c4e343e381660c763cf8575058b0acc9a340b1859e1b1ca0480b10ee21a5440983f30abe18b2089c0b322260b1460b8943032619a4152831d18221274a2f87e50e2a1f041bd80dd084e271c1f290b114e204043068113227a015c2af821486f70a94133825d07464c7c9bf431d81660a944a18b63010e03d4133825d19a60e8c122817700fe4b3c1f183eb002e015c18e42c58bba178460880f528a505de2508c0c824b271c05983eb05961944889819104620a7c06f950516961dd43b782a50e46202438f8a5d0336049424284a709f228b42758b74824b3e740bb948681bf02cc1f591131a6e08c406f85d116b1037e07f829f0462037c52e9409059e12b43b887750eae1c8c9d492d1047604846348b7881bf03fc307829f0d8e08c4438819105aa04ac1bd8bc707ba2dcc84584db011213ac5ba85e1058a52c4a1380dd01be206440883ed02ca1d545bc812525420dbc0068ede8ba324d405945c38b6e47742b5851e8b7705d436688ce89df168457d418f831e1efa262c2d90d7e183c34f43a9811204841b78d690e361e943e783a90d2e203a261cafb0b6d124e00383f88307060c0c2818711ad122e8489424812302442d3448798aa122c627447d88fa1b143638c1688fb31bc3648c1888e7064c8e9847288d30f5c8508c2c88cf103c466440b8ce64122069d30108da14644ef840b2742034a22ec2ff12dd0fce36c83f280cf274411888e6809f132c6748043008a33ea025c1b500ce0674025804f19f50f9e4b688db128a37844b3435d8b7616842e1432385962dda17fcb8b046230a2173c2e718761742171c39b16d10b864118a5285bb06748d242938276107c01380e721960c8a138c4cb038b011c37941a78db2459a0b7c16f168a125458e416f8912121a04ac0952505046e0d3811b0592018c4f8411b93ce018e0d387a7151a05bc03182b3054a448467e82e302360b245f280071a42320449d406382de069c0e282b700c60b245f2816f038a0adc031827111c61b240d382c919fa03fc14691df000e24ea138d511034e05bc0e282b700c60b243d38a8d17ca01842fb861d17ea048423d828d1a2e54c4038864d090a2a54070811707ce1c445f987cf260611a4724912d082e388a0e2c1a702360b240b79511051a2f940e288e3000e24ec11981a8838b54440d3811b05922f94030816f054e4484171828d0f4e2a34003893b00e208cc23e8a9482df09c489082e3034e060c3d38a8d052617743008603152a03840b782dd19fa0b8408d82c9053e4c4c5f981c50c460de2171c6c702350b8613890e5034e1e9c5468603152a038489086010bba060c170811b05921b1c9898bf30d9a20cc31190c3021a4fdc0f28379048a19649c48d9908b90a4e00391b304cd09c63d384c31519))) (q (q (ReplayFast.packedGroup 6 0x46cc1324063800e045c031845d01be0b2c5ad82311275037e0038117035a10f42af806308ba15c42b5818d053e1b1c02c816301be022c17a86090d2a182c30687710eea1db4409876b0eba18c42ee81bb1af203d4a298d32837705f402c840f000e10f40b1806528aa217436c81e50cba09cc24c81bb07f909ce5c289688377048488b919921561ff415e888880c710f42af800702c6019404681750c12018c06f41b9a58a02320d6c1631089016602c89f100b2001c08b4177800e1b3404694791a421aac782817702ea339c4268ce904ba082c1408252822f272411888da80b30164003811703760a1c5b2808700d2058c61382ff0d7e09cc60f805d031606b4610893706d2307413c9417037106b60b18059031601a4003811703760a1c613827305fe1afc02e837b035a0de421e437b800e10f40b1811700b206ec1438c270c1e18345d68c2106f30434152938f288a132c70b821500621e74133428780d2017417f818b02c610f411885f70d862e0414f85e1126e2e0c1bc860f169a0434152837b271e0a1c12c92671c1d0de6361829f126e2e0ca138d6701fe0b2c5a682a528d22d6a0ddc059022e0bfc0c5800702c61824034805d037608c42fb86c317020a7c2f08937284e2e0c07f8623169906ee0be8059087a001c034805d0d46182408b82ff0316058c0328c27183e09cc35f81ad0c4616d489688e5101a0dec4268412835b309c77d8c331759045e02c818b000e10f40b180650d9a29b404685b5078a18242af817702ea01a46bc811b00ba037c6138b65183e2f74043936301c2047c61283dd183a136c18586e71842188c5d640df917217da02cc007087a058c032894512da063414f80590c121a8c06f85b50abe05dc0ba811b27e1037e003896d12ca251414f818d12de33940a0929b1ace23cc4b580df022d01660b1800712da25944a2829f031a10f4032805912d602344b7926305961cbc94d893b12621834152946912cd02360be86cd21ae16d202cc17d000e058c21e80650db2079402c8ce51abe348202cc007087a075c4a2816312da259403286d90b720f141ee896300d2247c046859b06160a7c0d6877100b2204c06e80e1074e23cc498918d06f506b636c800712da2514363829f031a0bd408b84e312de0cc40d688f2822f2514031893b231a21e202cc7710eea1c5440987ad022e18c41d580590df5058e18e843c81634f5c1bc81bb04621b240ca82e5000e058c16782cb1af22d6c31680b1171118b646a87e5102618b4317929b0bba2e0407a89c928a635bc5a6462d8c1e18345a6947717050de60dd8231032a0b9400381630abe15d42fb8bb70ec651543078b831af22d3403f8e1683770b9400381630c5a157c2ba8d370bee4f5c5db88bb0c12183c3f28931102618c42ee81bb12de0b2c49d82a510d506ee0be856b0d9a0de40dd462d89ca001c316896f0d9a2312316c2e5000e058c9eb86c9032a0b3c16588f31276236c75b87e50c5a0a94159893110c617da316c8db042a083402b8047290603c41d189308bef210c4b645efaaf2416a03dc07b12a5177e01287648ba314644f581568b8716849418adc811f147c10e865f011d107620e8e8a8b53040492484608b4f4984a3488f51ec9060e0c188e1199914fe0038073002d14962a88aa48a2b32cc2d18515216913160eb84c489f334dc22944c58f66017c03088da88d30b648f944279c3239243398e468837055c8a180fd00d205e42d3441598222c2c119895687f708bc5b68b490a222daa1f8cb6f160a08bc4a843eb846622721f1cbb501790f860988d49083e41221d7c23312750dbe74688f086a3056c3f190ed1fad0ce675c87e510261b14a20860f133e4a4a185c3af287d06ee2808571037616a216fc803201900de8148391006e400a0d2c0c9294d00de1b7803710163a1a01bc36f25f2413401b903f0852476a01bcef720520b7c20d83730b82030c01281a506161fac20a87310a7e1ed436f83f1006e111c19c835120310dbe814839320890c8e91d80b70645032e05b804e8193032c0648ce6864703d467442dfa53a1a72162c01107f5063e24e818e850700bc33d4239855a11ea109c94d09ca27e20bdc18902f507a60a5817d0d6d04961728bf0822714b40f440d1813a1d3a059c2a51f1d01a600380b3063a01a2058c79f058901a608986cd00d202c44649113024a08c44b080d111e253344e340d181a2044c3668069024a08c44b086a3016602c4464807f07d61abc2508c0927a9034608986cd00d2049411889610d4202cc05888c922261b1c16782cb11e224e4a00821b297a170c49783c501a1049608986cd0d4201a405888c922261b1c48e8b7f024a0c8c1678b5914ba52f41f58b4b07ae0342092c1130d9a2dfc48e86a3016601a405888c92226049452e807f07d61abc1eb8e3f13b9049608986a10d4602cc0928b5904262d2c1528238842701a405888c902261b345bf8d7b2225049603480b11192247488986c7023e33045b84113816601a405888c922261b1c69b81130462084c52e85b5024a2dfc0bb8b59023e0b2466083ea824b02cc69b8069022608c41098a5d0b720f1405888c922260b3c092421380d2044c11880b31a6e16d41098b5902560442109c0690162232408985bb016634dc2dc83c522260c8c0924113816634dc2dc83c50162) (ReplayFast.packedGroup 6 0x35fc3b887750e2a434c130928d2566022c5dd4261942a2f244558c50847301640f2c7810009072610c85a3037202340cac5710c41048665b805881bf026466f40db81b6016449e820a81b7174c02c80db01be08542b88cae81b7016406d80df8aea085206dc40f000a16ac02c8403002e06f477d81d704c101e64b68079192d03461f984c280f731fc6dd405980b200142d180db00f61b6c0688b1d136645242da8adb0602157c0da93b481a301ec36d80050b4616d423d885f00f61b6c0039155024101ee06880db000a01ec57d856680f705f400380d1032a01ec06d90b7000a168c02c8627042e0a1c10990e501be48940e483c50f62079206fc007000a43d411c82cb01be4f5a11cc94508ca27c20e4c005042e001c03d90b7244a16ec32c83c5023629e49eb832d076e25120cac00701b601644838af7163a2c1c1ec819527c226ca0cac0db000a065410b85bb0235065657b800516420b2c11c40d181b6001402c81950c4e4394068419581b601640ca800701b642dc02c894505b61b3461482d9057a001c06d90b700b2001c4a28193000a168c5e0887713e2278c35c885f00b6223c6d48eaf084e308485c94910a6e072216cc28d0579065600390b70d9a1a840028195053a08cc4b7835b11e6085c14382cb0e560ee4a8290b9090a26243b8939f27461f1c1f289671d8e236a068c007120e1b345908af7042e2bac16589fb01a22c1a15ec47b000a016400382d9128a0a7470481e31e1e0af4366896f042e23bc14342db975a144403d42d984660164313847b21ca27c402d8e08857b00142d180590c4e29942da4117a112269a06dc27908f6001402c8627022e036c36c85a30b6a0af484594ef220a4fec003807b05b227dc6e381ef1c023814014885685b3016431380db1aed0af6882853925c6450c15b81da81b701643138117000a001c2d1927908f61b642da82d922d255bc84594ef02ae0af415c82db01b603c48d940db8db200142d185b524f2441417f811b0336036a17fce111c3638542f1885681b705d403f83ed180a31ac6b08667048a036c8ab88c704ca10ac311840485b71b6400285a30b6a45a493c847b220a37246eb8dcd1b96046c29690bd01e220046d7878322ee356216cc00709890af608b8007000a441410b8287875e2f72139d0912325045e00281170473085c5754127842e001208bc005220a2bdc2d180590c4e045c58d8127047255bc1438b21059609ca143c6d90c3a196429b8d8c84e708e42af8007120e441457b81910db2016459082732a0a1dc440988b3162e36d49038b1884e7189c8724239800a058e36c915c824f001c4838005220a1b6402c8adb22ba0ae457b81910abe0d0c165811b02ea2c8208bc007120e2c5404484db220a2bdc16a8b0700b2049c08b8adb016226ca08bc0050db245740028b1500b2189ca778b07000e241c1e78089220a2bdc0c889b321ca017434d9261163101660be816304e608e457b86c3000e241c0c88059022e15a42b786d3000a2c9c10c821714421854575865d05962c6c8d4875d0eda0bd414686448473058c02c8117000e09cc2b4856f000a0a1c4a286c3047224c410c8217051e185449d865d059625a48d4875d0eda0bd40c688da8473001c02c8117050e254c00285a324f20af44b187bd05b208e493084c512ce0cbc71642d9800a001c13985a324f2016408b82bd0f7a0a1c4b1894512a649844b3832f08f6131446d829b1c050a1e02c811704e608cc6068287000a168c30c83c917ba0b5c2b785690da6171432e8c2309ae049c93c82bd0f7a307404482d908f6073216cc28d24c227c4610818b0b510af62b785690da6168c2e2865d24b229e422a81c8850f09cc1198c0d000a0a1c1e283cf12ea3072143c2730466001400385a300b2045c2b4821717ba15bc10c86150cba308c09384d71a0228845d682d9181a058c3698287216e27c4387818b13d63abc22a845b04f2308460e80890b510a1e0c992b50fca1c549ce89f082c709cc0038163185225bc1198b2084e7284408b41bb877a30920d6c61724e9058e08b8059000a15bc6a582190c29045e02c8005163e045c0ba80070b4625b41198c270da204868a4819d2ad5045e58f8007000a25b41198c27220a1b6c10b920d192e01e406fc3c50acd01e654e8bf923f6326a02cc00500b22c7c003896d0466190c6134059916e001602c86db00f2045cabd812101be327c0024121822e348408b88330241045e03c8117000e25bc5c5822f164104862af807902420164882957b14da06b414683c51d721f9440988652292058c56d4121824226ca0d6c0070359045e02c8117196e001c02c9105035b25ac58e822f170d045e02c800709ca1b0403c920d2292340c50880df022e04840b188c10fca21ec479822f14bd058e0038931045e2d32090c007139208bc46d41178d82291c4d98adb113621ea06fc00712da2c7c1178b8880f332dc02c40639dce3be41d6807880b3001c0d6805910ba018c4f8894516ca021c034805d282d01660038063128a2d9404382db13e201640d6843d02c6019436c85b9078a0f740348c1d09b60c2c6108db50ffe308c6bc8121016202cc5d640b183161a62031c007087a045c03181ad053e058c1f985b71a4221741e280b108b9018e0038059087a15ac2b880630436147c2f8824b2802)) (q (ReplayFast.packedGroup 6 0x346a1b4c61314810cc669b85b885530f5c5c040b3855244141548b9716ea001c4918331171a0f3c4e58b67058e02f414f947517261b1c1f9855f100e02cc5a7433184f20aa65ca8b75000e248c5cb86c5255e1f9438a82a9172a2e5c5ba89cb000e248c5b3829f08c90aa65cb8b75000e248c1988acb139622ac5a782a919c50cc65ba8b97172a001c49183b7065a14445a7856300be064c36289cb0542427c198434396ce2d74a7582cb231a2e6219bc55f0c690cc69308b92863f12145fe430b831a04041a787110e2a1f143b8844d0d1e0be2180c5510c0a3a0a036c61f00d905f610788f50429034e0be80d2819705f406540c982fa0322027c17d009d0bfe0be855285fb05f420642f582fa0c7a175c17d1a8d051e0be814685d305f442c428982fa0a2204dc17d01350b6e0be8cfa85b305f42c741e182fa078216bc17d08ad0afe0be8b26857b05f42bf428782fa26e213ec17d219909860be8526849f05f4719424182fa36b211cc17d04f908a60be8d9c83eb05f435d41e582fa34320edc17d0d1900060be8000839705f42f341c982fa19ba0ddc17d0c7d06e60be9340834f05f427041a582fa134a0cac17d07b505de4ab8c651822280c6318cb51615050e0be86cd0cb21412093d27507ee53e2090c0070da6425c09087a9066e303c1e58c0c82431b4c2dc90970b6e15a42b78d3b0aea157c003847b0242049c9ca8902824f16dc2af85751a7615bc2b486d3212e16e409090a10aea11ec2af8127065a4e544d78ac315ea2be402e8fdc824f11ec413812715e9048623d8007216a1d4c0e89261001e41cc0908127135e2bd457c8afd00ba38aa093c82700d234244f741219286240c48d89471296235c19780611fb903e60be814501e2052c0004091842a14dc192817d012203e44d1856d0bf503e60be85371fe233fc3ce85cb0b92001c00b8ce3195e00c449e80f9011e231c11381a303e9024629b832502fa049c0488121134627aa090ccff0f3a0484a00821c824f16ac17e8120812314dc048807f024e32bc075893d1769049e29f817d024d024610c8217024205f404881db024f08a42f340918a6e17942f585fb0a9e1544374809115d1048629b8caf0f3a00c423c824f2ad6005a06dc1570f3903467368f411e7a3a8466c8f44815f107c20e408d8316478a045c559039501e64fe8951177230f402e8da480b305f40d2400580b200140908079011a03442af81751852001c06d8219024e05e411c8c2701161afc4f88571181a2ac4057408b82420234045807901a205d46148c270d7e001c2af8c0d015e27c2093c005212a036e068807900b2081410380da81a30234090805901a2079461340d181a2189c0028059024202341f98c25024e512c5d641279ade27c2068c08d00f2048400283c500fa25140d38c2507b23032046c07900b200142d1808d02ea06e2046c00500b20344a25800500b203442c4817904320232068c0050b4601e406880db0c3e037e00384ca81a305f400285a300f2016406f8219212a350406885b519ea15ac3c240d181be001402c92590472034436c800700b20014a7782090b6245a41fc824081bf01640da820501be0a3400285a3000e08e409085b51ad61af436c819105ea1dc43ab812703220bd43ba90d319de13ca093cc97142a4a845e440df85d20bac02c8205000a168c11c81210b6a1b6410b8a7f024e26d406f8bf90596326a06fc89b01bd049e5e682cb174d037e6778eb881630a7ca824079800e01e2057cc27128a201c5d6408b854a016203cc059000a168c093814300f2121404581bd0392162410c8b6102e605e4a25817d0ad615c42d884810c420c7c741408b80b2022c36c800500f212142d180af00b208e404583f301161b6400281270b4602c40be8ce723663e32058c17d0116001402c856b047202c436c85a30c961f42058c57107e502be2da820517664252045c121047201e42428143024e046c0028059037605f42d186cd0372357c34185710c96037c57d4079828608e4002807907ba022c10c800500b216240bc80d1011b15c443a408b81160484093811b030608e477d808d133a27c44f395051a861dd2046c08b028601e41ee81270242023453e8bdd128a303460e8bad05ae047c26d80890161023609082391df6022c03c86d9000a049c08d81832a0a1dc43b688130eba02348f586c7286a2e9c53582bf1799023600280590b4606e4046855f1d91022e0a1807907ba00141e281270242060c11c8c2717f22a744b680af18a631f416a811f00ba136c044808b0d36323c0bb8bcb01fe1ca4876920082ef0164002862305b1022e0908059000a0a3431991e728c208640ca407982860f140908127023608e402c80050116309c03c8c9703923bec8c2408b8242049c0a183c504c2046c02c800502ee28540458bc9188e2bea0bbc143078a0484093811b000a168c02c82bd27ae4f8414689e7111605dc50c4261823629f45ee92a31849050e0908127023608e400285a300b216e453686bd0d461b6414382d91df606ec130814318490b6615291e68287046c0c1916d057a050c4b78c2918aa28641ec93e0857b267453e829f27a9050e3f6877702862f7419889e682871f8c8768142850f2fe464d8a9d1116325a130c059150a4f546bf87710e2a09820ddcefb0306016455e81bb2a0a) (q (ReplayFast.packedGroup 6 0x15c42ba8d370ad6001c28f80af0292053c0a8807f0b0a086472c804f1fd6082c17582db0b1a0a0468840b38b6215c42ba8d370ad6001c47d851f016605240a781510b0a086472c804f06420baa059c5751a6e16c42b5857111f6147c057c007033a161410c8477109a3964105832103a902468b48091040a02bc12b8404815f001c1ff8091040a0a342ba855f054a0abc20380af088a02dc6c980690166103420883ab130624cc35f943b09150eae0c5823100ba30dc1d58bb088231e5446f440da1d62602203c255080b268405b4091800e0244103c377002e00ee01d8ce8812302442b58571080a15d469b82070db20d0a103c5751a6e001c22280af024e040c2d883428123101c10385710ad6140404885f10809101e2b885750ad6001c00b8ce90ba632bc6698405a26202da1cbc5750d4a16bc2d0839687fb19a436680230af2162a1f7c6710a0e1d621f0c02125a90f6e2b8856b0cba357c26343b987b20f5c24343b791ee128c46e898e87571afc84e4397866216e4a73859687273ffc1c8902486f738c428d8e2286ef24f411fc007236506be0fa80f081cb15d40ed853725f61e742df8f6d26fe075c7bb8f2b1cc214bc0608025035e1cc43a6823f225a3ddc0eb8f4f01ca0d8c1cb83771be60fa4799820704d61c9a1bbc209261d03967bb80e51e9d0d5e56f823319950d4e0f781e31c9d0a0613d8281041507461a981d0869b021c181420d841a08540238cc88007000c2d44341800611a219ec00325b50cee00186fc82cb000c0b2432580061baa190cba904150bb61768f151d450bb601480251cbd0b6682d806883cb089c0f242598f4217120f4c6b51be904c660186b0815f04c41f080af1d09049e2ea86a907a60f544bf40d3892230fa05cc12d193902de1bd834c80eb04b48cf848309761bda022c2db0999008e29b81f30a3d000e011800300ea36841dc8391260a35ca001c0031ac5008e0118d510a76567a020c015006205140a582d880770114933400380060c9401d80231b3633cc1d587911a161cec12d93791a71000e192803b0082360c03a8d9b06ae02dc207841f01a6000c6d0403b9b4201046c1803b000e02e467480070046049c63b86f6824f00ac0118537065a452c38581750c2e33fa05cc03b0a52001c011842b0172008c215840f024e135c26a8d191aaa0bb43c687db19d204dc25886771a7900ee09380750676354403a81e90a5a00ec1cd82588077103c0f4804100460cf421183210ef6420c01d8cd70856338219ec023087210cc6c4433b824e354466d81e9000614b401d90830ef6207c1cd80411b06034e6ca80d31ae50c960938d5084b3136c26a8c5107ba31220f4c1271aa20d6466d400389b61364296839106ee000c842833d0ef64ffa093c0230a760104192842f1b05010601192cf1aa201042078419082201d46798d9502a20162020c12707de01040118cf304b234c2093c7b70f1200ec17683ab19b634742948d9a818f36d435186a1024d01062e380c7008102de1ab833b080d008e01180332b0a008c0198327068201d40118da709ae13541c9842907fa33cc6d08d9503d219c46b983db19b602dc67483b71a150f6e03a80230ec2358c2a28da109b64c9c1af90830fe64d1469243b7826e0edc3f54393804645a41c98d9b0fb2369a1c9c341088201d40658cda868301d401183230726103c1a08cda8727476c011434187fa008c6d384d709b20f6c6c185c107260d046b143fd804645a46cd4393804601d46d38761101654dc2078d731b2a36840f4c393095d0116022804303d1008e0118d511b4202e66ca8d2507360012011cd5100ea369c2068cdb004602e4679840507fa447c2988d830ef611b4841838300760eb46b143fd86b20d946b184131b3502e666d80231b4201d46d3842706b20d946b18d9b0a9e508c6c1841707fa35cc42683ad01721072213cda100ea369c88f8d83085a034c6b98d0b07224752211c023004e331220ec4751c19104e1d684dd08ea2bec27a8000881b032c03a44059b4e36846798d73004e108c1fec3770f3650b21edc4312a6d0ef6003898685db136c26c82ec87730014692433ba17e0cea1dbc7390fba12c21d7c6d5102d0eae1ab833a874f220c580822f16d500ee26d84d900760d6419e437787220dda1bed56f02ae1e7429b939107610dee6498d5320090d3637290008697283414d8c1a8687069c13142958d5a0df20ddc295069606ec09587e88607064485442ab8db216d2154c0052a890a56000834c816702cc14a82a9142202f2154c0b30f3e0aa49a382b301650aa614a8007016628442ba80bc852b02cc15489cb052a2d9c14d831d15950a56154828d2af602cc36b82a9051a43c45cc828d139602cc530834315960a545a7830316ba44245ca886704760aaa1a1ca1b01650bc61468ce28553001c4918343172a0aa41a18b9505e22d9c0038923139602cc5ba805d08c62e6415a830486f301740c587e50fce1c54382811902c202321a1c2f116ce068475f80b285e3001c49189cb03160d0c17887750e0e2dd402e80a9000e248c1ea8b808687001c4918343172a06a45ba434386f61dd438382e5000e248c4e5818b01660d0c1bc8b99059e29840cd8b8116ea0f5402e90b325ba2e321bdc2e5000e248c4e5818b01660be486886c3172a2e641a183798cb6) (ReplayFast.packedGroup 6 0x291c043858914bd026e544808f000a026c54d86c507b24abc1bc899c81370274544899d00ba024453580050f0e0c12048c99d1512023c14c80ff01222a6c04d86c7015d026e047800711e60a6407f809115360014aaf80ae8123023c36291df0381023e0478ce3011e0ac454e408f81222a4c2d08a7d000e23cc0478a9d000a2a241ec81a91f8e046c04d80010792291c30c828f14d5026e54480911526168453e800711e62a74369808f0bae45745238a5f00be0312048c00711e6023c1e88a7d0d92064c00284f30fce1c14958408f953a001454d899d000e23cc544805d01222a7c04d8a93079e02240478001148e441453e86c305364ae2047c00711e62a2404d8a93079e267402e808901222a7c04780afa20a29f2047c99d000a1b0c95c828d011d026e544899d0daa0f7496e85a109fe05a40b58a7d2b320f041969555000a00042b78a4705360c2c54b8617057a0ba2048c99d000e23cc544805d000a320c0008424811f0a445118a6a80ef45c418940519eae28947a5404d874e2e4448840458002083a020c1911acd00d62508b3c8033006400080411a510066020801921922f442b791690b5e00d42e8853f22620f0c82a8ac6806b01045e88afb21920afc5e880352579010602085d88087092c13240418da615a42b791690b5e274c31c863d04fa341c32e804100860bd4132404380620164075893d176a4812020c00713a604cc369824f0b0a340201ac6131442186431c8c00805b18648344019800e00640188081005a00642b4814b028a010470683b5146e2962016c6d3000e0064016864104b64d1a016c0430082067200cd0c9005a001c00c92bb07ba504200cd0c9005a1b4c00384ef15f623142eb83b50ade45a403b80190c7a09f44e9844508861974228804480331b4c00b801900a61aac143402d805a005400891db0bb24bac01a80d919e100b602686d300860ecc8ed805100020f242c88019005a072431e826480a31b4c02683b30b6901360288007033a013416d86d30092014c8ed801722f20a9c2778afb06120d240478265039204ac10d85ff1a0214f2047d1db002e1b4c003863d118901e665990a680ef00aca9d4063a68e3f2c00b40358da600d4000856f0c7a18dcabf8cb30031010e355861705fd00d60f985cd0b424762016c619054e0066369801703961912009c043078500365bd834d12b900060098001000a0032009c001000a004c2b890a08027398c7bf8f511d5614d400081d7276e0fa439a840f286e106486c933501c900360068377041600040eb8f7f1d5637d42378021065610ec21b8f81156e3dea006c00d06ee00042b8856b03ae082401692ff1efe3c2c79a8f5d0032141c2bc857d0a3e3d9c0098015176a4c9415c824b1e5a09ac1e6873f0479004e01680cd1b463cb40098f7280333dfc3b48eaa801b0ddc000857103ae3dfc75587690af2038c006820b08de53d401a8d64801b00b4385814d0092368a000c001001a3dfc7bd839b22d23d42006c00d003212cc00680010ae2428433c82790705006600680010aea075c003912d089219e413c84130706032c42684b527ba076c622400d800215c42ba856b03ae001c8508397089219e47a88f7f1d5616c457d802907360eb47bd804f109a4f7462280230af21d644a48669081e076a001c231173500062b890a1050202bc10480910aea34dc0018149029e01fc9068019001a0054000807b22ee01a200cd20d00fe053c0a485d30ae2428410485751a6e075c0068015000201ec03494ab0dd2501441392d30b621cd408890d9240a087472c85790a3249fc7f582db012e13ac65e8746801b01fc003801b241a05242e98571214215d42b582a5001a006412b824d01de110c28f91310166086413c809a803332ec132400d841215d469b85710ad63abc0838069011e0d842d88260800715c48508281015e081404885751a6e15ac0eb8007033a339c040801d054a0abc00c89a104ca018c0d5873521b20bac29783fd00f2000c034821707023f12001c5750ae202442b581d703561cd486c8d370a5e0ff45f087310f6a001c0c18281015e0814104828d0726353478d8f9306f63f147398ff5061a030c6ab85c7001a0ae4091837300ee265c1df800307e901e62ba857101220a04132856b03ae06ac39a90d91a6e14bc1fe8be10e721c3439887b5015e08144d08007055e060c1528209051a05cc18c83910a5e001c1c98f9706f639ec7ea80c325d2355c1ac80e7088e0b34164807885d70a0413280af040a26841578209012215d469b856b03ae001c8028e471d1240ac7f38f990a6a05cc6a280c1063216c4976802300ba086c41e8603077d05ce2ba8d370ae2075c0348d2f0432425420783b102e620c4267406380c63be200cc25701de006422184d10db20c2419481c880c702bc15782a50502081410485751a6e15ac4d082651cde353c2d88023043216140348e5922ee1ef42278d9f00c63b42140c091040f001c42640af812215d469b8571015e29b41408be1040e099a140c20704ce15d40578d3714da081c04885710ad60a0465785f122610a0619886d91a6e2074536952d2142001c99985f10a3e0864034804f0416132441340af8aea34dc2d8828103e602ba140c5b1040e15d469b8343015d081e2b890a1000e081a059c3db266502be04880b30b62))))) (q (q (q (ReplayFast.packedGroup 6 0x26cc8728d0f0eea1c1c4ff897d03cd03de12980f703cf555450740f793e201dc50b86c7000e236c002808901ee019414689ff079e0c0a07bc9ff04a603dc19680051eb503de00388db079e02241cf89f100ee285c3638253032200140f3805721664ae437f8efb0f4a512c07b41e784a60aa203bc00711b627c400289ff03ce0f141ee8a0f00ee185c30c8a1313ae0cbc123879f136501de00381e707ba283c1e2807704a627c412682b311b6022400281e5062a4dcc50c424d8db2094c32441e784a616da03bc25304ba55544ff828d1a46284c0f389f1049a1e04507832f000e236c1e78005139203dc03b87af00ae1d1419a8016849b094c14689ff03ce1b641264077800e236c1e283dd0faa01dc507425d84a60a34511870e84a70004128c00703ca01cc0028df4849b00141ae420b80b62202032c24d041600147b6916900c9082e1e281e704a213fc872820a84a30f1400383f90b420942126c001049909460f3881d04a109362db806580ca0c8c126406580ca09360f38005049a10ec314821520722c7a128d0e50071093600282150499093e330825083cf093c29c85a503cd093e2d28646849b40e442089b2848f022402f828f12fa4ae437f869122b108f60028f7c8457001c67442259a3e3d320fdc1fb002d08662c08b228423000410a41eb8ea60b620e8c00100e5040e2d094e681ab035408141798ba6023a065c00107e502d603a803881271a949544049800e13bc57d86db241648340b5819d055e0a8c2da8257017655ac4d08b5e804b001c91d8093009248ec01284eb19d1024e01293ab19de2bec7ed40658a9a099a024d28719d1009603292e30a76012423d81d7064639b47f18fe71d863fa40e8802507dd019606580498a9a012485085390b5a11ec9e680651e7d012601792e30a1a07ac02481790036300c1418093114602d47dd41ebab2631dc62140e3800a3db205dc537029d004e02480128107014c65640399e6a001401c8e0901764b8c7dc8fa1007238241cd808301963ed201cc20b1f423cd401c8fb700ae02ec75e8fb90eb63eb400080e280733ee42af8057017600e47d6946f1d7a008498887390f0640ec0f54039817600e41b281eba1423e8201ccfb900723c3c2af80571d7a40e498887390f06082c7d0932910c23e9cabc8faa807300e40f58fb8807308441b380391e6a028c7aa8ebc84233eac2a38fad04223cd47dc8523268a1fec39d83df1d7908461af83651f4e1d847d041eb8abe06d411281eb00ae084410c820b134d08961c8820b1f41086670480bb04163e841b183651f5a038c7db420b81764282104c00103f7045c8d241f3805229a2013c027004a4f8a063c4b3018d07963d984c50ef226ca0f0c5130a1a053a0edcc7b029d07468288532839f303c1e58942839b257c4b0895d12860d6c47841cb83a218d20e4c2e718b105be13b82ba806b05bc58d80351681071e7778e551dda3b043dd8ee4838320140d5cfc1168a129c59741a792ce31341ec8c8c82f34b8c28592fe82e707ec3f8414f800215da092d0710e9a33dc9394117824a1b3436d86d90b620004091800708f6045c019807f006207343368083025e10fc10b83d70bca1d2c6ba8993226a26b208bc5a3000211ec09286db0b621a8c091814f1c123cd47d6817301063e841b1811682e704942d885a30246000435186db029e3eb423d8aa125063e9c39e8e091e6a028c000800707420734484414f97be20a2092c00108f600040a78123024a14dc21d8724824b049412f414f824a098c000847b22d2048c29b80010e49049600085a3024a05340a78011002a55ac83b8016829f069c10b8252829b000423d4125800211ec00081230b4655bc092822b002e05e429c8ab0824b000409185a3228614dc12285db0062402a091c0191a75044623d841503d1041e10b899681df498485884710f2621445e78fa881cf021c056917124210396167888481c7006439240d985962772069c8f91dcd03361a98daf03b236c2061c07f0d5d02be003827080eb01d414680b3000e22b2045c0b3051a2f4203ac28d01662f44057828d00ea02cc962805480eb0a342d580af016654cca5e85b7078a4b14003812f018619f451a80870ea6174c49e807f140a15848059325011616d4155824524c2331c35e8213087e01d41e1847309e60d5c09287e1019a034c3e7898c81870a3405781c701e209741228a588167000414680c3015e02cc23d9169002e001c2e9807f044a0e8c805825d0a6e181c1228c050582006c90293250096498403a9124819b42344e0829f1609030e06c800108f60a348b480170aa2174c06180e3019a071c03f81e4819b186400080cd0a49038e061856f051a000423d9169002e32cc123851481b315bc000847b051a45a400b85d302d2030c5ea80cd1966173c1b440cd8c3215bc36985510b8a197417a40c38ade1b4c059828d000211ec8b480170aa2073c85a821903c2147a059c00108f60a348b4893d002d02be14685ab105102766548c908137001c40e8944812300042db408f811e024453e826f1512026c54d809114fa00140d481c081371b6400388f31512023c0488a7d133a001416383cf0efe2a4a048c1c101360a34048910915350246047809b051a02445358a89000a1b140c983d9255e0bec4ce87e702d601741508705015a) (ReplayFast.packedGroup 6 0xc7c24281a50952125c0d386cf0df213dc0b383dd211646020d4c6590729069e5968b0d121e0f54aad83dd121e2c344dd805d164a02241998cbf166a1c14a6e877315fe069c058808d0bea0ebcaa985af04f9069e164921715d906960d28a4b091e293c0c4889714a106960c4807114a106560c5808d28ae0f745244189890a0e9482b4179812a29220bbca4d018e293a0adcb41018e2cea0aac6190bfa0a9c95e40ab8f961c1c225816102aa02aa0a5c4ad28120b3c9174145a8e207f40f88dd682870adc01c413f95664ce2075d1b3008b24f403e8145029603ac0d2804480fb01f401880f1027e483415b8255127a4b1414540f181e204fe00c80d481e348348b4814b028a11ec0a8803104b60adc7f980f501d603c43e1814303ea28ac2aa83e3214a072207cc6d3267a16cc2f485f91965035607a809101aa050c09f8031056e185c07c914a828703e4930413f8296482a06ac007028a052c06a803b035e011206ac007028a052c0ca825b0f863a7c0a8803101f2001c80f8327241a0354371817718a2127462a411b9b8a37ec6f68df71b660e6c9d841158002170a062c3cb018903de0008d20805300a41f040b1831a02c2079c0071b0903b60028a2e819f0e4418d40c5892e0ea204dc5370761025e1a990f2807f20b401f408f980e1792032caaf02e61e2a031c007018a13942498485078a018c0328127093e126c0bc40658cb2168492686e106fe033c0a185b680c7139424985a1018a139c2748485078a018c1ec83d718aa129424e808f189604540d38065012e0cb440e828d000a303417c87710e2a1f1c8dc8bbb051a001403b86652346314c15681e4812f0f1424985a10782025c3438d0480cb0f1424981150b42019404d80ed023604fa076c3c509260454032809b0b4204fc08a806523360d2400b83710869026e2d080ed01e6310c08d83490d0d018e03184a107a62582031c0c509ca0edc2498485078a25bc24e8965013603dc07a8065022a056c031811a82b7168409fcd050781018e08a854f233601944a9800500c60f9a08dd2ff2336005a08ac5a105a60fdc9d186ab0d42322c34383450cba25e422040f789d2139c27283c509260edc062896f093a259404d8945000a0a3417c87710e2a254c2d08115034e046c07b890682370a341a78076822b1684a9593a281ef00140009523132a4e8c1f3409b8b420b9404d40c589ca03141dc80071311031600380c507a60f6407b8968818b031462780f7891a05e2062c3d70912001c4ad408d822a2d0c882800712262c7c08d80f7000e244c1ab8f6d160604545a180c514a646345a380f715a6001c4898357011a3b5c04389bf07ba3a4c59483150b360a3441487b904fd02360038913010e04545a1918d168e1b0c4df819105ee1dd4383813f078a0234588413f822a33b45a140f7822a2d0c0628a53231a26fc58f80070db206a423d8b111d26224c598956306323842062cb03026e04fc5a38b1f02b6031407b89be818b12b4361925f0189056e09f8b47163e001c58182cf0d86244c569811b236104fe58f8b03000e244c08a8b43027e056c5948089031212fc25a8b31167e11ac18c8b1083132c0c0ad8b29000e244c09f811516861b640c4915d15a647e437f87a52426225c59f41899622001c4898b0302b62ca40448191027e04545a189bf00e63a4c19980a716721c0487691690312422c10b889115e20c649008b31092e031c59f418996060644569835701ce37dc1c78dec82b7001c489813f022a2d0c36c83dd2aaa489456991f90e0243b427b81151686121425f920115e20df43d1413f800e244c08dc11516860f2c13c8b28822b04fc529811b15e2047c08a8b47059a1b0400381bd1225046e0038b1f042e26fc5698115168e1b0409f84e51552244c04383d71d2620fa08ac6cd027e294c4df811b1606056c598914515e21e8c32d88330c020454414821b1b190456364913901c2127c0c48114837b330458f415b82362c0c36486cd027e294c0c4815b023a180c4a08b3f0f4613c438e8af082371b340ad813f09ca046c55a8ce3051a26fc003891314a6062427687e50e2a0a8c571921f1621056e0038913078a0f4484b8b288237338c14689bf000e244c09f8a530312196488384b9163e2cc41eb811a827f04fc2e98b47000e48344898b03163e056c1ab81a900ea27720d4c2171dad056e09f85d3168e2c7c9068b0300ea2f5a09fc00712260f5c58f41158fca1f8c38a90ed022a056c09f411b893e45941a884ec81ef001c4898357168e2c0c5298005000e3a4c5888913059e0f54062871f0ca21c6c390875d0e0a478465f40c5842e2bc2045c6c1255d01de03b808b1422285a045c08b142a01dc00388db018a0abc15189b313ae14444ff40c599c601da045c0772842094203bc077142a27c400388db000a27fc0d4828d018a001c46d8077142a27fc1ec825313e200147e3808b19562862045c2cf0116023a062c0f7000e236c03b8a1513fe0f6412989f1000a285ca9788d51f8e0a3477d87ed00ca1ddc08d869328d206f48cd89c9222a031208dc9f1000a279c08d887f0ba6286207bc00711b601dc50a89ff07b227c400280f7142e4394a9740f7800e01dc12989f111b61b4c07b828d19461c3a07bca1513fe00140d4407784a6001c46d89f10322001403b8a1701ee)) (q (ReplayFast.packedGroup 6 0x2c4060800700021b6456682b703b605a427d809b17c20df442992f9104a020415c801d012e19e420d940522ee302c2978d570725025e2af8005012d0306024863d03c22bec24980c0816318f429b814f0a9602c440e404984ae18f429b956524b209e408280490155041612b863d0a6e559492c81e1043a31a40a7827901063fc4000916904b603f456682b7020a04344f440fd8c7a14dcab28001241a0adc5668109020a2962013c0271ca503260c580fc80631544018814e814f001c0ce81fa80631e8c287850d296e067c0188205014e0872018c17f0d1614343d1821d044e067ca5b850f02ea029c2de930d04ca00c4064884d0036090425c8146814f2ffc93c900b00623352031c6192231008e4d58113000e00042e98115004655942a88537033a074c8d9900a8047045408981e10b5e1b340008063013614dc011808304ae0c046bb4063822a05348b4811303c2174c3668001000e1e8c50f819f010601c41448d71043a339c518850904da501407d8063014e38c208ad1690ba6001c08a8ce9002d045608b85d30002001c16e41138b5e1b340008259024609f423d9119021745a400b40fd810e2282045c17b02be3bc203bcc4b00c7001c4b280fd0002018c09383cf2aaa31d2031c00712ca022c60f8077000a0b1c64380fd0002018c1488fcd1789018e00389650116307c03b8005058e321c02e80fd0002018caaa8c7501120c5409a8c888117001c4b280770316017407e8001000a022c64291090f0e55541468bc518ea487c1e791d72165022e003896500ee00141ec808b05e20de2045c00712ca0f6407e88d50116321c15a8c8880c70014642883b00c64da2080c62308b503f658b8c4b01fa018403b40fd800a1092028c38500a103ee35a80fb00c2017c46f40fb921601744db40db804618ec05d40d780d22c4c57a8b0f042e2a0c4ee40d585720b42068c999134a264a028c0510ebd033e0f0821c80a30b8c028409592c2283463886db012a527c5894095812a0ce48a48bc2818f31c414f936900c61df204ac3d718a901960038001012a033c05c80c700ca000423d90a4818f025406780b90b42031c0f080011eda001440e9169043a0adc45e82431341033e06384931eda00140f0838522d222f2063c6d3212e16e4249859d018345a41c28f6d117a001205cc0010ea60452055c0931039028604a8afb0142048c055821700024964ab2930d04c902ae000800700fa46ca04ac0ab24b2048c0008217012a0eec04c8c6712f602842d18eaf000e116405c80d7047102e649e8e9681570004050821f000e53bc0a680ab214a042c81a8ee71c6a3c8480990330a5600848b984bc81570534a7781232aca14e4413821700024c344bd80a101060a3413280d51b160e0443b40a184ae14dc2d18eaf02460004ab280fd212a05ac90582b6810726ac57d85d3000e361c8d98c9f03c21b3405085370f460e2c2ab821d20aa49640418264814f0e4471140a183c2076cab2865b24b2087204bc0a104ae000429b863d051a025c5f080a70176153c9ee40a785da14740538ea31cbe3ca47c88f571bda33ac78384fd06d6145c04686bf0cd61cc42bd83410249029e8ea8eb1022615f44d08ea6812f028412b809701a218f4000808d0236001c2ee828d01b6103c5fd8c310276029c0558837159902ae0ff8baf1485029e003920d1d2a264a050c007000214dc31e86690ba61b340508689243202ecab2952d0cb619642a7828904ae096c301847b0156029c058d105009102ae0288ce705c628c47c28f690bda29bc06740a7812e0344a8f8ea509fa3d8204bc30f111a33ac0ee811b012e030414993b10a5a3ac2050c5370c7a1b3433f81da80db344c036409f895a43a204ed2552511021614c8c3480df180c6534041930a01bc12740358082174c0208485006a41fc0d54035890a021436e8041010a121405c8034810b021425080070082027c01a8911014e02ac04e80b10142013400c8f6c816326f40638b010d8602c2063c0fb020206b459b40b196022c3c4de805d239502762fe86d3051a02740598d268157027c04284a1087e0214250809f161e029c00389110156021c5688161161e023458089bd00ba028445840ab96021b0c4888303137a013402e82170d66463a053c007013e05ca050c2170d65027e4378040810b010444980070082121401a812d193a24545a283d7160a2d1448a81930d9213cc3f3870513822c4c364819300ba029c0b0807523bd0106003809f031232e4242804114aa12540428a4e8083027c0c484ad092e01045a0409f831212ac52584ad166501060c48cb9090a0104042c6dd1486264c0429577013e0a440aa8a3e813f23a40c883c508be05dc47483dd148a3a541ce8a48810b117c0bb88e9018e023414f8a451d2a3784a3a819502f20faa020c189197244140c484ad19722c1448a818508be056c2558485138204e4020813d023e2bcc8cb830702ca422a020c9c1160a24540448b2b02ca01040aa808c80830214044829f0162183480a87710eea01049f8805d013e02843e380ab06aa4b0a0b2c7df02860f74abb413d82020b540c28165064a0cec3ba871b0f8e02c409e808d01ba17f40aa844115ca0f943084139830a179409c821718d20c1c56a823b15ca1f7c4574189890a06240d284a9034e211c0d48b2e834f) (q (ReplayFast.packedGroup 6 0xa34008803507ba463402880d3013e1b1c18180510322030c1468011006a0f748c680d3013e343c3ba8707001a02245008b0900b602a2069c2a701850336008800703ca31242108c5480a3463401a83dd01860144064c2a7013d0146003918d12c21b0c061828d002223640c682f90eda1d0c3b88813006a0f744aa895303361b6400686270192157c0f09169293601444ac84c101dd032600689050022457431a83351239031e00880a8816300440588a0100b62c22061c0c3001a0b94313811a81870b9400680070186053c01c409f85ca0034331809e81870034008800700e6031c04680c31415031e00c803481870a6c8ad409f8022001c046895f18e644dc2108c5e8133004441d809905ca003401a828d0cc6044c41c4099813201d404f40b381664d1a04fc0111075026600880070d92026407284e505ca0034078899b05362f5c076409992c2064400882e5001a2c4c1a582f90eea1c1c506809f01321b4c064856716fd027e0068b1303220b9400883c5141a0d2c02d887d05f205848e440998322004400682e50cc60be43ba87070ee21c545898a0d00b604640b080a4801b003407b831d18e6026417280cd0022001c4b081911a1e1dd43838091078a0004962953323f22dfc46380c71419003600092c52a66026400386c3013e003436c82ab118e281406194bd02564f040cd80d304aa495c114804f041d030e04883c5063a026417280cd000e0044478834d14b9003604c86c301220f1418e82e5019a001c00880c3042e20ec008800c8187026404883c5063a0b94066801101ae0b2c0618be481af02643618091078a0c7417280cd0002075c00882f31e8a3f94750876d0a460dac39990790aca140c2a185410ed20cf4061cbd717d5027e04c8091078a0c7417280cd000e004416791ff210e1dd4061895d013e3142061c09901220f1400092c52a660c7417280cd000e0aac4638595059e1b0c061895323622dc2061c01123fe1db43a18775030e0b3c0a5809f02ba088448e409981220f14000953301ee32dc04c8a7b000e250c6068111063a306c6748347042a083c0ce8bdb054a085c66486d90279026604c8cb7063a000404892c5078a030c09e4099800255540038cb7181a073c01a86d901ae2d8c4a1811105560a5404c8c148223062c4f7410f9eae19cc7ac4105954e2ab44ea40f1961e2bd48338971230d03a60038073000209c2071c49315f600d2034c00703a201a42db40d381ae0004a99820c80d3034c8b4800700d1034e88486d9007211ec00092c50b6a4d1c6178d371eb60332021c88118a500d60888035008616dc04880072a5a319c0f69395028a0b7201ac0d30b6e02cc01a8091000e05440788fae81a7010c06983170b6e024407180491eda01fc002847b18ce02440038075002e043c2a8804b19aa074a071c137008616dc04882671eda54b46338005028a038c23d810481c7010c06994e9062e3fec01a8ee9038e195c6a740438b6e038c09c8091000e3db40218049022e11ec074404398ce54b42db81270086051410e821903c1051646380a0808702442db80e30272049c10d945d0086340415b413999c6019690581a100c904d610c8d00824f099c071c207205e00d60718091006a034c1cd8eed012200d4069839b090a3db42db8091206e00d40f7814d1c71044600381d10b6d03ae36c856681d31d2c01e40d181a23fbc17040978366025c39b850705bd03660088961127209d447840d780024572066c6630002001c78c828d2892070c09a4099981e00440e7921322e202c204ac185032229ea040c54920120d940cc4069838a3bf2008c0070022338c03480110db6441446240698022441403485af00c901a607580d90022452415891050db616e41e28ad900d2020c88c804922d20364034801100e6033467580810132049404a81d92992379204acdc31bb202545be40998022078c0f791371d323a6c04ac6730129020643694c91d1e078c6e440698022441403480a10c8501a66718011828a020403480110141020604080690b46382c09340818022174c04c4011828a03640348123056e168c36c82ab04f245a4024815729de03ac93080d7002209146d5808081af0bf42338110813303640a2800500fe04e40aa828d00d2051c05084a10b6e22dc1e28afb1fe6026406b82db01d1049e0a2828d00d2168c06c85b7116e0aac1e287d3042e049a0aac0d908f5051e06c814712b9053e4a18905053623620a3cb0f0466305a0a2c0690246036408d413981b22c4c60d823312c1049e0e68233182e29ec5ed888b1835036609380690002512c09c828d056616dc0658a33042e0f14034800515f649640da813d01b231bc5df8c711412229c5f540d9828a03646b793e1174a0b2c5e140d997da0364639414593ca0364506413d982e2eac60c8d6f13dd04e609380690b460004155812700d200040488afb24b206fc09ac4cb0429049e50d800109f1025e3398096824b375c0928dfb223207646f14125828a3e2208fc0372095046e3318038822b001c77e40d39eda034c7fc8ee71eda4eac0f89030820b3db40f781d70e5a07b49ca8db90092446471d826904ee1fac5138dfc81fb19dc2ef40c19fbe1d4c00b40b1879648aa04dd0e91129025e297906a8093012412d82570c7a14dc0a7854b0a9e31e4ab281e101fa) (ReplayFast.packedGroup 6 0x17403586db241a044c038406b80de0d5c02e801100be158c23d8e4480a30174037806b220a0d5c05e808b0556404400880050206017c2b1805081170174119806b220a271405e855f0ea6022c02e823300d6441403783570062051435f935d24c200fa05ec05d046601ac88280bd00622dba05ec06b220a0174119809f066e18d4045806f06ae1afc9ae803f0c46043482080ce811701ac882805d00de0d5c1198b49052e050a035c05d00de01345cf8055241a338c23d89cd0fae2e84045828d1c321afc8a48b53024a183c07f8673284d01760358ad100de023402e86c501da064c02a920d13522b5451e887b0fca45244318abe80bb01ac56880ed00ba0f64008405d817a28f404280a900d62b440378011018e54cc561808d01da26a451a805d29064f8455f82cb297a2b02063c08501522b0c0358ad100de023407692b30fca204c38a855f114a2afc4d48a3527c2118416580c70b4e2b0205ec08501522b0c0358ad100de28d484340858022008e0118d2080d703b488282791592022436c8011029a001404285d3112e03c40738acf00d604f423540858022441413c8ac901da2b0c0c8806f011a1b1c054847b135228d402e94751c32031c16782cb147a2b040cd8893025602f42f08085157e52f47b282d72a6503c60118e0a81cf28f4521823101cd02a65828ad5046202a2072cae7158208c407240c7850a03c2037c01900dd027e04f822f138901be36980350ace425c008806f142204841168233018e0f1c002406f806a00440378004829b0f141e78567212e2b2203bca0d1626016c0624029873601da013c1f30052009a04cc5d90ade0064864952d0131052e2ec80ca828f416c00840c99c8641140088365200101be0a383c707aa09e40644007800e01ba045c007011500ee003803a8267001c099404d800e013207dc00701f5051e0038172828b001c1f8404b800e012a0a0c007127d019e0038066827b001c4614139800e084a097c007076d00fe003803e825b001c63b4127800e08d201ec0070079048e00381e4823b001c09740bd800e02f208dc0070f9904660038d868227001c0ce4111800e339a07bc007034503d6003891881e3001c48640ed800e23f2073c00711d10396003890081c3001c47540d9800e245a06bc0071255034e003891a819b001c49340c9800e2422063c0071241031600389608187001c48840b3800e2492058c00711a502b600389288153001c48a40a7800e24b204fc00711ad0276003894e8137001c4c740738b42114a027c007009d0096003807300020aac61593ee80170094005406380c61492016c6d3268e44448ae802c80ab55ec02a80490e2e382a02ac09b0ae500c669080550062026eabd910501050156690800108f6348402a804925f200042e980a6806301540188d21097e44b42e98007033a008c000847b02fe0f1400c8043056e07ea018cd210ba6001c6c3817f010633a400c8031002d026600081b901c501c6a9981ca80df50dc0f44055a82a382c03780550d163c1429b8d4b259e11ec392406f8d1650540248e0a80ab50540008e0a80a300dc726404380a2536c0068007006a010c028807307ba004457a894313de3034607811100b6022405687030dfe1d043a1805500de01c48b48dfb1bda0e440738def1b262d8a038c0070086014401a800d07ba303c57a894313de016c0448011022202b438187410dfe1d0c02a863500df0a340068af5002206d4111820116c6157c0b14055800e010c4a1803500a20f746078089002204440068af513de016c056870121da1bfc3e787a5181a01bc8c68c1b00aa305424a9213239a2d8c10b8bda80ab066c09684b700aa054c07a926880ab054c8ab833f00a901be4a18c0d14f601bc60d83110e3e30541838bda80df29ec36c806f1822180c08e87a3182a2f648e68bda80df03840628897182901468a4806f051a00340b6861901660142037c071241a010c4f7804300e2483400389430222305c0068af50022016c2e98c1b0d824efc609806f015a1c143f384f1031e2a049238c1080df004400389430222003457a805b00de3064043812316c501c68a4805080df3ae43f387050139014600380431286003457a801113de016c054804313de29ec60b80350e0a1f9c8fa8eb9183630640898d7c80870034008800705ca0264061828d00a2060c0218b0f12ba282402d80c70e0a1dcc17c82a708f9010e172800700a2060c061828d001a004401a83dd013e010c066806f0e0a1dcc68780c880df004405880a88087030c153809f006a0f7402880c3051a0034008800700862a3c1b7862a80870034061828d006a0f7404f8043112e0144008806f092e069c5038c5b041631b2021c011000e07940218c4880df030c172800d112e027c003805103060a34008806f01360b24a8f807113ca2f9c02d8be90e2501be36c87a30cb620cc037921706fa16d204fc03507ba1b64172800700a2060c061828d002223c44a98955013e0a9c4af8d0f0eea1dac3d680d3112e256c90991cd123a085c49c40d3892e12a44ad811d12ad027e47886d9002209a44b08991054e256c478801112c247fc3b887c711b2257c0a089571b6a12cc4ac8ec707ca1d4495f80d880a3003404c8051161e001c4ae8a0900b6232c061828d00220a9c6378d0f0eea1c1c05440518186)))) (q (q (ReplayFast.packedGroup 6 0x16dc2a8800103f64c3c23c80bb000d000e000801f022e000400f85a30072000c155803103be0704019807f09a20322001c0751b7d0006030800301220004005820f001a476c00a801327ca0aaa009c0910006476c006800101c6551402f80130009005600a80910006476c000800b041e017c8cd94fd076a05c416d40158006476c006800b00620004089801509a20aac0a58224802b024400191db001a002c00d828d003200c400080210196001407180410102004e1d680b6801708ac101802b00360004027812d1a0a20dc5da800b0056080c0968bb501be0244027800300024b1407184ef0026007409f84091341000e00180150422006e022823e802b00ec001400b8556066c26f8a048007000c00580150056006c0238bb50122013c867800d005600047ad9073259e0464290850d1cc60b9c09b8f3f043a0ae42ef8eaa802b000c01280150229009600580030002003401b8f5a8017000c00080af000600bc01b800d0002024400c8d370b6a1af427c80cb0056015c01892c5078a080c2ae80df009e01b40718dbf0016004c09b858716c204fc4d082b907ca5284290804b259e0094034840b208d00961468c4100ce00945de82a527ce2f4a034c6770cea413a025d44d1a7e1bc407e89f2806f433c048402f80024b14048801d8056433c8a5400380024b1400e8033041e000c8a582c50581000e048801d259e00049628403003200bc06580e3041e00cc6df804b08820f946828137051a41cc286800d1a6e13e40189533078a000c0eb919b264200dc1e18c9915560e1c3388c5d032e310439b807b004a1d9c10e80d527ad012e01990730a1610a402581490976189452c881502de075201bd0171c8607dc77a402f803a046400092c5001a4f2c107919b00a60b1452c401d8002007401740218226024400c8031000600046ae858317c608946f582ab08a604ec33b8abd025e2a1c4398aba803b000402f8091006e001400083ad076a007403f802105b612ec098817c804304dc20786f503ae17cc1078ed3017e0b0200ec03701220eb400c80cb04220a34002800d000213e4018800303ae36fc00e80691da61bb40d887350e92008410f8217046e276453b8465020d01a600095330062024400c80cb006e0eb4107919b258a13348de83f72b1900de04880190196038a017d545001900964c5809a804300040be4003800208f40008069006e3f9400085b7004a1d840018069001a476c967840f1932391477b8021012d00960008003001a0aa40008069006e16dc001800d0bde083a001c069001a018400085b7258a009407188cf00e61af41019259078a0a347be8005006e0eb4035802f062e015c09c914b06da1e643cb87190fce13cc0a091a3077a000c61c406b800a400c1cd804f208900960008f7d004a032a034c00120950186074821080bf416c0064055958a03ec70c404d803203e201fc53b02b100f607b950d0ff1008e31490390119007e011803f258a54cc02a828d00be01ac0308069003e00f40378a63140a0aac0268465002101be011803f00aa017c0308bc103d501a601f806117820154011805f03d618d2030c03f00de015401182b700bf4b1436d84532292167c0498a0504ae0924125853d00f1008e02f823f007e0124037806104ca08ec034821d28ba0b0c0088023220a1b6c90580f303024294146808d00fa020c1e290970235020e2af80351dc616bc3048e5880fb030c4de8d8115c1008e034803f009201bc10e801104ca517411d80310abe008c6bb805f01ce02a4035855f007e0a340269455024e2e7456b402380d600fc1468023045a08bc0a280a70d7e06dc139406b804601bc0468357045a0272034c06f03c10186805911880bf00fc037805ba41a01f402481e100b6087202ac05500bb483408c4055a2d200fc037953302320adca5e8388807f00fc028c0b5023100fe0288023007e08bc0088ce300de0234043805700d2505c026405199c6014406082d880a301bc011803f045e02341188ce300a2086c02a8ad7010a02a435f855f0022201c5fb405585de21ac349855101b50146011803f045e338c04280a901ca00141c680b501cd00fe671806f023a00e2011c06f007e017401180ad19c6034c14e8038804701bc01f805d004603348828051009207848b4821d00aa11ec675813d0266016ea2e82b680ab012488c83772015014636c95330c6a0aac03890690d4e52f40894023802200fc028802301ad0146037803f0022017402880ad0d8a13942b1828d1782452405880d30272018470c909f059602cc2d380f480a301bc01f80ad00221b1402e8563051a036430793c91032434c1ba80e1241a034c00283d3176d00fe02e806f00a200fc02a8ce322920a3400883d900be016c5d189cf29062d5202dc51108ca270a01fc05d007e0cdc31a805103261394119806f00b60a3400881e107f60f6410e8f6511d9016e02e803f0c6a0144272823300de00440f08bef07f500fe028805d00de1d4c0359119234a04248a4803f0abe064c11981f901460404476403f80ba08cc03591192292016c01f80b514b500fe0358a391c320174119806f2232452402d8031028a0d5c02882cd16ae51a401f888f1389016e028806f00d644648a483570d8a139402e8233051a020c0248277028a099406e893d013e296c02d89e080d7) (ReplayFast.packedGroup 4 0xc002800103c20adca968c670142298c10e4009804e000423f840901f601547238dd1012e3922003c003000a000436c908f02ce05a400381e1056e16642b3821c800f1b6484781670006001469d85b9026a281412593f4800b16dc0028073000a441407140058006001400c83c5000e00c400082b704d2010c82d8cd116a200241ee83b5075a02dc005811f10aa4c441b2873126123c6a005c0530ab6466c42d859305b64202004c001056e038ca7e80090db2095412188b503360fb4275907f01de06ea004cfa91f7d00160008005024637d2003c00100ba000c8ed804d056e00cc7e48119008a099412190730a1a001c602821c800f48342ec8129008a00c400082b7048a3fdc01f82648007000c00c86d31962000c00c810b0da600042b3802d0ade446403186190c8a173c53940038002014400485b7078a01440018001000e551402181050071001e00092c52a66005c00f81470c86231c832919b00a6100492390c3058a043452c803c800700040018007006644b48f88022800f02d40038017000600c4000811300b2002c26886d904f2082442094fd22ba416c03889b08017001c05a8059000600c4000800b001a338c41480d10c360e8c254808f1e8100360008ce321c9002e7978f3b1cd63cdc20f8028800f000c01c8075002e)) (q (ReplayFast.packedGroup 3 0xc0028049000e45a42d885af0032000400580a107ba44143ff94ef0036044415b926105f9002e00280070032000c02481e100020874005801b28ba35da005c005000e0064001804922d2078410e800102ae16c42d7803100361114132945d058639647a4805b13b5001e00380050002002c00891a50ea6003c83b88268017002c008c0eb001b000c05080048017001c0018001000a446413b80b9002206d401a8049051a00c4055882b0016524c63080c518362dfc36c91a1011202541cc80770149002e00891690b2e002c28e801123aa043a005ceb11d4219cc759400780060014032800b000e0264001400b800e) (q (ReplayFast.packedGroup 1 0x4414132801102261ef400082b724c20022008c0011dd60adc13d82f4801b003c005800522d2000c0248001001a007ca1b80fb1be9003e00d80028017) (ReplayFast.packedGroup 0 0x847b001e002c00280070b6216bc8b4801900060124018800d07ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32197 : (runProg 6 (evenMask 217) (s32197,get4 s32197 0) p32197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h118 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R (R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94) u118 118)
  have u70 := (R (R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94) u118 118)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u6 := (R u70 Z247 70)
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s32197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R (R Z7759 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z995,(R (R Z5013 u76 76) u100 100),Z995,Z995⟩,⟨Z2121,Z5691,Z2121,Z2121⟩,⟨(R u90 Z3009 90),Z6819,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u102 102),Z4444,(R (R u70 (R Z295 u69 69) 70) u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102)⟩,⟨Z1382,Z5142,Z1382,Z1382⟩,⟨Z2345,(R Z5796 u102 102),Z2345,Z2345⟩,⟨Z3215,(R (R Z7153 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z519 15),Z4772,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5264,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2510 49),(R Z6198 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3393,(R Z7307 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z758,Z4887,Z758,Z758⟩,⟨(R Z1918 u102 102),(R Z5474 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 (R u85 Z2739 85) 113),(R (R Z6654 u44 44) u108 108),(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,⟨Z3637,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R (R Z7798 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z1153 u21 21),(R Z5034 u76 76),(R Z1153 u21 21),(R Z1153 u21 21)⟩,⟨Z2155,(R Z5719 u102 102),Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z6842,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z360,(R Z4560 u100 100),Z360,Z360⟩,⟨Z1414,Z5166,Z1414,Z1414⟩,⟨Z2362,Z5824,Z2362,Z2362⟩,⟨(R u127 Z3248 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4805,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1736,(R Z5284 u102 102),Z1736,Z1736⟩,⟨Z2541,(R Z6372 u88 88),Z2541,Z2541⟩,⟨Z3455,(R (R Z7378 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z794 79),(R Z4916 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1978,Z5505,Z1978,Z1978⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3672,(R (R Z7647 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R (R (R Z7835 u44 44) u108 108) u118 118),(R u1 Z104 1)⟩,⟨(R Z1260 u26 26),Z5061,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2185 u108 108),Z5746,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3118 u108 108),Z6873,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u85 Z1490 85),Z5210,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2387,(R (R Z5935 u44 44) u108 108),Z2387,Z2387⟩,⟨(R u63 Z3267 63),(R (R Z7241 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,Z4848,Z694,Z694⟩,⟨Z1789,Z5306,Z1789,Z1789⟩,⟨(R u49 Z2595 49),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3510,(R (R Z7518 u88 88) u94 94),Z3510,Z3510⟩⟩,⟨⟨Z950,(R Z4936 u76 76),Z950,Z950⟩,⟨Z2028,(R Z5615 u100 100),Z2028,Z2028⟩,⟨(R u49 Z2920 49),Z6747,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3710,(R Z7689 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z161,Z4196,Z161,Z161⟩,⟨(R (R u90 Z1337 90) u94 94),Z5095,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2300,(R Z5767 u100 100),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z7089 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R Z4745 u76 76),Z472,Z472⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5243,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6015,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7268 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z4867 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1830,Z5453,Z1830,Z1830⟩,⟨Z2661,(R (R Z6582 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3595,(R Z7536 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z975,(R Z4990 u76 76),Z975,Z975⟩,⟨(R u120 Z2076 120),Z5659,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2977,Z6776,Z2977,Z2977⟩,⟨Z3758,(R (R (R Z7718 u44 44) u94 94) u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3847,Z7763,(R u1 Z9 1)⟩,⟨Z1016,(R (R Z5017 u76 76) u100 100),Z1016,Z1016⟩,⟨Z2133,Z5704,Z2133,Z2133⟩,⟨Z3018,(R (R Z6824 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4477 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,(R (R Z5148 u100 100) u102 102),Z1392,Z1392⟩,⟨Z2350,(R Z5801 u102 102),Z2350,Z2350⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R (R Z7165 u44 44) u108 108) u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4776,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5269 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7314 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z762 15),Z4894,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1925,(R Z5479 u102 102),Z1925,Z1925⟩,⟨Z2770,Z6659,Z2770,Z2770⟩,⟨Z3644,(R (R Z7564 u88 88) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R (R Z7809 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u85 Z1168 85),(R Z5040 u76 76),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2167,(R Z5724 u102 102),Z2167,Z2167⟩,⟨Z3086,Z6847,Z3086,Z3086⟩⟩,⟨⟨(R Z376 u6 6),(R Z4584 u100 100),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1425,Z5173,Z1425,Z1425⟩,⟨Z2366,Z5837,Z2366,Z2366⟩,⟨(R u127 Z3252 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4811,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5290,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2545 49),(R Z6408 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R Z7491 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4922 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z5594,Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R (R Z6688 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3683,(R Z7658 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4064 u76 76),(R (R Z7845 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u90 Z1267 90),Z5065,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2211 u44 44),(R (R Z5753 u100 100) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3122 u108 108),(R (R Z6877 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4688,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,Z5214,Z1503,Z1503⟩,⟨(R Z2396 u102 102),(R Z5974 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3274 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u70 Z706 70),Z4852,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1810,Z5432,Z1810,Z1810⟩,⟨(R u49 Z2610 49),Z6540,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,(R Z7522 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z961,(R (R Z4957 u76 76) u102 102),Z961,Z961⟩,⟨Z2032,(R Z5621 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2940 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3721,(R (R Z7695 u94 94) u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z173,Z4224,Z173,Z173⟩,⟨Z1341,Z5116,Z1341,Z1341⟩,⟨Z2318,(R Z5775 u100 100),Z2318,Z2318⟩,⟨Z3177,(R Z7094 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z485 u26 26),Z4751,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1620,(R Z5248 u100 100),Z1620,Z1620⟩,⟨Z2469,Z6130,Z2469,Z2469⟩,⟨Z3324,(R Z7274 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R Z4871 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1840 u44 44),Z5458,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2678 120),Z6591,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3604,(R Z7542 u88 88),Z3604,Z3604⟩⟩,⟨⟨Z979,(R Z4998 u76 76),Z979,Z979⟩,⟨Z2086,(R Z5667 u100 100),Z2086,Z2086⟩,⟨Z2994,(R Z6794 u88 88),Z2994,Z2994⟩,⟨Z3762,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,Z7772,(R u65 Z21 65)⟩,⟨(R Z1020 u82 82),(R (R Z5022 u76 76) u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2141,(R Z5710 u100 100),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z6829 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4524,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1400,(R Z5156 u100 100),Z1400,Z1400⟩,⟨Z2354,(R Z5807 u102 102),Z2354,Z2354⟩,⟨(R u63 Z3234 63),(R Z7178 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,Z4780,Z586,Z586⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5275 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6222 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R Z7343 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z766 15),Z4903,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,Z5486,Z1930,Z1930⟩,⟨(R Z2778 u22 22),Z6672,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3651,Z7591,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3886,(R (R Z7824 u44 44) u108 108),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1190,(R Z5047 u76 76),Z1190,Z1190⟩,⟨Z2171,Z5731,Z2171,Z2171⟩,⟨(R Z3095 u44 44),(R (R Z6858 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4604 u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u90 Z1433 90),Z5179,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2371,Z5853,Z2371,Z2371⟩,⟨(R u127 Z3256 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4829 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1771,Z5296,Z1771,Z1771⟩,⟨(R u49 Z2549 49),(R (R Z6431 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7505 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4927 u76 76) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2007,Z5601,Z2007,Z2007⟩,⟨(R u120 Z2902 120),Z6732,(R u120 Z2902 120),(R u120 Z2902 120)⟩,⟨Z3690,(R Z7671 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4096 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,Z5069,Z1280,Z1280⟩,⟨Z2230,(R (R Z5757 u100 100) u102 102),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4734 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5218,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2400 u102 102),Z5994,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3294 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4858,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1815 u100 100),Z5437,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3560,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3560,Z3560⟩⟩,⟨⟨(R Z966 u81 81),(R Z4965 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2039,Z5630,Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3735,(R Z7701 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4331 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1364,Z5125,Z1364,Z1364⟩,⟨Z2328,(R Z5785 u100 100),Z2328,Z2328⟩,⟨Z3194,Z7129,Z3194,Z3194⟩⟩,⟨⟨(R u90 Z502 90),(R Z4758 u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1627,Z5256,Z1627,Z1627⟩,⟨Z2478,(R (R Z6150 u44 44) u108 108),Z2478,Z2478⟩,⟨Z3341,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z747 79),Z4876,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1875,(R (R Z5464 u100 100) u102 102),Z1875,Z1875⟩,⟨(R u120 Z2686 120),(R (R Z6610 u44 44) u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3616,(R (R Z7550 u88 88) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z983,(R (R Z5003 u76 76) u102 102),Z983,Z983⟩,⟨Z2107,(R Z5673 u102 102),Z2107,Z2107⟩,⟨(R u90 Z3001 90),(R Z6799 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3774,Z7740,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R (R Z7788 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u86 (R u85 Z1053 85) 86),(R (R Z5028 u76 76) u102 102),(R u86 (R u85 Z1053 85) 86),(R u86 (R u85 Z1053 85) 86)⟩,⟨Z2145,(R Z5715 u100 100),Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4540,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,(R Z5160 u102 102),Z1404,Z1404⟩,⟨Z2358,(R Z5813 u102 102),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4801,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1723,(R Z5279 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2534 113),Z6255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,Z7355,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z787 79),(R Z4910 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1938,Z5493,Z1938,Z1938⟩,⟨(R u63 Z2823 63),(R (R Z6678 u44 44) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3660,(R (R (R Z7625 u44 44) u108 108) u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,Z7829,(R u1 Z91 1)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5053 u76 76),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2181,Z5739,Z2181,Z2181⟩,⟨Z3106,(R Z6867 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u70 Z394 70),Z4628,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1447,Z5188,Z1447,Z1447⟩,⟨Z2380,Z5865,Z2380,Z2380⟩,⟨(R u127 Z3261 127),(R Z7229 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z681,(R Z4839 u100 100),Z681,Z681⟩,⟨Z1785,Z5301,Z1785,Z1785⟩,⟨(R u113 Z2570 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z7509 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z940,(R Z4931 u76 76),Z940,Z940⟩,⟨Z2016,Z5607,Z2016,Z2016⟩,⟨(R u120 (R (R Z2909 u88 88) u118 118) 120),Z6741,(R u120 (R (R Z2909 u88 88) u118 118) 120),(R u120 (R (R Z2909 u88 88) u118 118) 120)⟩,⟨Z3701,(R (R (R Z7680 u44 44) u108 108) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z156,(R Z4156 u102 102),Z156,Z156⟩,⟨(R u90 Z1324 90),Z5090,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2238 u108 108),(R Z5762 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4741 u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5237 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6010 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7256 u82 82),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4862 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1822,(R Z5444 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2635 113),Z6559,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,(R Z7530 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z971,(R Z4983 u76 76),Z971,Z971⟩,⟨Z2048,Z5649,Z2048,Z2048⟩,⟨(R u113 Z2958 113),(R Z6763 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3742,(R (R Z7710 u94 94) u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z218 u6 6) u21 21),Z4348,(R (R Z218 u6 6) u21 21),(R (R Z218 u6 6) u21 21)⟩,⟨Z1370,Z5136,Z1370,Z1370⟩,⟨Z2339,(R Z5791 u102 102),Z2339,Z2339⟩,⟨Z3198,(R (R Z7140 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z507 u76 76),Z4766,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1631,Z5260,Z1631,Z1631⟩,⟨(R Z2502 u108 108),(R (R Z6180 u82 82) u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3357,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),Z4881,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z5468 u100 100),Z1893,Z1893⟩,⟨Z2700,(R Z6623 u118 118),Z2700,Z2700⟩,⟨Z3620,(R Z7556 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z987,(R Z5008 u76 76),Z987,Z987⟩,⟨Z2112,(R Z5678 u102 102),Z2112,Z2112⟩,⟨Z3005,(R Z6803 u88 88),Z3005,Z3005⟩,⟨Z3799,(R (R Z7749 u44 44) u108 108),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R (R Z7760 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z1004,(R (R Z5014 u76 76) u100 100),Z1004,Z1004⟩,⟨Z2125,Z5694,Z2125,Z2125⟩,⟨(R u90 Z3010 90),Z6820,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z300,Z4464,Z300,Z300⟩,⟨Z1388,Z5144,Z1388,Z1388⟩,⟨Z2347,(R Z5797 u102 102),Z2347,Z2347⟩,⟨(R Z3224 u118 118),(R (R Z7158 u44 44) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4773,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1657 u88 88),Z5266,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2514 49),(R Z6202 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3394,(R Z7308 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z759 15),Z4888,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z5475 u102 102),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7561 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z7799,(R u1 Z39 1)⟩,⟨Z1154,(R Z5035 u76 76),Z1154,Z1154⟩,⟨Z2156,(R Z5720 u102 102),Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z372,(R Z4568 u100 100),Z372,Z372⟩,⟨(R u90 Z1421 90),Z5168,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2363,Z5827,Z2363,Z2363⟩,⟨(R u127 Z3249 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4806,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1737,Z5286,Z1737,Z1737⟩,⟨(R u49 Z2542 49),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R (R Z7388 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z810 u76 76),(R Z4917 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1987,Z5508,Z1987,Z1987⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z3675,Z7648,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R (R Z7836 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u90 Z1262 90),Z5062,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2186 u108 108),Z5748,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3119,(R (R Z6874 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z415 1),Z4660,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1491 85),Z5211,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨Z2390,Z5958,Z2390,Z2390⟩,⟨(R u63 Z3268 63),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4849 u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1791,Z5308,Z1791,Z1791⟩,⟨(R u49 Z2596 49),(R Z6519 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,(R (R Z7519 u88 88) u94 94),Z3536,Z3536⟩⟩,⟨⟨Z951,(R Z4953 u76 76),Z951,Z951⟩,⟨Z2029,(R Z5616 u100 100),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6748 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3715,(R Z7690 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z162,Z4212,Z162,Z162⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5098,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2303,(R Z5768 u100 100),Z2303,Z2303⟩,⟨(R u127 Z3165 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4747 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5245,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6019,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7270 u82 82) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),(R Z4868 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1831,(R Z5454 u100 100),Z1831,Z1831⟩,⟨Z2667,(R (R Z6583 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3596,(R (R Z7537 u88 88) u118 118),Z3596,Z3596⟩⟩,⟨⟨Z976,(R Z4991 u76 76),Z976,Z976⟩,⟨(R (R Z2078 u100 100) u102 102),Z5661,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2989 u26 26),(R Z6777 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3759,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R Z7766 u118 118),(R u1 Z12 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5019 u76 76) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2134,Z5707,Z2134,Z2134⟩,⟨(R u63 Z3023 63),Z6826,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4488,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1393,(R Z5149 u100 100),Z1393,Z1393⟩,⟨Z2351,(R Z5802 u102 102),Z2351,Z2351⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7166 u44 44) u108 108),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4777,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5270 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z763 15),Z4896,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1926,(R Z5480 u102 102),Z1926,Z1926⟩,⟨(R (R Z2775 u22 22) u56 56),Z6660,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3645,(R (R Z7566 u88 88) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3883,(R (R (R Z7810 u44 44) u108 108) u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1180 u88 88),(R Z5041 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,Z5726,Z2168,Z2168⟩,⟨(R Z3092 u44 44),Z6849,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z377 u6 6),(R Z4588 u100 100),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1427,Z5174,Z1427,Z1427⟩,⟨Z2367,Z5839,Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4812,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1763 u102 102),Z5291,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2546 49),Z6410,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R Z7495 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4924 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2002,(R Z5598 u100 100),Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R Z6695 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3684,(R (R Z7662 u44 44) u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4072 u76 76),(R (R (R Z7846 u44 44) u108 108) u118 118),(R u65 Z126 65)⟩,⟨(R u90 Z1268 90),Z5066,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2212 u44 44),(R (R Z5754 u100 100) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3123 u108 108),Z6878,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4696,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,Z5215,Z1504,Z1504⟩,⟨Z2397,Z5978,Z2397,Z2397⟩,⟨(R u127 Z3291 127),(R Z7249 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4853,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1812 u100 100),(R Z5433 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),Z6546,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3550,(R Z7523 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z963,(R Z4959 u76 76),Z963,Z963⟩,⟨Z2034,(R Z5623 u102 102),Z2034,Z2034⟩,⟨(R u113 Z2943 113),(R Z6754 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,(R Z7697 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z179,Z4228,Z179,Z179⟩,⟨Z1343,(R Z5118 u102 102),Z1343,Z1343⟩,⟨Z2319,(R Z5779 u100 100),Z2319,Z2319⟩,⟨Z3186,(R (R Z7113 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u90 Z491 90),Z4753,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1621,(R Z5249 u102 102),Z1621,Z1621⟩,⟨(R Z2475 u44 44),Z6134,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3325,(R Z7275 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R Z4872 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1843 u44 44),Z5460,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2680 120),(R Z6594 u118 118),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3613,(R (R Z7544 u88 88) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z980,(R Z5000 u76 76),Z980,Z980⟩,⟨Z2087,(R Z5668 u100 100),Z2087,Z2087⟩,⟨(R u90 Z2995 90),(R (R Z6795 u88 88) u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3763,(R (R Z7728 u94 94) u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R (R Z7777 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z1021 u88 88),(R (R Z5023 u76 76) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2142,(R Z5711 u100 100),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z6830 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4528,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1401,(R Z5157 u102 102),Z1401,Z1401⟩,⟨Z2355,(R Z5809 u102 102),Z2355,Z2355⟩,⟨(R u63 Z3235 63),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4782,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R Z7345 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z767 15),(R Z4904 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1932,Z5488,Z1932,Z1932⟩,⟨(R (R Z2779 u22 22) u56 56),(R (R Z6674 u44 44) u108 108),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,⟨Z3652,(R (R Z7592 u44 44) u108 108),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3976 u76 76),(R (R (R Z7825 u44 44) u108 108) u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1199,(R Z5049 u76 76),Z1199,Z1199⟩,⟨Z2172,Z5734,Z2172,Z2172⟩,⟨(R Z3096 u44 44),Z6859,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4608 u102 102),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u90 Z1435 90),Z5183,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2375,Z5858,Z2375,Z2375⟩,⟨(R u127 Z3257 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4831,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1773,Z5297,Z1773,Z1773⟩,⟨(R u49 Z2550 49),(R (R Z6432 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R Z7506 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4928 u76 76) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2009,Z5602,Z2009,Z2009⟩,⟨(R u120 (R Z2906 u118 118) 120),(R Z6734 u88 88),(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩,⟨Z3691,(R (R Z7673 u44 44) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4116 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1287 u81 81),Z5071,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2235,(R (R Z5759 u100 100) u102 102),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z7043 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4736 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5220,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7253 u82 82),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4859 u100 100) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1817,Z5439,Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,(R Z7527 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R Z967 u81 81),(R Z4980 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2041,Z5642,Z2041,Z2041⟩,⟨(R u113 Z2953 113),(R Z6760 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3738,(R Z7704 u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4332 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1366,(R Z5128 u100 100),Z1366,Z1366⟩,⟨Z2329,(R Z5788 u100 100),Z2329,Z2329⟩,⟨Z3195,(R (R Z7132 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z503,(R Z4759 u102 102),Z503,Z503⟩,⟨Z1628,Z5257,Z1628,Z1628⟩,⟨(R Z2479 u44 44),(R (R Z6151 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,(R Z7279 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),Z4877,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1880,(R Z5465 u100 100),Z1880,Z1880⟩,⟨Z2688,(R (R Z6611 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3617,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z984,(R Z5004 u76 76),Z984,Z984⟩,⟨Z2108,(R Z5674 u102 102),Z2108,Z2108⟩,⟨Z3002,(R Z6800 u88 88),Z3002,Z3002⟩,⟨Z3793,Z7741,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3864,(R (R (R Z7789 u44 44) u108 108) u118 118),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u86 (R u85 Z1058 85) 86),(R Z5029 u76 76),(R u86 (R u85 Z1058 85) 86),(R u86 (R u85 Z1058 85) 86)⟩,⟨Z2146,(R Z5716 u100 100),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z349 u69 69),Z4548,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1411,(R Z5161 u102 102),Z1411,Z1411⟩,⟨Z2359,(R Z5816 u102 102),Z2359,Z2359⟩,⟨(R u63 Z3241 63),(R Z7187 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4802,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1733,(R Z5280 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2535 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R (R Z7357 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4911 u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1941,Z5495,Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R (R Z6679 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R Z7832 u118 118),(R u1 Z92 1)⟩,⟨Z1235,(R Z5056 u76 76),Z1235,Z1235⟩,⟨Z2182,Z5741,Z2182,Z2182⟩,⟨Z3108,Z6868,Z3108,Z3108⟩⟩,⟨⟨Z397,Z4636,Z397,Z397⟩,⟨Z1453,Z5189,Z1453,Z1453⟩,⟨Z2381,Z5871,Z2381,Z2381⟩,⟨(R u127 Z3263 127),(R Z7231 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,(R Z4840 u102 102),Z690,Z690⟩,⟨Z1786,Z5302,Z1786,Z1786⟩,⟨(R u113 Z2575 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R (R Z7510 u88 88) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z941,(R Z4932 u76 76),Z941,Z941⟩,⟨Z2024,(R (R Z5608 u100 100) u102 102),Z2024,Z2024⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6742,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩,⟨Z3703,(R (R Z7681 u44 44) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z158,Z4164,Z158,Z158⟩,⟨(R u90 Z1330 90),Z5091,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2240 u108 108),(R Z5763 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7049 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R (R Z4742 u76 76) u102 102),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5238 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6011 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4863 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1824,(R Z5445 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2636 113),(R Z6563 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z7532 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z972,(R Z4984 u76 76),Z972,Z972⟩,⟨(R Z2051 u56 56),(R Z5653 u100 100),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2961,Z6769,Z2961,Z2961⟩,⟨Z3746,(R (R (R Z7713 u44 44) u94 94) u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u86 (R u70 Z285 70) 86),Z4364,(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1371,(R Z5138 u100 100),Z1371,Z1371⟩,⟨Z2342,(R Z5792 u102 102),Z2342,Z2342⟩,⟨Z3200,(R (R Z7147 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z512,Z4767,Z512,Z512⟩,⟨(R (R Z1653 u88 88) u94 94),Z5261,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2503 u108 108),(R Z6184 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3359,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),Z4882,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,(R Z5469 u100 100),Z1894,Z1894⟩,⟨(R u49 Z2701 49),(R Z6624 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3632,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z988,(R Z5010 u76 76),Z988,Z988⟩,⟨Z2113,(R Z5679 u102 102),Z2113,Z2113⟩,⟨(R u90 Z3006 90),(R (R Z6804 u88 88) u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3800,(R Z7752 u118 118),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R (R (R Z7761 u44 44) u108 108) u118 118),(R u1 Z5 1)⟩,⟨Z1005,(R (R Z5015 u76 76) u100 100),Z1005,Z1005⟩,⟨Z2130,Z5698,Z2130,Z2130⟩,⟨(R u90 Z3011 90),Z6821,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z305 15),Z4472,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1389,Z5146,Z1389,Z1389⟩,⟨Z2348,(R Z5798 u102 102),Z2348,Z2348⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7163 u44 44) u108 108),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4774 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1659,Z5267,Z1659,Z1659⟩,⟨(R u49 Z2515 49),(R Z6204 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R (R Z7309 u88 88) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),Z4889,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z5476 u102 102),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R u113 (R u85 Z2744 85) 113),(R (R Z6656 u44 44) u108 108),(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,⟨Z3641,(R (R Z7562 u88 88) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R (R Z7803 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z1155 u21 21),(R Z5036 u76 76),(R Z1155 u21 21),(R Z1155 u21 21)⟩,⟨(R Z2157 u44 44),(R Z5721 u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3068,Z6844,Z3068,Z3068⟩⟩,⟨⟨(R Z374 u6 6),(R Z4572 u100 100),(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u90 Z1422 90),Z5170,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2364,Z5833,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4807,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5287,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R (R Z7389 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4919 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,(R Z5588 u100 100),Z1989,Z1989⟩,⟨(R u127 Z2846 127),(R (R Z6686 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3680,(R Z7650 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R (R Z7843 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u90 Z1264 90),(R Z5063 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2188 u108 108),Z5749,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z6875 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4668,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u85 Z1493 85),(R Z5212 u100 100),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2393,Z5959,Z2393,Z2393⟩,⟨(R u63 Z3270 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4850 u102 102),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1808,Z5309,Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6535,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R (R (R Z7520 u88 88) u94 94) u118 118),Z3543,Z3543⟩⟩,⟨⟨Z952,(R Z4955 u76 76),Z952,Z952⟩,⟨Z2030,(R Z5618 u102 102),Z2030,Z2030⟩,⟨(R u49 Z2930 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3716,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,(R Z4216 u100 100),Z164,Z164⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5100,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2304,(R Z5770 u100 100),Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R Z7091 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4749 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1606,Z5246,Z1606,Z1606⟩,⟨Z2454,(R Z6022 u118 118),Z2454,Z2454⟩,⟨Z3322,(R Z7272 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z741 15),(R Z4869 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1834,(R Z5455 u102 102),Z1834,Z1834⟩,⟨(R Z2670 u56 56),(R (R Z6584 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3601,(R Z7539 u88 88),Z3601,Z3601⟩⟩,⟨⟨Z977,(R (R Z4992 u76 76) u100 100),Z977,Z977⟩,⟨Z2083,(R (R Z5663 u100 100) u102 102),Z2083,Z2083⟩,⟨(R Z2990 u26 26),Z6778,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3760,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R Z7768 u118 118),(R u1 Z18 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5020 u76 76) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2135,(R (R Z5708 u100 100) u102 102),Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z6827 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4516 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R Z5153 u100 100),Z1394,Z1394⟩,⟨Z2352,(R Z5803 u102 102),Z2352,Z2352⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7168 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4778,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5272 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z7316 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z764 15),Z4897,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1927,Z5481,Z1927,Z1927⟩,⟨(R (R Z2776 u22 22) u56 56),(R Z6668 u118 118),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,⟨Z3647,(R (R Z7573 u44 44) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R (R Z7818 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1187,(R Z5043 u76 76),Z1187,Z1187⟩,⟨Z2169,Z5728,Z2169,Z2169⟩,⟨Z3093,(R (R Z6851 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z378,(R Z4592 u102 102),Z378,Z378⟩,⟨Z1429,Z5176,Z1429,Z1429⟩,⟨Z2368,Z5843,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4827,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z5293,Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6420,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4925 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2004,(R Z5599 u102 102),Z2004,Z2004⟩,⟨(R u127 Z2852 127),Z6700,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3686,(R (R Z7668 u44 44) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4080 u76 76),(R (R Z7847 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u90 Z1271 90),Z5067,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2214 u44 44),(R (R Z5755 u100 100) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R Z6881 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4719,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,Z5216,Z1510,Z1510⟩,⟨(R Z2398 u102 102),Z5990,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7250 u82 82),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨Z710,Z4855,Z710,Z710⟩,⟨(R Z1813 u100 100),(R Z5434 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R (R Z6549 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,(R Z7524 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R Z964 u81 81),(R Z4962 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2035,(R Z5624 u102 102),Z2035,Z2035⟩,⟨(R u113 Z2946 113),(R Z6756 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3724,(R Z7698 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4232,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1355,Z5119,Z1355,Z1355⟩,⟨Z2326,(R Z5781 u100 100),Z2326,Z2326⟩,⟨Z3187,(R (R (R Z7123 u44 44) u94 94) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z492,Z4756,Z492,Z492⟩,⟨Z1623,Z5253,Z1623,Z1623⟩,⟨(R Z2476 u44 44),Z6139,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3326,(R (R Z7276 u82 82) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),(R Z4874 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1844 u44 44),Z5462,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2682,Z6607,Z2682,Z2682⟩,⟨Z3614,(R (R (R Z7547 u44 44) u88 88) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z981,(R Z5001 u76 76),Z981,Z981⟩,⟨Z2104,(R Z5670 u100 100),Z2104,Z2104⟩,⟨Z2997,(R Z6796 u88 88),Z2997,Z2997⟩,⟨Z3764,(R (R Z7736 u44 44) u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R (R Z7782 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5025 u76 76) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2143,(R Z5712 u100 100),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z6831 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4532,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1402,(R Z5158 u102 102),Z1402,Z1402⟩,⟨Z2356,(R Z5810 u102 102),Z2356,Z2356⟩,⟨(R u63 Z3237 63),(R Z7184 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4783,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5277 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6230 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R (R Z7351 u94 94) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z768 15),(R Z4908 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1935,Z5490,Z1935,Z1935⟩,⟨Z2806,(R (R Z6675 u44 44) u108 108),Z2806,Z2806⟩,⟨Z3654,(R (R Z7600 u44 44) u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3980,(R (R Z7826 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5050 u76 76),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2179,Z5736,Z2179,Z2179⟩,⟨(R Z3097 u44 44),(R (R Z6864 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4619 u102 102),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1438,Z5185,Z1438,Z1438⟩,⟨Z2377,Z5859,Z2377,Z2377⟩,⟨(R u127 Z3259 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z669 u69 69),Z4836,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1774,Z5298,Z1774,Z1774⟩,⟨(R u49 Z2551 49),(R Z6444 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z917,(R Z4929 u76 76),Z917,Z917⟩,⟨Z2010,Z5604,Z2010,Z2010⟩,⟨(R u120 (R (R Z2907 u88 88) u118 118) 120),(R Z6737 u94 94),(R u120 (R (R Z2907 u88 88) u118 118) 120),(R u120 (R (R Z2907 u88 88) u118 118) 120)⟩,⟨Z3697,(R (R Z7678 u44 44) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,Z4148,Z139,Z139⟩,⟨(R u90 Z1317 90),Z5072,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2236 u108 108),(R (R Z5760 u100 100) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7046 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4738 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5221,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7254 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4860 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1819,Z5441,Z1819,Z1819⟩,⟨(R u113 Z2633 113),Z6555,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,(R Z7528 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z4981 u76 76) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2043,Z5643,Z2043,Z2043⟩,⟨(R u113 Z2955 113),(R Z6761 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3739,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4340,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1367,(R Z5129 u102 102),Z1367,Z1367⟩,⟨Z2330,(R Z5789 u102 102),Z2330,Z2330⟩,⟨Z3196,Z7133,Z3196,Z3196⟩⟩,⟨⟨(R u90 Z504 90),Z4761,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1629,(R Z5258 u100 100),Z1629,Z1629⟩,⟨Z2495,(R (R Z6152 u44 44) u108 108),Z2495,Z2495⟩,⟨Z3353,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z749 79),Z4878,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1891,(R Z5466 u100 100),Z1891,Z1891⟩,⟨(R u120 Z2691 120),(R (R Z6612 u44 44) u108 108),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3618,(R Z7553 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z985,(R Z5005 u76 76),Z985,Z985⟩,⟨Z2109,(R Z5675 u102 102),Z2109,Z2109⟩,⟨Z3003,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3003,Z3003⟩,⟨Z3794,(R (R Z7743 u44 44) u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,(R (R Z7790 u44 44) u108 108),Z35⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z5030 u76 76),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z2153,(R Z5717 u102 102),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6838 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,Z4552,Z353,Z353⟩,⟨Z1412,(R Z5163 u102 102),Z1412,Z1412⟩,⟨Z2360,Z5817,Z2360,Z2360⟩,⟨(R u63 Z3242 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R Z4803 u100 100),Z618,Z618⟩,⟨Z1734,(R Z5281 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2537 113),(R (R Z6275 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R Z7365 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4912 u76 76) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1946 u6 6),Z5497,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z6680 u44 44) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3665,(R Z7639 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u100 100),(R (R Z7833 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z1257 u26 26),Z5058,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2183 u108 108),Z5742,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3112,(R (R Z6869 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R Z404 u88 88),Z4644,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1470,Z5192,Z1470,Z1470⟩,⟨Z2384,(R Z5886 u82 82),Z2384,Z2384⟩,⟨Z3264,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R Z692 u6 6),Z4842,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1787,Z5303,Z1787,Z1787⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6495 u94 94),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3498,(R (R Z7512 u88 88) u94 94),Z3498,Z3498⟩⟩,⟨⟨Z948,(R Z4933 u76 76),Z948,Z948⟩,⟨Z2025,(R Z5611 u100 100),Z2025,Z2025⟩,⟨(R u120 (R (R Z2911 u88 88) u118 118) 120),(R (R Z6743 u44 44) u108 108),(R u120 (R (R Z2911 u88 88) u118 118) 120),(R u120 (R (R Z2911 u88 88) u118 118) 120)⟩,⟨Z3704,(R Z7683 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z159,Z4175,Z159,Z159⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5092 u100 100),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2241,(R Z5764 u100 100),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z7054 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z4743 u76 76),Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5239,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6012 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7265 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4864 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1825,Z5447,Z1825,Z1825⟩,⟨Z2645,(R Z6564 u118 118),Z2645,Z2645⟩,⟨Z3589,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z973,(R Z4987 u76 76),Z973,Z973⟩,⟨(R u120 Z2064 120),(R Z5654 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2965,(R (R Z6774 u44 44) u108 108),Z2965,Z2965⟩,⟨Z3747,(R Z7714 u94 94),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u86 (R u70 Z287 70) 86),Z4428,(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1375,(R Z5139 u102 102),Z1375,Z1375⟩,⟨Z2343,(R Z5794 u102 102),Z2343,Z2343⟩,⟨Z3201,Z7148,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z513 15),Z4769,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5262,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2504,(R (R Z6190 u82 82) u94 94),Z2504,Z2504⟩,⟨Z3370,(R (R Z7288 u82 82) u118 118),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z754 79),Z4883,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R Z5471 u100 100),Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R (R Z6635 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z989,(R Z5011 u76 76),Z989,Z989⟩,⟨Z2115,Z5685,Z2115,Z2115⟩,⟨(R u90 Z3007 90),Z6811,(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨Z3810,Z7753,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3842,(R (R Z7762 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z1006,(R (R Z5016 u76 76) u100 100),Z1006,Z1006⟩,⟨Z2131,Z5703,Z2131,Z2131⟩,⟨Z3012,Z6822,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z308 15),(R Z4476 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,Z5147,Z1390,Z1390⟩,⟨Z2349,(R Z5800 u102 102),Z2349,Z2349⟩,⟨(R Z3226 u94 94),(R (R Z7164 u44 44) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4775 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5268 u100 100) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6212 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R Z7310 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z761 15),Z4890,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5477 u102 102),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u113 (R u85 Z2745 85) 113),Z6658,(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,⟨Z3642,(R Z7563 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R (R Z7808 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u85 Z1167 85),(R Z5038 u76 76),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R Z2159 u44 44),(R Z5723 u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,(R Z6846 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z375 u6 6),(R Z4576 u100 100),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u90 Z1424 90),Z5171,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2365,Z5834,Z2365,Z2365⟩,⟨(R u127 Z3251 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4809,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5288,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R (R (R Z7390 u44 44) u108 108) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1999,(R Z5589 u102 102),Z1999,Z1999⟩,⟨(R u127 Z2847 127),(R (R Z6687 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3682,(R (R Z7655 u44 44) u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4052 u76 76),(R (R (R Z7844 u44 44) u108 108) u118 118),(R u65 Z117 65)⟩,⟨(R u90 Z1265 90),(R Z5064 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨(R Z3121 u108 108),(R (R (R Z6876 u44 44) u108 108) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4672,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1496 u94 94),(R Z5213 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2395 u102 102),(R Z5962 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3271 63),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z704,Z4851,Z704,Z704⟩,⟨Z1809,Z5312,Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6539,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,(R (R Z7521 u88 88) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z960,(R (R Z4956 u76 76) u100 100),Z960,Z960⟩,⟨Z2031,(R Z5620 u102 102),Z2031,Z2031⟩,⟨(R u49 Z2932 49),(R Z6752 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3719,(R Z7693 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z165,(R Z4220 u102 102),Z165,Z165⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5101,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2316,(R Z5774 u100 100),Z2316,Z2316⟩,⟨Z3175,(R Z7092 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),(R Z4750 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1617,Z5247,Z1617,Z1617⟩,⟨Z2468,(R Z6102 u82 82),Z2468,Z2468⟩,⟨Z3323,(R (R (R Z7273 u44 44) u82 82) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z742 79),(R Z4870 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1837,Z5457,Z1837,Z1837⟩,⟨(R Z2673 u56 56),Z6586,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3602,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3602,Z3602⟩⟩,⟨⟨Z978,(R (R Z4993 u76 76) u102 102),Z978,Z978⟩,⟨Z2084,(R Z5665 u100 100),Z2084,Z2084⟩,⟨Z2992,(R Z6793 u88 88),Z2992,Z2992⟩,⟨Z3761,(R (R (R (R Z7725 u44 44) u94 94) u108 108) u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R Z7771 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5021 u76 76) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2136,(R Z5709 u100 100),Z2136,Z2136⟩,⟨(R u63 Z3025 63),Z6828,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4520 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1399,(R Z5155 u100 100),Z1399,Z1399⟩,⟨Z2353,(R Z5805 u102 102),Z2353,Z2353⟩,⟨(R u63 Z3233 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,Z4779,Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5273 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6218 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R (R Z7338 u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z765 15),Z4900,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1929,Z5482,Z1929,Z1929⟩,⟨(R (R Z2777 u22 22) u56 56),Z6670,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,⟨Z3649,Z7590,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R (R Z7823 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1188,(R Z5045 u76 76),Z1188,Z1188⟩,⟨Z2170,Z5730,Z2170,Z2170⟩,⟨(R Z3094 u44 44),Z6852,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z379 u6 6),(R Z4596 u102 102),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u90 Z1431 90),Z5177,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2369,Z5849,Z2369,Z2369⟩,⟨(R u127 Z3255 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4828 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,Z5294,Z1770,Z1770⟩,⟨(R u49 Z2548 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z7502 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z887 u22 22),(R Z4926 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2006,Z5600,Z2006,Z2006⟩,⟨(R u120 Z2891 120),(R Z6731 u82 82),(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨Z3688,Z7669,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4084 u76 76) u100 100),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u65 Z128 65)⟩,⟨Z1277,Z5068,Z1277,Z1277⟩,⟨Z2229,(R (R Z5756 u100 100) u102 102),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z7037 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1516,Z5217,Z1516,Z1516⟩,⟨(R Z2399 u102 102),Z5991,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3293 127),(R Z7251 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4857,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1814 u100 100),Z5436,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3555,(R Z7525 u88 88),Z3555,Z3555⟩⟩,⟨⟨(R Z965 u81 81),(R Z4964 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2037,Z5628,Z2037,Z2037⟩,⟨(R u113 Z2947 113),(R Z6757 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3733,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4328,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1363,Z5123,Z1363,Z1363⟩,⟨Z2327,(R Z5784 u100 100),Z2327,Z2327⟩,⟨Z3188,(R Z7124 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z495 90),Z4757,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1624,Z5254,Z1624,Z1624⟩,⟨(R Z2477 u44 44),Z6147,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,(R Z7277 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),(R Z4875 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,Z5463,Z1873,Z1873⟩,⟨(R u120 Z2684 120),Z6608,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3615,(R Z7549 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z982,(R (R Z5002 u76 76) u100 100),Z982,Z982⟩,⟨Z2105,(R Z5671 u100 100),Z2105,Z2105⟩,⟨(R u90 Z2998 90),(R Z6798 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3765,Z7737,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R (R Z7787 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u86 (R u85 Z1051 85) 86),(R (R Z5027 u76 76) u102 102),(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,⟨Z2144,(R Z5713 u100 100),Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R Z6832 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4536,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,(R Z5159 u102 102),Z1403,Z1403⟩,⟨Z2357,(R Z5812 u102 102),Z2357,Z2357⟩,⟨(R u63 Z3238 63),(R Z7185 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4800,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1712,(R Z5278 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R Z6232 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R Z7352 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z786 79),(R Z4909 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1936,Z5492,Z1936,Z1936⟩,⟨(R u63 Z2820 63),(R (R Z6676 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3656,(R (R Z7607 u44 44) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z3984,(R Z7828 u118 118),Z88⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5052 u76 76),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2180,Z5737,Z2180,Z2180⟩,⟨Z3099,Z6866,Z3099,Z3099⟩⟩,⟨⟨(R u70 Z392 70),Z4624,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1445 u76 76),Z5186,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2378,Z5864,Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R Z7228 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,Z4838,Z671,Z671⟩,⟨Z1783,Z5299,Z1783,Z1783⟩,⟨(R u113 Z2569 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R Z7508 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z922,(R Z4930 u76 76),Z922,Z922⟩,⟨Z2015,Z5606,Z2015,Z2015⟩,⟨(R u120 (R (R Z2908 u88 88) u118 118) 120),Z6738,(R u120 (R (R Z2908 u88 88) u118 118) 120),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩,⟨Z3699,(R (R Z7679 u44 44) u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z141,(R Z4152 u100 100),Z141,Z141⟩,⟨(R u90 Z1318 90),Z5089,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2237 u108 108),(R Z5761 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7047 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4740 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5236,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4861 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,Z5443,Z1821,Z1821⟩,⟨(R u113 Z2634 113),Z6558,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R (R Z7529 u88 88) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z970,(R (R Z4982 u76 76) u102 102),Z970,Z970⟩,⟨Z2045,Z5648,Z2045,Z2045⟩,⟨(R u113 Z2956 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3741,(R Z7708 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4344,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1369,Z5134,Z1369,Z1369⟩,⟨Z2338,(R Z5790 u102 102),Z2338,Z2338⟩,⟨Z3197,(R Z7135 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z505 90),Z4764,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1630,(R Z5259 u102 102),Z1630,Z1630⟩,⟨(R Z2501 u108 108),(R (R Z6178 u82 82) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3355,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z750 79),Z4879,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,(R Z5467 u100 100),Z1892,Z1892⟩,⟨(R Z2697 u100 100),Z6615,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3619,(R (R Z7555 u88 88) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z986,(R Z5006 u76 76),Z986,Z986⟩,⟨Z2110,(R Z5676 u102 102),Z2110,Z2110⟩,⟨(R u90 Z3004 90),(R Z6802 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3795,Z7744,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,Z7791,(R u1 Z37 1)⟩,⟨Z1129,(R Z5032 u76 76),Z1129,Z1129⟩,⟨Z2154,(R Z5718 u102 102),Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6840,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z359,(R (R Z4556 u100 100) u102 102),Z359,Z359⟩,⟨Z1413,(R Z5164 u102 102),Z1413,Z1413⟩,⟨Z2361,Z5822,Z2361,Z2361⟩,⟨(R u63 Z3247 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4804 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1735,(R Z5283 u102 102),Z1735,Z1735⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6276 u44 44) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3454,(R (R Z7372 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z793 79),(R Z4914 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,Z5504,Z1977,Z1977⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3671,Z7645,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4020,(R (R Z7834 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R Z1259 u26 26),Z5060,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2184 u108 108),Z5743,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3115,Z6870,Z3115,Z3115⟩⟩,⟨⟨Z406,Z4652,Z406,Z406⟩,⟨(R Z1471 u21 21),Z5209,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨Z2386,(R Z5898 u88 88),Z2386,Z2386⟩,⟨(R u63 Z3265 63),(R Z7235 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z693 u6 6),Z4847,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨Z2594,(R Z6512 u94 94),Z2594,Z2594⟩,⟨Z3500,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z949,(R Z4935 u76 76),Z949,Z949⟩,⟨Z2027,(R Z5613 u100 100),Z2027,Z2027⟩,⟨Z2912,Z6744,Z2912,Z2912⟩,⟨Z3706,(R Z7688 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z160,Z4176,Z160,Z160⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5093 u102 102),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2295,(R Z5766 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z7085 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z463,(R Z4744 u76 76),Z463,Z463⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5240,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6014,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R Z4866 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1828,Z5452,Z1828,Z1828⟩,⟨Z2647,Z6570,Z2647,Z2647⟩,⟨Z3591,(R Z7535 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z974,(R Z4989 u76 76),Z974,Z974⟩,⟨(R u120 Z2066 120),Z5655,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2976,Z6775,Z2976,Z2976⟩,⟨Z3756,(R (R Z7716 u94 94) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u86 (R u70 Z290 70) 86),(R Z4432 u100 100),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1376,Z5140,Z1376,Z1376⟩,⟨Z2344,(R Z5795 u102 102),Z2344,Z2344⟩,⟨Z3209,(R Z7150 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),Z4771,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1655 u94 94),Z5263,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2505 u108 108),(R Z6194 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3392,(R (R Z7290 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z4885,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z5472 u100 100),Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),Z3635,Z3635⟩⟩,⟨⟨Z990,(R (R (R Z5012 u76 76) u100 100) u102 102),Z990,Z990⟩,⟨Z2116,Z5689,Z2116,Z2116⟩,⟨Z3008,(R (R Z6813 u44 44) u108 108),Z3008,Z3008⟩,⟨Z3813,(R (R Z7754 u44 44) u108 108),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32197 ok32197)
