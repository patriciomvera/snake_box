import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s26721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658325008) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 6862945485923151052828) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618214931) (lf 122605479125012) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 6567806592340562624548) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 981891932693938220) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 1116985074618105896) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106603593) (lf 1044957720505810986) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599027) (lf 8560226090190170095654) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 113262784528460) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 900814488574951468) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 6272631652368769122316) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 891816086218522684) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 837764092583575568) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1080981565829988404) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 6125057704176870785044) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 1597575) (lf 15033720848) (lf 1597575) (lf 1597575)) (node (lf 12684992683) (lf 123155771719708) (lf 12684992683) (lf 12684992683)) (node (lf 8929188018558074372242) (lf 1044957718492545036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 6936804524210208047140) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 774704907278172292) (lf 954870335063883822) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796967) (lf 8855337967672552390696) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 122607895248952) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025498824769596) (lf 9002902914162754109482) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698127515) (lf 1135020368882270286) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 9150539918246993887276) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 6567806579146423091212) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 8560226107782356140102) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120685952419553314) (lf 927837185984806928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5167996941) (lf 1135030263882940474) (lf 5167996941) (lf 5167996941)) (node (lf 16846250187) (lf 6567806583544469602324) (lf 16846250187) (lf 16846250187)) (lf 3227987))) (node (node (node (lf 1351813) (lf 927848736091652124) (lf 1351813) (lf 1351813)) (node (lf 130853629149326) (lf 6420241649148895789096) (lf 130853629149326) (lf 130853629149326)) (node (lf 51133264076821) (lf 1004393987374891044) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 891802892078989348) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 117660831105076) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 1008926174573445160) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 1004423676470984774) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 8560136024794692288562) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 131956429054064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1459212463857270788) (lf 8855337970971087274030) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16443547813) (lf 7305757406889440149516) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 990906273405534288) (lf 3211559) (lf 3211559))) (node (node (lf 2751782949) (lf 954863182198259728) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 9150666034429723279432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 7674692292762348781588) (lf 7584210991) (lf 7584210991)) (lf 3211625))) (node (node (node (lf 1384581) (lf 123156577935400) (lf 1384581) (lf 1384581)) (node (lf 92487031301390908245950482) (lf 6862972514117985091624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184283796) (lf 1004406082137194534) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905775456441) (lf 1044925280483475492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981046450943836164) (lf 954870335869190202) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 1008901985585709100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 1099000918718709842) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050849) (lf 9002857885863061717048) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269911) (lf 783718697226534928) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 116553870311476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 909804096448970764) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 128105521160357) (lf 963883575726948368) (lf 128105521160357) (lf 128105521160357)) (node (lf 101553901283135817486237712) (lf 138553498501196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074449) (lf 1044916484390453268) (lf 132507192074449) (lf 132507192074449)) (lf 3506553)))) (node (node (node (node (lf 90119) (lf 10939170832) (lf 90119) (lf 90119)) (node (lf 4094009387) (lf 8855193845887406506012) (lf 4094009387) (lf 4094009387)) (node (lf 12470512453668838203410) (lf 1004392886252634124) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 66528306159669) (lf 765702102512386084) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 42333143965709) (lf 1080958479508570156) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524332597) (lf 1008906383363850280) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549287205854937160) (lf 1004413779524010034) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16846315739) (lf 990883183661350950) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 119859854393420) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810925) (lf 9150485875051465343020) (lf 68723570810925) (lf 68723570810925)) (node (lf 13060808272824844976162) (lf 7453223273088327909388) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3293453) (lf 936852082492309564) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 954857684640038928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979623499) (lf 1117024657037197364) (lf 58829979623499) (lf 58829979623499)) (node (lf 9150666052579047833768) (lf 6936714443421567451156) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375433))) (node (node (node (lf 1335443) (lf 136350381572112) (lf 1335443) (lf 1335443)) (node (lf 11611185293) (lf 837755297698627612) (lf 11611185293) (lf 11611185293)) (node (lf 51133264076883) (lf 1004396185324437524) (lf 51133264076883) (lf 51133264076883)) (node (lf 1117027414004498644) (lf 8560118002699601379364) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5301739535) (lf 123158389964846) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 963862685006004264) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1004411581171810364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050869) (lf 990885382684606506) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698111115) (lf 1080980471888609364) (lf 14698111115) (lf 14698111115)) (node (lf 1540280) (lf 1080987067414872108) (lf 1540280) (lf 1540280)) (node (lf 1876069) (lf 765688908372852748) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1098987168514900038) (lf 3359007) (lf 3359007))) (node (node (lf 96218610196615) (lf 1080959575597105168) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241755149) (lf 1117002666804346952) (lf 6241755149) (lf 6241755149)) (node (lf 16175161517) (lf 6789203541226405904404) (lf 16175161517) (lf 16175161517)) (lf 3277145))) (node (node (node (lf 1105927) (lf 123158389817372) (lf 1105927) (lf 1105927)) (node (lf 3154485265) (lf 7379472340983537303592) (lf 3154485265) (lf 3154485265)) (node (lf 7852499029) (lf 1004406082002976804) (lf 7852499029) (lf 7852499029)) (node (lf 9150697582724241866934) (lf 7748542328248197529636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 138551552344116) (lf 10134659219) (lf 10134659219)) (node (lf 12416639145) (lf 1135030262674980904) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766869) (lf 1004418179181199434) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 891810588660383794) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 1117024659922944112) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1135002771931103278) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 846753701665669132) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 9003002014245277368400) (lf 3309867) (lf 3309867))) (node (node (lf 7046766631) (lf 954865381221548048) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 123159127375948) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 891794095985967124) (lf 16175194343) (lf 16175194343)) (lf 3285391))) (node (node (node (lf 1138699) (lf 1116985077504344104) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 1008901985317273640) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587159) (lf 1004418176765280294) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956185273) (lf 9003056033251550101540) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981059645553156100) (lf 1080966176089964602) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001394393267) (lf 900814488306352172) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 134155384815704) (lf 778319) (lf 778319)) (node (lf 2105593) (lf 909828285704781880) (lf 2105593) (lf 2105593))) (node (node (lf 1826967) (lf 900812289282998288) (lf 1826967) (lf 1826967)) (node (lf 1646665) (lf 138546787221556) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 936825694213242892) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277113)) (node (node (lf 1400875) (lf 1117009263874179088) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 1008923978100293710) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731804368) (lf 6272640672762163413028) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 102265520603152) (lf 1106053) (lf 1106053)) (node (lf 4094009381) (lf 7379472334386467536924) (lf 4094009381) (lf 4094009381)) (node (lf 133605361361107) (lf 1004403881369075724) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305913909) (lf 6936777502612443775012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000834017446539126980612) (lf 95668450787374) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 7379535391378320605224) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 1004423675128807474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 9003056034351061729318) (lf 16846119099) (lf 16846119099))) (node (node (lf 12349259924) (lf 136352529055820) (lf 12349259924) (lf 12349259924)) (node (lf 12685107357) (lf 1080958476085723180) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 8117306059743079727116) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1044938474623008828) (lf 3457297) (lf 3457297))) (node (node (lf 1026915284316102818) (lf 1080958476085461008) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12175328519691929477130) (lf 123157516746806) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8255266891) (lf 7748371182666264117268) (lf 8255266891) (lf 8255266891)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 756694358065217564) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 981870486714155036) (lf 3154468903) (lf 3154468903)) (node (lf 6241820755) (lf 1004411578487455764) (lf 6241820755) (lf 6241820755)) (node (lf 8121147479) (lf 7674692301558441803812) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 1135002774548742190) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 1116985074618302504) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 122608163684412) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549821) (lf 7305739413381651562546) (lf 16980549821) (lf 16980549821))) (node (node (lf 18143888187405) (lf 123159665205334) (lf 18143888187405) (lf 18143888187405)) (node (lf 2097336) (lf 9298239971626505338924) (lf 2097336) (lf 2097336)) (node (lf 958565) (lf 6936777489418304241676) (lf 958565) (lf 958565)) (node (lf 3522847) (lf 945866978328461386) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 5100699664) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 8855392028460266979400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554573144292) (lf 7748434233061047418900) (lf 138554573144292) (lf 138554573144292)) (lf 3539291))) (node (node (node (lf 1237127) (lf 774711505823563816) (lf 1237127) (lf 1237127)) (node (lf 7583686673) (lf 7895981175048344272936) (lf 7583686673) (lf 7583686673)) (node (lf 134705007206611) (lf 1004418176631062564) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 936838888352776228) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 123158390030390) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 783720896652492844) (lf 16711622839) (lf 16711622839)) (node (lf 123709890928797) (lf 1099000918181838922) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958111) (lf 9002947954557074407474) (lf 1958111) (lf 1958111))) (node (node (lf 846763051944411276) (lf 1135043458626453624) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47833655336967) (lf 1116994970222805044) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257831) (lf 7453376395475658784780) (lf 15638257831) (lf 15638257831)) (node (lf 3244337) (lf 1098993765584666706) (lf 3244337) (lf 3244337))) (node (node (lf 57728185999397) (lf 123158724673552) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434569) (lf 1080980466318344268) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 8560199058696801173524) (lf 16040911023) (lf 16040911023)) (lf 3277173))) (node (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 837761893560385576) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215052822) (lf 1099000915765919782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521933496) (lf 8560118003799113007142) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295474325) (lf 927851487487967304) (lf 14295474325) (lf 14295474325)) (node (lf 846779546229620890) (lf 1080958476085526572) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827023) (lf 6051198665889813790732) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 9002947957855609290808) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 981877083783626768) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 123159127375924) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205353373736) (lf 945832893468000268) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506491)) (node (node (lf 90068884478223274941366282) (lf 136354475212816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430990) (lf 1008923978502946900) (lf 131956429430990) (lf 131956429430990)) (node (lf 7718199347) (lf 7305658340891777351716) (lf 7718199347) (lf 7718199347)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 113262784528400) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 783712102170083356) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605092909203) (lf 1004413776973873164) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 7748434241857140441124) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 774704907278172292) (lf 900827139535339566) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 9150422822457658785832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733439131) (lf 1004411580903374904) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619388) (lf 7748461266753439596586) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6107389979) (lf 981897981551394894) (lf 6107389979) (lf 6107389979)) (node (lf 16980091053) (lf 8855364991469339918380) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 7453232280287582666764) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 909835982286176326) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 819750793317302288) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 8855337977568157040698) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925323) (lf 7748380189865518874644) (lf 1925323) (lf 1925323)) (lf 3490127))) (node (node (node (lf 172037) (lf 107212853116956) (lf 172037) (lf 172037)) (node (lf 131403384971407) (lf 8855392004271011168284) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933397) (lf 122605479329812) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 8560136017098110894116) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837190347636870) (lf 109964249595956) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1107986125593821334) (lf 9150539916047970631720) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 1004413780866187334) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 828760193877082162) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 123159933640794) (lf 51131384569869) (lf 51131384569869)) (node (lf 5704884297) (lf 819750794793762862) (lf 5704884297) (lf 5704884297)) (node (lf 16443580645) (lf 7305739392490930634764) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 1044946171204403274) (lf 3260709) (lf 3260709))) (node (node (lf 8486285992611741450374) (lf 131948911951888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858267791) (lf 1008926176720928840) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554170441900) (lf 6936804515414115024916) (lf 138554170441900) (lf 138554170441900)) (lf 3195235))) (node (node (node (lf 13355835527) (lf 878301994170105896) (lf 13355835527) (lf 13355835527)) (node (lf 7583637521) (lf 9150359772062875484200) (lf 7583637521) (lf 7583637521)) (node (lf 134155184283858) (lf 1099000915631702052) (lf 134155184283858) (lf 134155184283858)) (node (lf 113643749955258445950943288) (lf 945846087607533604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139004465171) (lf 1135014320695902262) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622825) (lf 7600842279266732589100) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 1099000918584492112) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067569) (lf 1098976173398622258) (lf 8658067569) (lf 8658067569))) (node (node (lf 990895282651824268) (lf 900805692213133328) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027736550504451858438) (lf 981894675969933364) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577781927) (lf 8560181039900245147660) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 1098999263142838360) (lf 3326259) (lf 3326259))) (node (node (lf 12416524455) (lf 15033008144) (lf 12416524455) (lf 12416524455)) (node (lf 44535388905489) (lf 123159932780620) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584161873) (lf 945837291514511380) (lf 7584161873) (lf 7584161873)) (lf 3408249))) (node (node (node (lf 11476787339) (lf 94568939356204) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 963862685005807656) (lf 33538661834789) (lf 33538661834789)) (node (lf 999917328870719638) (lf 1004418177033715754) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 8560181054193896308774) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 123158725681224) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 1008906383632285740) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752589668560) (lf 7748299120674179547148) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260675) (lf 1044936275599753272) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 1134999473395925008) (lf 1351843) (lf 1351843)) (node (lf 7047159881) (lf 123159530078260) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 1098955282677694476) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)) (node (node (lf 129204361732267) (lf 6346436651858344083484) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 1135030265627770964) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 747687704002871332) (lf 16443662515) (lf 16443662515)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 94568939094032) (lf 90117) (lf 90117)) (node (lf 8633913991695749628042) (lf 756690504405811228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668972429395) (lf 122606687084582) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16309182643) (lf 6936741473815424745508) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 123156845396003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 1134999473396023336) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882133) (lf 1099000916034355242) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599019) (lf 945847187119161382) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 116553870311459) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 7896107278036934131756) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 6567779557548658819084) (lf 942183) (lf 942183)) (node (lf 3457287) (lf 7748542341442337062972) (lf 3457287) (lf 3457287))) (node (node (lf 29140078370853) (lf 900814488306286608) (lf 29140078370853) (lf 29140078370853)) (node (lf 127557309112518) (lf 1080983764853276724) (lf 127557309112518) (lf 127557309112518)) (node (lf 9150666052579048063144) (lf 6272631656766815633428) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162439))) (node (node (node (lf 1204363) (lf 15033982992) (lf 1204363) (lf 1204363)) (node (lf 11611234445) (lf 1116978477548339228) (lf 11611234445) (lf 11611234445)) (node (lf 8929206032956583854226) (lf 1099000914021089292) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 7674674287159932289060) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 94568470126724) (lf 963877534318641198) (lf 94568470126724) (lf 94568470126724)) (node (lf 31339772796951) (lf 9150485872852442087464) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 1004423675531460664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 909820589123387434) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627475) (lf 963886881576763476) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 9298113870836938735660) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 6936741460621285212172) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 945864779305205830) (lf 3473693) (lf 3473693))) (node (node (lf 88859811084653856798556166) (lf 954858784151683088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 954873077803089992) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 7305676346494193844244) (lf 16846250155) (lf 16846250155)) (lf 3277139))) (node (node (node (lf 10000375941) (lf 954870333855924252) (lf 10000375941) (lf 10000375941)) (node (lf 130853629116558) (lf 774711498374479912) (lf 130853629116558) (lf 130853629116558)) (node (lf 7852466261) (lf 1004396186398179364) (lf 7852466261) (lf 7852466261)) (node (lf 16577781975) (lf 8560181053094384680996) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 119859854393396) (lf 3422724115) (lf 3422724115)) (node (lf 1405154423445291048) (lf 8855419032465845207080) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 123709890978005) (lf 1044957722384859206) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 9002857882564526833714) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 131956429316208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221259950292996) (lf 123156979875886) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1892455) (lf 7453331359479384997900) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 1044949469739286608) (lf 3309863) (lf 3309863))) (node (node (lf 31338833174565) (lf 123157516566544) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297806) (lf 9298239987019668127816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 846758099712180244) (lf 7449927759) (lf 7449927759)) (lf 3260777))) (node (node (node (lf 1646725) (lf 123158389915688) (lf 1646725) (lf 1646725)) (node (lf 92487031319405306755432466) (lf 7379481348182792060968) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1004411579695415334) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1098968476817227812) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981059645553156114) (lf 963877535123947578) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 94905178124558541550600218) (lf 8855220876281263800364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 122610311200856) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 7453376419664914595896) (lf 2105597) (lf 2105597))) (node (node (lf 1269903) (lf 92362466721808) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 15033008180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 8117477196528920117260) (lf 62129453998121) (lf 62129453998121)) (lf 3424567)) (node (node (lf 15637749925) (lf 123159127375888) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226405969936) (lf 1117024657037197388) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17248952553) (lf 1098959680724205588) (lf 17248952553) (lf 17248952553)) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 13086654480) (lf 155655) (lf 155655)) (node (lf 3020251149) (lf 9150341751067296202780) (lf 3020251149) (lf 3020251149)) (node (lf 120410953392339) (lf 1004393985764278284) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 8560054952304818077732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217707533) (lf 1080971124496269356) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 8855256902879259574312) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1004417078058942514) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1044926379995103270) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237141) (lf 15033720908) (lf 1237141) (lf 1237141)) (node (lf 68723570810909) (lf 9298059827641410191404) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 7674584201973245181964) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 9002947960054632546364) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414894044026257412) (lf 963864884028997648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979639883) (lf 900819986133090358) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052578913616040) (lf 7305649324896429572116) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162443))) (node (node (node (lf 1597587) (lf 136352529055760) (lf 1597587) (lf 1597587)) (node (lf 12684992653) (lf 900805692481929244) (lf 12684992653) (lf 12684992653)) (node (lf 5973385299) (lf 1004400583371014164) (lf 5973385299) (lf 5973385299)) (node (lf 1135041812513980628) (lf 9002839860469435924516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5301723143) (lf 1080959579020197934) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669491) (lf 981877083783921704) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1004413780195098684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050845) (lf 1098971775352111146) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698373275) (lf 1117009268907638868) (lf 14698373275) (lf 14698373275)) (node (lf 17181409464) (lf 1117015864433901612) (lf 17181409464) (lf 17181409464)) (node (lf 7852597349) (lf 8560054939110678544396) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 9003056051943247773766) (lf 3408159) (lf 3408159))) (node (node (lf 127005338443943) (lf 1116988373152940048) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 1135017065582264392) (lf 1695823) (lf 1695823)) (node (lf 16980517093) (lf 6936777493816350752788) (lf 16980517093) (lf 16980517093)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 1080971123422527516) (lf 4765048839) (lf 4765048839)) (node (lf 7583686701) (lf 774711499985092648) (lf 7583686701) (lf 7583686701)) (node (lf 6241820693) (lf 1004411579561197604) (lf 6241820693) (lf 6241820693)) (node (lf 2039929) (lf 909817290588504100) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 878304194132918326) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 9150666016837537234984) (lf 1515703) (lf 1515703)) (node (lf 121510733455517) (lf 122609103208522) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 9002902918560800620594) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 1117024662070427760) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 9150666020136072118318) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 8117414146134136815628) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 9003056057440805912656) (lf 3326251) (lf 3326251))) (node (node (lf 57728185999399) (lf 123157785034768) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523156041) (lf 963886874261880908) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194319) (lf 9002902902068126203924) (lf 16175194319) (lf 16175194319)) (lf 3457393))) (node (node (node (lf 2885787659) (lf 1116999921246863400) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 8855220874082240544808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106488855) (lf 122606687289382) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315284712) (lf 8560054953404329705510) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 1080971125435793466) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 94563100688428) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 1044957723861254236) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 936849883469054008) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 92364077334544) (lf 1826959) (lf 1826959)) (node (lf 5436416071) (lf 954876376337989684) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 8117504218126684389388) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035)) (node (node (lf 32438747504683) (lf 1135023662652096528) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353737) (lf 1080987069696573518) (lf 132506252353737) (lf 132506252353737)) (node (lf 1990771) (lf 6567788577942053109796) (lf 1990771) (lf 1990771)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 107214866432016) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 774704902915325980) (lf 3020201997) (lf 3020201997)) (node (lf 120410819158163) (lf 1004406080392364044) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329169461) (lf 7305712384087305895972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017453136398098442) (lf 107214061076526) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 64325524299813) (lf 837761894768394280) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 1044957721042681906) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 801734198066298922) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 138551552344140) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 1116987273641558060) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 8560027917512914272268) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 1098981670956761148) (lf 3490065) (lf 3490065))) (node (node (lf 8412490009117514285188) (lf 1116987273641295888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053962173398212802) (lf 1080963973643862070) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 738671708655091732) (lf 7181262891) (lf 7181262891)) (lf 3359055))) (node (node (node (lf 2483134469) (lf 878294296783290396) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943849737030778894) (lf 123155771916316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045651) (lf 1004413777510744084) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 7748479277853414228004) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 1135014320159031342) (lf 11745222791) (lf 11745222791)) (node (lf 828762948696850582) (lf 1134999473396219944) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398294557) (lf 1004423675799896124) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 7453313365971596410930) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 1080981571400237142) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 95662612316206) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 7305712370893166362636) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 8117513259410799607882) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 116553870114832) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 9150539933640156676168) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063198040236) (lf 801722103438393364) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3318163))) (node (node (node (lf 1368199) (lf 878296496611885096) (lf 1368199) (lf 1368199)) (node (lf 3020234769) (lf 8043555127638289121320) (lf 3020234769) (lf 3020234769)) (node (lf 121510330785941) (lf 122606553071652) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528305946681) (lf 8117504231320823922724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 1080963977066709046) (lf 12013756563) (lf 12013756563)) (node (lf 1515689) (lf 6715398563727063498796) (lf 1515689) (lf 1515689)) (node (lf 139103322218653) (lf 1004418179583852624) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058960071049438) (lf 945853784188928050) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 990878240020267148) (lf 756690501989793808) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834057990151) (lf 109956263641140) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 7674737324360576057356) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 9003002015344788996178) (lf 3162419) (lf 3162419))) (node (node (lf 7046897705) (lf 1080973869248479248) (lf 7046897705) (lf 7046897705)) (node (lf 44535523123217) (lf 1117009263874179148) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040714415) (lf 9002920916466635718676) (lf 16040714415) (lf 16040714415)) (lf 3309941))) (node (node (node (lf 10403029131) (lf 878297596391964716) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 900812289283096616) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 1004400584847409194) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 846767995316830246) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295408773) (lf 954873085252239432) (lf 14295408773) (lf 14295408773)) (node (lf 1126003273486450858) (lf 1116987273641361452) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709958095056) (lf 6272559594774731063308) (lf 123709958095056) (lf 123709958095056)) (node (lf 3187075) (lf 945857082723811384) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 123156576927760) (lf 319523) (lf 319523)) (node (lf 57730333745223) (lf 1080977167783411764) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803303) (lf 9002956940865608237068) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 90068884532266470469812234) (lf 138553498501136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080987069898670280) (lf 1008926177526235220) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577896691) (lf 7453232293481722200100) (lf 16577896691) (lf 16577896691)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 116561319460880) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 7822203199355556839452) (lf 95119232770189) (lf 95119232770189)) (node (lf 133605361344659) (lf 1004418175020449804) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641320661) (lf 801730899531415588) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85771370446980) (lf 95668450983982) (lf 85771370446980) (lf 85771370446980)) (node (lf 93091568025198314593337364) (lf 9297996775047603634216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139083) (lf 1004413779926663224) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 828755795830571050) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 123159128334414) (lf 10537361555) (lf 10537361555)) (node (lf 16980091037) (lf 8043735273822407524396) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 7674593209172499939340) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 8560199086184591867974) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 837765192095219728) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 9298059835337991585850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925291) (lf 747678907909849108) (lf 1925291) (lf 1925291)) (lf 3539279))) (node (node (node (lf 303109) (lf 878301993364799516) (lf 303109) (lf 303109)) (node (lf 131403384938639) (lf 1008926173768138780) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 1004423673115541524) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 9002857874867945439268) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973581) (lf 13086851124) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 9298113868637915480104) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 1004417079401119814) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007679) (lf 9002839868166017318962) (lf 1007679) (lf 1007679))) (node (node (lf 85835946946058649289785356) (lf 1080983770423492698) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6778691657) (lf 837765193303277614) (lf 6778691657) (lf 6778691657)) (node (lf 15638241445) (lf 7674674273965792755724) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 1098989367538155594) (lf 3309861) (lf 3309861))) (node (node (lf 8486322021408760414342) (lf 136347495333904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967695) (lf 1080987069293920328) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554573095084) (lf 7674674278363839266836) (lf 138554573095084) (lf 138554573095084)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 837761900606865448) (lf 11208417415) (lf 11208417415)) (node (lf 1369155862459154472) (lf 9297933724652820332584) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 120960574963860) (lf 1004396186532397094) (lf 120960574963860) (lf 120960574963860)) (node (lf 113643749955258445950812216) (lf 8560235096289913225252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46731190509587) (lf 900827140340645946) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 7822203208151649861676) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 122609640079442) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034801) (lf 9003001997752602951730) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 954848888546885648) (lf 270363) (lf 270363)) (node (lf 118211393167559) (lf 123158724673588) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 9002902897670079692812) (lf 15503777959) (lf 15503777959)) (node (lf 3375413) (lf 1099005860212703320) (lf 3375413) (lf 3375413))) (node (node (lf 128105521160359) (lf 131948912148496) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843418129) (lf 1117012562409111628) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577380161132323209296) (lf 8117513229723985657876) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3424633))) (node (node (node (lf 13624270987) (lf 107213927055404) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 981877083783725096) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 93464394457130) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 7674755353052736733222) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 1080973874818842696) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 8855256905078282829868) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 666609716570521612) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1098979471933505592) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 783720896249823248) (lf 1368227) (lf 1368227)) (node (lf 12101532535098593321030) (lf 1135023662652096564) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136905372803273) (lf 8560280119092047478796) (lf 136905372803273) (lf 136905372803273)) (lf 3227973)) (node (node (lf 102816082649227) (lf 6420223628153316507676) (lf 102816082649227) (lf 102816082649227)) (node (lf 47834460741651) (lf 1008926177660452950) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 8117315080136474017828) (lf 16577880275) (lf 16577880275)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 107213926793232) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 7822176177757792567324) (lf 1417261) (lf 1417261)) (node (lf 12470404365078758055954) (lf 122608834625599) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9224480056519836713138) (lf 7305676355290286866468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 123156846370860) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 7379517376979811090472) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882121) (lf 1004406082942500914) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599003) (lf 8560235097389424853030) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 116561319460940) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 1008916279237083180) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 6936714439023520940044) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 909830484728037436) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044227608610) (lf 94563100622864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 50033081294923) (lf 131956428636212) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855486620552901755048) (lf 6567779561946705330196) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260743))) (node (node (node (lf 1335435) (lf 131952334995472) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 7379517370382741323804) (lf 103915460010125) (lf 103915460010125)) (node (lf 8929206034056095482002) (lf 1004392886789505044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 7748461263454904713252) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973575) (lf 981891932828155950) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 9298059825442386935848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1044957721445335096) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599005) (lf 945849386142416938) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111123) (lf 981901280086278228) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 1008923975818592300) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 7305676342096147333132) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 990900775847395398) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120682653817520134) (lf 981880382318559248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787981) (lf 981894675969966152) (lf 6241787981) (lf 6241787981)) (node (lf 15772246187) (lf 7748398204264028389396) (lf 15772246187) (lf 15772246187)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 963877533110681628) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 6715389554328785485864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973385237) (lf 1004400584444756004) (lf 5973385237) (lf 5973385237)) (node (lf 16577781943) (lf 9002902910864219226148) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 15033983028) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058262908968) (lf 1080987067146436648) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 139103322218715) (lf 1099000917913403462) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 7453376416366379712562) (lf 2105567) (lf 2105567))) (node (node (lf 103914386186381) (lf 136354475827320) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221260487163908) (lf 1080959575597350958) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7047274567) (lf 7674692288364302270476) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 1098992666073038928) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241189) (lf 900822184887795728) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 9298276015816687157320) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 9002857866071852417044) (lf 7449731119) (lf 7449731119)) (lf 3309929))) (node (node (node (lf 1646761) (lf 1080956280485314600) (lf 1646761) (lf 1646761)) (node (lf 133603213598867) (lf 783718699239850024) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 1004413778718703654) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283577) (lf 8560280132286187012132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981059645083369476) (lf 981891933633462330) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399648939) (lf 9150368781461153497132) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 127558314950744) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 891813887195267128) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826971) (lf 819747494782369808) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 131948912148532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 9002920912068589207564) (lf 66527500509225) (lf 66527500509225)) (lf 3506487)) (node (node (lf 15637881001) (lf 1080977167783411728) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573321) (lf 1135039055815114828) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175145169) (lf 9003001981259928535060) (lf 16175145169) (lf 16175145169)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 100066497314832) (lf 155659) (lf 155659)) (node (lf 33538124898341) (lf 9297915703657241051164) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092925651) (lf 1004396184787566604) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867061) (lf 9002776810074652622884) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42334217805837) (lf 1116987276527599660) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 9150404808059149271080) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 1004418177570586674) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 8560280133385698639910) (lf 16846250203) (lf 16846250203))) (node (node (lf 1515671) (lf 15033983052) (lf 1515671) (lf 1515671)) (node (lf 68723570745373) (lf 954857684640301100) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 7748371178268217606156) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 945859281747066940) (lf 3375377) (lf 3375377))) (node (node (lf 125905692598437) (lf 981879282806915088) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175256455500821782538) (lf 1008916279908171830) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1925227) (lf 7453223277486374420500) (lf 1925227) (lf 1925227)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 138549404860432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 9150485866255372320796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610195) (lf 1004403881905946644) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982748884) (lf 7305757420083579682852) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5301985295) (lf 1116988376039227438) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 123156577222696) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1004418178241675324) (lf 1810525) (lf 1810525)) (node (lf 17249050813) (lf 9003056036550084984874) (lf 17249050813) (lf 17249050813))) (node (node (lf 8043618171440365453450) (lf 1135023667417153620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17181409464) (lf 1135030262943416364) (lf 17181409464) (lf 17181409464)) (node (lf 860261) (lf 9002776796880513089548) (lf 860261) (lf 860261)) (node (lf 3473695) (lf 936859779073704010) (lf 3473695) (lf 3473695))) (node (node (lf 100616656707719) (lf 1135002771930857488) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 1008919579651063880) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175112365) (lf 7305712375291212873748) (lf 16175112365) (lf 16175112365)) (lf 3391835))) (node (node (node (lf 9666409167489918418951) (lf 1116999920441557020) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 3154452497) (lf 7600833269868454576168) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045589) (lf 1004413778584485924) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122649) (lf 8560199067492894195748) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12013707411) (lf 107214598144054) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 9298239969427482083368) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 1004423676739420234) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 7748542335944778924082) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730837) (lf 1135039058432458864) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630151028807) (lf 9298239972726016966702) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577798375) (lf 8560136003903971360780) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 990907372917162066) (lf 3359023) (lf 3359023))) (node (node (lf 3825541157) (lf 109956263641104) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434573) (lf 981901273039798348) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 7748542319452104507412) (lf 16175194287) (lf 16175194287)) (lf 3482023))) (node (node (node (lf 5033271307) (lf 1134999476013858856) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 9150368779262130241576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426781003847) (lf 1004423674323501094) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 6789203551122010554406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295408787) (lf 1135014320964337722) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393259) (lf 954857684640104492) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 1099000919389798492) (lf 1827035) (lf 1827035)) (node (lf 2105585) (lf 8117504242315940200504) (lf 2105585) (lf 2105585))) (node (node (lf 122056126677134) (lf 927833887449874448) (lf 122056126677134) (lf 122056126677134)) (node (lf 5973286983) (lf 963883575726948404) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 8560226075896518934540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391803)) (node (node (lf 32438613270539) (lf 123159664312336) (lf 32438613270539) (lf 32438613270539)) (node (lf 123159329751240) (lf 1117015866715603022) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679251) (lf 6789149506826970382372) (lf 7852679251) (lf 7852679251)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 109964249595920) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 1008900885000323100) (lf 4094009357) (lf 4094009357)) (node (lf 133605361377491) (lf 891789696731439116) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 7453286336677250744356) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 81000834017453136196747268) (lf 819750800632234030) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325524299797) (lf 1008908582387138600) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 1099000916571226162) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 9002812842170206535722) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 954876383787122766) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 1135001672419475500) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 9002749775282748817420) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 9003056046445689634876) (lf 3178773) (lf 3178773))) (node (node (lf 1026913085091496068) (lf 1135001672419213328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 981897982089117834) (lf 900822185156345914) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958123) (lf 8560027921910960783380) (lf 1958123) (lf 1958123)) (lf 3408207))) (node (node (node (lf 106501) (lf 783715955829489692) (lf 106501) (lf 106501)) (node (lf 96218744414351) (lf 1080949679992700956) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 1004417076045676564) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 846766895805202468) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 107214597963828) (lf 13892706439) (lf 13892706439)) (node (lf 1107986675685277846) (lf 1008919577503580200) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605901) (lf 1044957721713770556) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980353213) (lf 7674674294856513683506) (lf 16980353213) (lf 16980353213))) (node (node (lf 51129237020685) (lf 1117010368419266646) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 954858784151732270) (lf 1663171) (lf 1663171)) (node (lf 827429) (lf 7748434228663000907788) (lf 827429) (lf 827429)) (node (lf 3195173) (lf 9002956974950468698186) (lf 3195173) (lf 3195173))) (node (node (lf 6715398561535624495238) (lf 117653515960336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300559) (lf 9298113886230101524552) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957100675244) (lf 8560090972305744085012) (lf 131957100675244) (lf 131957100675244)) (lf 3514795))) (node (node (node (lf 1630343) (lf 783718705078321192) (lf 1630343) (lf 1630343)) (node (lf 7583670313) (lf 1008900885805629480) (lf 7583670313) (lf 7583670313)) (node (lf 134704470319253) (lf 1004423674189283364) (lf 134704470319253) (lf 134704470319253)) (node (lf 66527500640313) (lf 8560226089090658467876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161436819) (lf 1116992774085738550) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 7379481350381815316524) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 122609505861712) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 9002956961756329164850) (lf 2105473) (lf 2105473))) (node (node (lf 990895282651873428) (lf 774704900767711248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736550504854519879) (lf 954873077803057204) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040911015) (lf 7748524300655548481548) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 9003056058540317540434) (lf 3277107) (lf 3277107))) (node (node (lf 101716168335525) (lf 1117002666804314128) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434513) (lf 1135023662652096588) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 8117504222524730900500) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619))) (node (node (node (lf 11476770955) (lf 878301994438541356) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 92364077432872) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1004411579963850794) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180968632) (lf 8560136018197622521894) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 954848892909928580) (lf 963880284506996808) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486450842) (lf 1135001672419278892) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589668572) (lf 7305577262904345001996) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195139) (lf 8117513249515194957880) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 1080956277062172688) (lf 352291) (lf 352291)) (node (lf 5973352521) (lf 1117005965339246644) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 990868890010189836) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 102816082665643) (lf 1117024657037197328) (lf 102816082665643) (lf 102816082665643)) (node (lf 131956429430984) (lf 9150566961834990714964) (lf 131956429430984) (lf 131956429430984)) (node (lf 16846332147) (lf 7674593222366639472676) (lf 16846332147) (lf 16846332147)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 117660831105040) (lf 1204359) (lf 1204359)) (node (lf 11611234469) (lf 900805692213329948) (lf 11611234469) (lf 11611234469)) (node (lf 8929206034056162730178) (lf 122604942458892) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 8560090981101837107236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 94567463469188) (lf 107214061273134) (lf 94567463469188) (lf 94567463469188)) (node (lf 93091568025198314593222676) (lf 7822320299542938452008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733373595) (lf 1004417078461595704) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227422780) (lf 846770194340085802) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 10537361547) (lf 10537361547)) (node (lf 139100905906333) (lf 1008922876306948140) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990891) (lf 747674509863337996) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 9002920943954426413126) (lf 3375389) (lf 3375389))) (node (node (lf 30239321546759) (lf 900815587817930768) (lf 30239321546759) (lf 30239321546759)) (node (lf 5436448843) (lf 123157785182266) (lf 5436448843) (lf 5436448843)) (node (lf 16040943819) (lf 8560036929110215540756) (lf 16040943819) (lf 16040943819)) (lf 3211601))) (node (node (node (lf 1155205) (lf 900827138327379996) (lf 1155205) (lf 1155205)) (node (lf 96218677297294) (lf 9298140883638609985564) (lf 96218677297294) (lf 96218677297294)) (node (lf 6241853525) (lf 1044957719029415956) (lf 6241853525) (lf 6241853525)) (node (lf 16712130743) (lf 7453376408669798318116) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 113262784528436) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813353) (lf 1008923975550156840) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995575837) (lf 1004418178912763974) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 7674692309255023198258) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 1117012567442522202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5704851461) (lf 7822320302841473335342) (lf 5704851461) (lf 5704851461)) (node (lf 2007269) (lf 7748461250260765179916) (lf 2007269) (lf 2007269)) (node (lf 3326245) (lf 9003002010946742485066) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707295297670) (lf 900819985864507408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 1117015866312949832) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 828743701202665492) (lf 1957999) (lf 1957999)) (lf 3342691))) (node (node (node (lf 13356032135) (lf 107213658619944) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 783718697629237288) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 1004400584578973734) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554793) (lf 9002956954059747770404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29139004465157) (lf 107214866579514) (lf 29139004465157) (lf 29139004465157)) (node (lf 33539064487979) (lf 7895990184446622285868) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 1004423677276291154) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050873) (lf 9003056040948131495986) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 1080949679992307728) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 1080973869248479284) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 7674755338759085572108) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 9003056064037875679324) (lf 3391797) (lf 3391797))) (node (node (lf 15637749927) (lf 136347495530512) (lf 15637749927) (lf 15637749927)) (node (lf 62127843385361) (lf 131956428636236) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194345) (lf 9002956945263654748180) (lf 16175194345) (lf 16175194345)) (lf 3449251))) (node (node (node (lf 11476885643) (lf 927848737165393964) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 123156577026088) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553853078) (lf 122606955724842) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332443) (lf 909818390100131878) (lf 8255332443) (lf 8255332443))) (node (node (lf 1499287) (lf 1117002671837872200) (lf 1499287) (lf 1499287)) (node (lf 33539064504365) (lf 837764093791649836) (lf 33539064504365) (lf 33539064504365)) (node (lf 876645) (lf 9002677717688710758412) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 9003056044246666379320) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 94561490010128) (lf 1400995) (lf 1400995)) (node (lf 14027399367) (lf 981902372551442484) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803241) (lf 9003001976861882023948) (lf 136905372803241) (lf 136905372803241)) (lf 3260741)) (node (node (lf 8633913991695816810658) (lf 756690502795198492) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033483997203) (lf 1117015867252473942) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880243) (lf 8560036937906308562980) (lf 16577880243) (lf 16577880243)) (lf 107212852920336))))) (node (node (node (node (node (lf 286725) (lf 107214061027344) (lf 286725) (lf 286725)) (node (lf 3020251173) (lf 1008898685977034780) (lf 3020251173) (lf 3020251173)) (node (lf 12470512451469814947858) (lf 1004384090159480844) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 2007157) (lf 7748398213060121411620) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 123158389948460) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286613) (lf 819747496258879528) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426865737) (lf 1004411580500721714) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980598971) (lf 9002956955159259398182) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 117660831105100) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 8855337969871575646252) (lf 33538661785629) (lf 33538661785629)) (node (lf 942115) (lf 7305649320498383061004) (lf 942115) (lf 942115)) (node (lf 3244301) (lf 9002920938456868274236) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 927836086473162768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829174317131) (lf 136354475212852) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150634525732254580904) (lf 6789140490831622602772) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293511))) (node (node (node (lf 1597579) (lf 131954482479120) (lf 1597579) (lf 1597579)) (node (lf 12684992677) (lf 7379535384781250838556) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 1004393986301149204) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 828752497295687716) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3154255887) (lf 123156980588590) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730988573316399126) (lf 954855485617045544) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 1099000916973879352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598973) (lf 9002956957358282653738) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627467) (lf 123159530987604) (lf 12550627467) (lf 12550627467)) (node (lf 17248526521) (lf 8855419034664868462636) (lf 17248526521) (lf 17248526521)) (node (lf 8929278100447367282850) (lf 7748398199865981878284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1044943972181147718) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 123156979630096) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448781) (lf 123158724706376) (lf 5436448781) (lf 5436448781)) (node (lf 16980517099) (lf 9002776801278559600660) (lf 16980517099) (lf 16980517099)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 981891931620196380) (lf 11074183301) (lf 11074183301)) (node (lf 3154485289) (lf 6862963506918730334248) (lf 3154485289) (lf 3154485289)) (node (lf 64327403610133) (lf 1004403882979688484) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 7674755351953225105444) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 131952334995508) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058262892584) (lf 1117015864165466152) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 123709890977949) (lf 1004417079669555274) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 7748524321546269409330) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 138553499082876) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221260487196676) (lf 1116988373153185838) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7047274535) (lf 7748479264659274694668) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 8560280156475442823248) (lf 3244331) (lf 3244331))) (node (node (lf 3825541159) (lf 102259682131984) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 954876376337989708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 7453376399873705295892) (lf 16175194347) (lf 16175194347)) (lf 3342697))) (node (node (node (lf 109962438164612) (lf 1080971124227833896) (lf 109962438164612) (lf 109962438164612)) (node (lf 837769598262853778) (lf 7600842277067709333544) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426915254355) (lf 1004417077253636134) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641238713) (lf 9003001990056021557284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83418980840616371454885892) (lf 123158390063162) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399648923) (lf 9297942734051098345516) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 134148203937855) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 7748542339243313807416) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237135) (lf 837761893560287248) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 136347495530548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820872) (lf 7748569336651822268428) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211577)) (node (node (lf 1044936279962468516) (lf 123159530078224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 132505178595529) (lf 1135043453861691468) (lf 132505178595529) (lf 132505178595529)) (node (lf 17248952529) (lf 9003056024455457079316) (lf 17248952529) (lf 17248952529)) (lf 3375485)))) (node (node (node (node (lf 9518673074317735018500) (lf 107214597963792) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 24741897609229) (lf 6420241642551826022428) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211795902611) (lf 1004400582834143244) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306044981) (lf 6789203550022498926628) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 81000833945388945089052676) (lf 1116999921515298860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 9297978760649094119464) (lf 64325255864341) (lf 64325255864341)) (node (lf 104575551798932480008470554) (lf 122607492595762) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 9003001991155533185062) (lf 16846250171) (lf 16846250171))) (node (node (lf 1515669) (lf 131954482479180) (lf 1515669) (lf 1515669)) (node (lf 12685107373) (lf 123156845658156) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 738667310608580620) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 990895278289256508) (lf 3408145) (lf 3408145))) (node (node (lf 774711505958748292) (lf 123156845395984) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12175328513094859710474) (lf 8855337975369133785142) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7449960523) (lf 7674584206371291693076) (lf 7449960523) (lf 7449960523)) (lf 3293515))) (node (node (node (lf 1089541) (lf 138551552344080) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 9298059818845317169180) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1004406080929234964) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147507) (lf 7453331372673524531236) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222795) (lf 1116999921649516590) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 1080956277062467624) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294605) (lf 103359999107132) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980549853) (lf 6936804531906789441586) (lf 16980549853) (lf 16980549853))) (node (node (lf 1286173) (lf 981902379597906006) (lf 1286173) (lf 1286173)) (node (lf 2097340) (lf 9150666019036560490540) (lf 2097340) (lf 2097340)) (node (lf 7047258149) (lf 6789203536828359393292) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 8117504252211544850506) (lf 3490079) (lf 3490079))) (node (node (lf 127005875314855) (lf 109955995041808) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 1008922878185996360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517037) (lf 7674647256766074994708) (lf 16980517037) (lf 16980517037)) (lf 3490139))) (node (node (node (lf 1171591) (lf 1135014318951071772) (lf 1171591) (lf 1171591)) (node (lf 7583686697) (lf 7822194198753371848744) (lf 7583686697) (lf 7583686697)) (node (lf 7852433429) (lf 1004417077119418404) (lf 7852433429) (lf 7852433429)) (node (lf 66528306077785) (lf 9002920925262728740900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161191059) (lf 963877534855512118) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 9298275998224501112872) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218709) (lf 1044957722653294666) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023647) (lf 8560199075189475590194) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730829) (lf 1135043456478969976) (lf 121508719730829) (lf 121508719730829)) (node (lf 43435608825863) (lf 900822184887795764) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257863) (lf 9002857861673805905932) (lf 15638257863) (lf 15638257863)) (node (lf 3211569) (lf 1044950569250914386) (lf 3211569) (lf 3211569))) (node (node (lf 7046766629) (lf 954873077803057168) (lf 7046766629) (lf 7046766629)) (node (lf 44535523155985) (lf 123159530078284) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943791) (lf 909808494495481876) (lf 16040943791) (lf 16040943791)) (lf 3178869))) (node (node (node (lf 5033517067) (lf 1135014319756378152) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 9297942731852075089960) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 1044957720237375526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 8560090982201348735014) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312389) (lf 109964249628744) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393243) (lf 123156845461548) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827031) (lf 1099005867393450088) (lf 1827031) (lf 1827031)) (node (lf 2105569) (lf 8560226100085774745656) (lf 2105569) (lf 2105569))) (node (node (lf 2214830097) (lf 954855485616750608) (lf 2214830097) (lf 2214830097)) (node (lf 7047028807) (lf 981897974504865844) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 9002947933666353479692) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440955)) (node (node (lf 58827831877675) (lf 131956428636176) (lf 58827831877675) (lf 58827831877675)) (node (lf 131955422773448) (lf 8043744303011894837332) (lf 131955422773448) (lf 131955422773448)) (node (lf 7852679219) (lf 6936723459416915230756) (lf 7852679219) (lf 7852679219)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 13086851088) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 8855211860285916020764) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953375891) (lf 1004411577950584844) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 7674647265562168016932) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000834017453136398098436) (lf 837765199141748782) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64324987297813) (lf 8855274917277769089064) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 1004406083345154104) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 7305739408983605051434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 963883583041880142) (lf 6107144219) (lf 6107144219)) (node (lf 12684992669) (lf 1008919577772015660) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 6567788564747913576460) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 7674755370644922777670) (lf 3277077) (lf 3277077))) (node (node (lf 1026915284114751620) (lf 95661001654288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576127045770) (lf 1008916280176607290) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056427) (lf 9002749779680795328532) (lf 2056427) (lf 2056427)) (lf 3440975))) (node (node (node (lf 2483200005) (lf 878297595318222876) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 1008922875233206300) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433491) (lf 1004418175557320724) (lf 7852433491) (lf 7852433491)) (node (lf 16712130803) (lf 8117414159328276348964) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 107214866432052) (lf 13892968591) (lf 13892968591)) (node (lf 1107986675685179542) (lf 1008922876038512680) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398229021) (lf 1099000917242314812) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513900345000124) (lf 7748461271151486107698) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 1080959575597154350) (lf 1728707) (lf 1728707)) (node (lf 1908965) (lf 8117369110137863028748) (lf 1908965) (lf 1908965)) (node (lf 3227941) (lf 990902974870650954) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707362447522) (lf 15032811536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967751) (lf 1008923977697640520) (lf 131405666967751) (lf 131405666967751)) (node (lf 138554573144236) (lf 9002812830075578630164) (lf 138554573144236) (lf 138554573144236)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 92369915904040) (lf 11208351879) (lf 11208351879)) (node (lf 7583670289) (lf 8855211866882985787432) (lf 7583670289) (lf 7583670289)) (node (lf 134705007206549) (lf 1044957720103157796) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943320) (lf 9002947946860493013028) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 1220629) (lf 1220629)) (node (lf 2039993) (lf 783720898263105580) (lf 2039993) (lf 2039993)) (node (lf 1135030266232520916) (lf 1004423677142073424) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067577) (lf 990889780731117618) (lf 8658067577) (lf 8658067577))) (node (node (lf 990895282651873420) (lf 783712100156669968) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736546106405347334) (lf 963880277192015924) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16577781959) (lf 891789697939456012) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 1044956066809086040) (lf 3309875) (lf 3309875))) (node (node (lf 11342766245) (lf 1135017065582231568) (lf 11342766245) (lf 11342766245)) (node (lf 62127843418185) (lf 123159664312396) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 9002947938064399990804) (lf 1974385) (lf 1974385)) (lf 3375481))) (node (node (node (lf 13624254603) (lf 900827139401121836) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 954855485616848936) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 1004413778987139114) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615731) (lf 9002857875967457067046) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 981894683016511560) (lf 1237015) (lf 1237015)) (node (lf 1126003273486385306) (lf 819749695282135084) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1153045214564942032) (lf 7674512144379207122956) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 990893079266000952) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 1116985074618007568) (lf 417827) (lf 417827)) (node (lf 7047094345) (lf 963886874261880884) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803301) (lf 1044912086343942156) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)) (node (node (lf 96218878664843) (lf 1135039055815114768) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 1117015867118256212) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7748380198661611896868) (lf 16443662547) (lf 16443662547)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 119859854393360) (lf 1335431) (lf 1335431)) (node (lf 103915460059277) (lf 954848888547082268) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043744303020015894674) (lf 1004423672578670604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 9002812838871671652388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 94568470126730) (lf 927848737299611694) (lf 94568470126730) (lf 94568470126730)) (node (lf 1499191) (lf 1008916278968647720) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 1004418177973239864) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020088513050675216444) (lf 891806190613872682) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550643867) (lf 1117005970372755534) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429847708) (lf 8855392013067104190508) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925315) (lf 8560036924712169029644) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 936857580050448454) (lf 3391773) (lf 3391773))) (node (node (lf 56628540153895) (lf 95662612267024) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241755211) (lf 1080966172667117626) (lf 6241755211) (lf 6241755211)) (node (lf 16040943787) (lf 9002758786880050085908) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 1220741) (lf 107212853313564) (lf 1220741) (lf 1220741)) (node (lf 130853629149350) (lf 1135030261869674524) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327672078421) (lf 1099000914557960212) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 7748524313849688014884) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728588) (lf 116561319460916) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136309) (lf 9298122875837170237480) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 122608834773062) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 846774592386596914) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 1135026965952036954) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221260487196744) (lf 1008916279371300910) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1876133) (lf 828739303156154380) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 9003056054142271029322) (lf 3162407) (lf 3162407))) (node (node (lf 1384489) (lf 100060658843664) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 1135030264822464584) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 9002839851673342902292) (lf 7584211023) (lf 7584211023)) (lf 3178857))) (node (node (node (lf 1646727) (lf 954870334661230632) (lf 1646727) (lf 1646727)) (node (lf 32439284441139) (lf 6715398561528040243240) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154714497172) (lf 1004403883113906214) (lf 134154714497172) (lf 134154714497172)) (node (lf 136905775554745) (lf 990882084149723172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46732801187861) (lf 927848738104918074) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 8043564137036567134252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135028616763703452) (lf 1044957723190165586) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050865) (lf 846777890921480248) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 774711497837576208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 1135017065582231604) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 7748542315054057996300) (lf 66528037642313) (lf 66528037642313)) (lf 3424565)) (node (node (lf 12416524453) (lf 138546787221520) (lf 12416524453) (lf 12416524453)) (node (lf 12396716465226540220488) (lf 136354475212876) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194321) (lf 990873288056700948) (lf 16175194321) (lf 16175194321)) (lf 3473785))) (node (node (node (lf 13624369291) (lf 954870334929666092) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 1080956277062271016) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1004423674591936554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 8560199068592405823526) (lf 8255135803) (lf 8255135803))) (node (node (lf 1761431) (lf 1135017070347386952) (lf 1761431) (lf 1761431)) (node (lf 33539064504349) (lf 8855274919476792344620) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 6125057699778824273932) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 7453376421863937851452) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 819749693805658128) (lf 1466531) (lf 1466531)) (node (lf 15638012103) (lf 123159664312372) (lf 15638012103) (lf 15638012103)) (node (lf 132506789159081) (lf 9003056020057410568204) (lf 132506789159081) (lf 132506789159081)) (lf 3293509)) (node (node (lf 8633859947400709554314) (lf 6715371533333206204444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026216531) (lf 1135030266030424154) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 9002758795676143108132) (lf 16846315731) (lf 16846315731)) (lf 92369915805712))))))
set_option maxRecDepth 524288 in
private def p26721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8a248c4e5092111be273846e88e3139c23843b189d20ec26edc4451bb513e627584f8a05705ec815500989de4022818c33720613ff60bc8ffc9fff05e47ff50078b26401a3a6c3350e993f6e3018fda9f9f0cd47e74faf80aa3eba7cbc17f1f2d3f361908fcc9fa70cd47e94f79899a3de20c7c179031d06460bc8190878f13c41e341ff82fa07fa0fec17d03f9128e27684a287370cd41cd4395866a0e521c9c33507253dc60bf8f70878313c41e043c589e20f120ddc17b037506de0bd81b6837b05ec0de420182fa0802133c17f04cd09ae0bf826a884b0cdc212441f866e107a0dac17b03690d96199836488ff13bc23f447d89de11f223dc4ef08f518b6057862c84df05fc137426982fe09a2136c17f04d9080e0be820286cf0ccc1b3436386660d8a1b0c33306c10e5e19a839687330cd41cc4423866e108a23bc4ef08ed11e6277847889eb13ac27a44ab89da12aa253c4ed094d129627684a4895313b425444f389d613ca27bc4eb09ed41561999054a09f0b4482740458a7e011220ec3370839405e0be9016a0cf15040ca4f9389de3e4a7e2c17f1f893e0e0bd8f82a0cb0c5c57982531375418e110823ea0c306d40dd855504811cae395815ea0bf043c19840c9819e03248048fd6a0bb00e41a24e8781fe3a1a3b1c7dd0ec51f4e3e98616a0b7185c1a287d38efe1f4a6ccc0c3207110866cc8420a0b31c643e950578b4e16ac293423b8da608ec0b6505580ba156c1b35053816602bc01650518a3200840dc504f8c7a413607e82b4a097133c27a5049888610dc2278dd881470cdc0514d99886e113c6cc50478a6e161a822c13d0e4f1dd43935043823219fc1fc8490a0831a1c1794abd89062af281fc5c90b8e149a159c0fd05651f6e3ee87daa07b15442c1503b9bca10e47a950398072039481bcff70689028e30180a2a06b0cdc22f4e8789de3dd4815864308f910866cf84391d0d028e06a8420808b011411480a2a06713ac37084f48e971dcc3a55031819e108a817c559205540b6218843d1cb140ae02981ba883b13b4277841c8ab315642aa86d2a05307d4179426182ee0982813c337019e1082812c68705e9408e371832ca0430cdc210501f81fa0ada80ecd5b1aca0eb46b7501b8d0e0bda80cc11f02ad405e2d280810401405636b860d0d35065e0bc8541032d404e296856ca02308fc2e885cf0a4d403e0ba806b03e513e61f586eb09f128ae4e68a2b010e2c02806c6ef0661402e36c869aa01303fc23d500782ea01bc0f9500582f208947fe50038c4e17dc22d477f8f661dfa800c5410c491c663d987189fff01140c74ffd808a065a7fdc53d0d6218927fcc3a9026a3e6c7e18ff78f021c6e3b9871a9feb145428b86929eeb156c7ba4ff381be04f27f8c5370aa2064a7f7c6ef06593fb6377832e9fd70c6c7f4c6e3065d3f9e7be87329fcb1d4c38a4fe383261b743694fe1866613c427783668cd31bbc7c246618cc219a43694fdf848a01ec05b83969fbb01bc0f847538fc61d4a0cac179008e06527edc0d508490a9619182a49fb314ec0514fd78666016405b83669fab14ec10d804501451d3603b83948e3f1fd43a646838fd61c7a0c9c6830d02149a051c1790325027e04f8013014506e60bd81b89fa701dc1cb4f7582f63dd27e8c6e9059a0cc27e7c07707313f3633f811905c13f2e27584d109e93f2627686910da53f1e0ca804708c13f1630180d504d53f0e141844f0186039a7e0c52f03113efe2a4804b06b13ef61c080669f7700f404d4fb987ee116233ac6870da519c633a86c10ce13ede37987769f6b053c11580a29f6704240b64fb1839e081c13b4faf8a22142c1be83628e2f109c07246fb8efa1bec38b80e09f5b052404c4fa585d605b20a2c14501311d167d287449f57073c13b4fa98df61f4430c4fa78c8e042415a4fa58fc61dda7d1c1bf00cd3e8606280e49f3f04d404a4187806a05d41078535030d3e76085816c9f3714c401c844f068d3e662f185dd0da53e5e300869104d910ee21d80c501cd3e56299829703153e4e323810908f51c3e3f487eb0e1d3e460738f8f8e723e363e487169f171ce437d871701c9197632e86630da53e262e682429f0f01d404c4f8589d613e2065c33501953e0e2a881db055a016c0dd40cb8b4a02041cb40c9819603240b64f818ba6090a7b4c4f10ba60f1a3c5c17f1ed10f0e27883c28f0f1ecc3c347838fc61e2a379c6f30f053dfe0bc81949efb1f8c3a24f7b81fe05b23d1c6fb0f451f06000854506ad1bde37b87c08f1f17942c247558df61d523a3c6ff0e911d063f287408dff1bfc3c7473f8fc61cfa388c7d50e8d16ee0bc8196820f1f3438841038206041c01645b78b7614342db4105820a04040164f798d0a04842534f778a6e17a27bac05d03753dce188832e9ee30334135462d8d8607de0fb82408c4f18b428786269ed710f42188ef29ed303342fc826a84ef05c40c3427184e209dc7b44d319a6234141408d4e84ef09dc71d82731d8509c67b5828904e20a1470f4f6f92120fe4483427784ee0a347084f6d891a24227b4cf691ed73dac13e82931c1d3dae71582791d753da67108eaf05023b827b2cf691eca2e9c1e88bc89ed32f745dd8f6787b20f2c4f14f6587ae0f345d64f6380ae016c0b64f61808603d26edc42b087a376a7afc4450681) (q (ReplayFast.packedGroup 6 0x16c28a8c5d70ad53f4e2cc8fd2a29f14f435786229b33113c6cc514d8cda452e3288722a293147431251478c963fea8a2c14f0135450e5c48188a28301ac048513f8b4a0204101513d8b260e3a518c48d146144ee295828322751e163d187849f1f030c13f8f8ea27717bc8954bad9ece2eb41e789d0a273156c02e81bca26f15ec33551358b323f3a899c3b3019544c624a8fcea25f01541b2512d80de164c1c8512b8c9e111c30b51298b3216c2893c5f904d1449629f82291ff9448e2a09121844e16ea7b0c14b1ec1447e2fb86af0c55447632787229f1f03947c787cc9f1700dc7c5511b86de151480951198be2031c2034f8b9f16062288bc7bd0e7140c62fb9030a22b01042a08f7ea227014c0da511187d226ea887c3210cf61eda886ca1d16be0c145a7510ba0fe09da884c17d02f608fa883c3f9070a12bc79945fd8c0217f2882cdbb1de20a5c71141f7805a414c0fb5103811205bc09f5097815a425a880c379202543fe0958691094d43f636e861f0cdd43ee373866ea1f31b9c27a50f7822a19ec17050f58dce0fbc7c250f3862e0cba878c2d521d143be3b1876e8edb1db435e50ed8e7a1cba875c535068943a63748330a0df0c1483750e7821211fa872c6310cb5438e20984dca1c30e042c450df8022006c05050dd93e20f3c5f6435d816a172c1ae468b8d7e1a2c3478f770a4d436e2e980b7078942de07c90b6a1b301d486bc59b03fd406e18a901aa04b047c81250198bf218a22c5c4d3203116262c4850b0b15435607c863502be1d9415241b1816606c412140ed81da03cc01650d3807a0262868c40b08f5430e861812504cd433e11182f6a19b14f431250bb8ba642ea861cfc5218609a2865c2cb1ee1432637784f4a18f168c10050c58cf21a72861c601094d3e5e3638f9705693f3612f8fcca183042423e50bf84b2095c52c50bda0a6090a252c337066a129285dc0b7048542e62fc8ffaa16f18d415250b58c26037c6f250b38e061e6a857c2c906621b0436190aea16341b409f506f822a19ec837813e9f7b03fc7de50af834e090c0b382b6a1170c3c8454b67816e2d9a856c09121571c2c3c050a98ada429e37b8778a14b010429f85ba86bb0d741e250a380ea419601e809c971341fc1a24a818dc241924ddc6eb1f091c8e4dd8723211a2e2419482591501422e845832e9f5b1b847d6411b8236047401650a1824605b284fc0ff08f942763d68794a037047c80d509b8c7e1b4a84cc385212f17141d750958d160bd42fec5fd0da5424e02385ba95030b4c54050918dee1cd2847c03501294236376832ea11707d435f86c305ee058c83a50898b3607f27bdc4ef1ef5421e37685e8a10b03bc075802ca1071bbc8395081847a090c2e78200a0ff1cf43c044938cfe0e14249507d815a0ec283dc6ed20e541e634884aaa0ef16b42934b87895612a420584e08e471c8c5c342658d16048c13282f88e471bbc391507583ea0902821c6d90982045c33c83850d3a410c24947238e4641ce1698330a0e31a0c395506f8d3a41b639387f09fbf07942f447239fbe1bb4391506b80a606e2834c5510371419626984f6a0c30484254504b8ab60d92821c7730fdd40be07881529fff04ac34884a885c70b8c0f482409fbf2e247ef8a809f5b134c27a479381fa0442028c04100a10dee1a5837a809f013c03347239f5a1c8a386c7930e193fe62e6824096cf174c12047238e4612b427a8b868e471c8c5c34b5180aa019a511c67b0d391c8e3918a2295e708947ff472395023e1417d83c9137605bc12c825317122bcc1f4830f16ce2dd45a880890152045405f813f020f041c3914ff18f461df27efc25913753f763bf872c9f8f1d2c39740518a763dfa027c04f00a205b237ec6fd0e593f0e29b85829f8314c482d4fbd86b611f27d8c041031d3eb68328a809f2b02bc11e4f5f8b9a08fa743c0d50c0609b23fdc0411efd010e0218fac8ff305ec83047f782f63a1a3fac17b205d1fce19a8fde8fd705e47e347e989d6412a3f2c4e520851f8e0bd8ff08fbb00e47fc47d58b263f723e8c0371f291f360b88fc08f6b00e47e147b3807a3ef23d7c52f1f6107ce0ba81f283e305d40f841a582e606920d0c1730341068e0b981a2854f0c8c15342df86420b7a119c325046506260b88188830b05c40c2418b82e2062a131c17704c51dd601c8f5e891f1394247449389ca124a1d7c4e9075d1c0e3ba870282bf1ed40af47258f6a1c923ccc7b50f311dce3da87ae8e271ed4389400f8ee6003a39ec7730e791c2e3b9870a8eb31dcc3ac46fd8f661bf2384c7b30e1101363e6804c8f971f343e5475f8fba1d7a3d3c7dd0f4d1f263f587e88f5b1fac3d6476d8fd61db23aec7eb0eb91ede3fa87b68e031fd438047ab8fea1eaa3d2c7f50f491e4e3fa87928ed71fd43b547618fea1d823dec7c90fa11ea63e487a88ed31f243b4478d8faa1e323a8c7d50ea11c1e3ea87068f3b1f943ce47678fca1d9a3a7c7e50e9d1cc63f187308de31f8c378479f8fc61e7a35ec7f70d791eee3fd86bc8f731fe435e47b78fe61af2284c7b90a111cc63db85088e5f1ef4284472d8f7614220afc72f02bd1ca6396815e8e071cc40af47018e52057a026c7030099003e380800e8dfb1bf400746f98df2003a37ac6f5001d1bc6378800e85c30c8417042e38642) (ReplayFast.packedGroup 6 0x135a1fdd1cb199e01b436284eb0d9e13b4677870719d61c445ba91e319be0fec21b80350a6232043bb8ce50cd62c6c07784d899030e841a343fba3c6337c5f483fb08022e8627584ed17e52dd63888cef2396333c0368be90d8a1b3c21380f308a6337c672866b074200d429883470eee2c6c20084eb09da2f6258dc4f109de2fa42328cc320aa31bc0b9879f0bda472c66784090de201247f083610a16150c032810f0e623dfc652838b18ae194c1468b748e2333bc27784ed187a00c4388844f0ef62c6c19b8fdb23f2324c061917d1f352c6e22f877b810a1d2e275816509da13648e381508e23472c1d08cce8e0f33bc8e58ccf00da0e8c3838c81006a1d2c3bd8c3d026a025438587810e211dee01a874b2396333c1d184ad19de01b42768531089247b43c0870b012a04e465a8221240a337c246845916351d2e1028cef09de13b43a58ba119be033c212850f21261dea5d0c4ad07ee11648e58ccf19de112436591a08fbb13ac2768a3a8e971d2c61e477b8426315a3a5c44d026a472c66783a30fba3e6c649878123ea1c6c66f80c501c11c1e8e58ccf19de2e8410591cb199e1c1c3bd8711187a473c3a5803318ad2e860f484ad19de021436586c509d605942768cb505ee055c35b81390d2e2e8451e82dd091a324c8fa8cde8e970e8c90291cf19be315c24685330e951c468e58ccf07463e6a383c593074601b427784ed0e221c1c3c6900722da337c19b8fdb19260b7465a9205187a00c47cf520589de13b419b8fdb1926478c8e7842718ae00d4298828124070d1c83f9186a2fb45f43c0520189d613b426b51ff821e1b143678672a3fb13b427880810b4a0e6a8fdc6b309b547e627784ed1fb6114c64982831879470627784f1238147de0b291cf224a054a7fec5411ff947d627784ed23c147ce01d910b068d47b61d48346a3d7416430c51d1a24a315a8e2c5d707e12fee3628330832f011c0cb4be989d613bc27684f117d22fec5eb83852396333a8e1c42708ae0d142988ceea0cf19fc3b68fcc981b308460e8c0d20ce19540878c10a37b08c40d15067983a30348ed91d120ce30848e2852d0d8a1b3c8e187c50efe0d1419f803b1812472c8ef91bd03be307c33986af08ae189a8edc4270856478c60d5067984206fc83391daa3a3303460e8c210d8a1b3c611866b0886193c8e851dd819e10928e8d1c50a5a1c8c8ee91c30f8a1dfc1a2803b23a2302460991df0512077c60851dd837e47746098293181214fc0ca4c0d983a30848e2852d0d8a1b3c6038039088a0d143bc86f7181a308c335864f238606fc3918295052e304c8eb8c08981b301c6108c1d088a47ac3258039238a14b41a287790dee470c29e87810e7a1c6c8f684ef09e2477460991ef181207141488c0b01ce461c82a8137040a083460b8c1f181a1514357859b0ace47c62eb85b2a3df06fc8ef51eb980e00e48e2852d183a11141a287790dee1e0438d91ef238606fc39191eb18263fec8eb85f9181209fc60751ef980e00e48e2852d183a11141a287810e36307432a8c11180e47b407291eb18263fec2fc8c0f04fe302411391d4a3d7301c8f58c0709de13b4148827b1812303c2fc90010d5e116c06a8424a3db13bc27680c1018a030c60d8c0f0c0610928f5c53d0c4e18a435785f70bf2307c60d8c0f026e031413d80e6a3d31abc26b51e389de13b48f151e7884e113c21c8c23183647962fb841ca3c7033c20f51e1866e3f6a8efc53f0ff547760df91d723b7073c60451d98d6a053426d51d7844e3ec28eac53f03be06428e9cc1720aa302a8e8c03b0072302460391cf844e473629f9092a39713b427891c98b320e4a8e3c4eb09da1ad426b51c589de13c41b4836f237e305a8e1c52d09de13c488d8c1720aa302c2a3856d23830da48dfc05506c146f61cf83a9183146ee348812b05ed46e6115809ea36f0b5c198504b80ba412a33ac6df0ce93f9606185ef050603947f28262a36b429c2b551b386f214b40e5c655039615b28d8c2050b7146be16d8200a35b012c0d151ab8aa21d028b6c06d074645b2394c54f06c5062e10b818a809b013439451a9880e1e4600583588e97164c035820f07221e443a5870b0e7a07c4048824d04ed46861fb84ad2341469e35a919ca34b0a54099843aa3471a1425151a1894612341d18bcca33f12345e6519d8b3608842dc4f918b3616d20c5c29102663e440c5519b8b320e5a8ccc64f0acd465e28a81b8a32b16941cc519389ae04842705191852618623a0c2a903751bd63a086f4a31f0aa4135518d81fe11e2873c64721cd462e286850b07660d8c00d8396a31301541b351878076062a2c5c3150b15461601180a08dfb070413b41ef818603920f6c0230139067e29985ef031209843a98732833b07bc0f68173033a067c37e511f8d6208ac88f5183818e17c420451818d5e45fe29e862aa23f14f42cc85b88eb314f488f472f84c61d64397517d8e3603928bdc73f034545e600d809ca2ef0d147f88406a2bb14dc8ae51758046099a8b9c0c1207145c63288616a2df0054011809aa2db12341c843718a8a0dc48b5c5d90ad545a62a2856aa2cf17a42ec80bd13c945960c4907f0685458e2fb8526a2c3052c04d515f845a166c101515d8bca16028adc5931f8e401a8accf7d03e5455e28a85b8a2ab14542d851538a3a))) (q (q (ReplayFast.packedGroup 6 0x10f48f687770f061e343f583371fb632540bb873117b613ac278838b17d91fae276845919c212345fa478d89de13b428285eb22da47746704401806a14b4275844923da1ddc3be87bd06a60d8622c8bf686a7112429684ef09da0cdc7ed80cf084a17ac28e850f0c2a185c34a869706c20d4c0b882810e6232246428c8f0b260de46398567044247c21b0c0471efe424c0df9101044e32c21a9c52d189a314c6228c4906f205dc2b387310bae164c2d982211885061e007835109de13b46668ced0a5603b40c38427006a0e841a387790dee0d4c66e83371fb6033c6488ce3084a17bc1bc864f2202143c82d81bf05021fac62a4353801e3ee40c3c03519da478c66e85ed06a214ac666806d06a610dc1d084ef09da13c45e58bcd178e0d1c200838b030e1dda1a9c17102ea315463f853f043a424a076c4ef09e2151c2a28c6d20aa3302007c00f0f1a03b41a94049809213bc278837d06c1061e3c18187071d0d4e1d0803506a214b48f28cdd00da13bc27684f1199e2f2c5e68bc712060d1c1ff840107161ddc0c3c6f10e6201241a98186999f479466e842b19c503b63c686cb199e33940764f8d89d613b42598bd899cb479421e8cda81db0e8c0764ccf8862468263ec59b0b651e368f28cc9199a0ea421880ed89d62f3a007c08506a20594213800f187630cc0a983a300da03b4296803523da1ddc3c0870b0e7a025409c8c2f18fa08841138c290f5e3092076c00f18660d446728777187602140b2815306a23e3435882050a7a0e8c213831f01da30dc3c68c2b05ca1e861058c288f1b123410291830f421e348b684fd199e16ec01791ec99cb33947c6c215185d3396102808502ca054c6198c7d1875333e1098c24994b12348c14c7d8d621e7c3c183a3084e0c7c0768c37091a45b48c1859318560b9461440ed8d6214f421386cb09de059427683371fb617dc17c8c391ff605f42cd852d006a0d1c1bc864b0a4e16cc3bc85430bae020e37b8566801f0d442138455199e31f403581750106338c66e8ccd0b2614b401a83a1068e1ddc3c08f7d0f3e03b46778c91018e17c4203800f0e62119402481878a863f8466040ed8d96059416d82f7201e473c1078c5481070d442138455199e31f40358175010a05940b580830d961b143678ce51992332c296803507520d1c3bb87810f3e1cf47c6850501da32242fc8cef05ee473c7fd8c4d0ce6061c15d81c5194903b622a8cc91996109c0638407001e11940248cb91fc20ccc28d80ec9f1b1e7c7be806b02ea3e346778c89018e17c4203800f0e62119402485431fc232e27c6c6cb02ca0b6c17b900f239e083c6264ce58b260e8c2968035068e1ddc3c08f7d0f061cf48b68ce519de32347c687af18a13e360cb91cf040a32b416e900699df17e4675c0cd04d93396365816505b60bdc80791cf041e314263ec6cb09de05942788c7718f231f463f852d006a12341bc8c810eee1de43c1879f0dee45b48c185010a0a31cc20185f9019a09b423282f718ea473c7fd90551886192c62d8cdf838a404a667c53d187a1b141974cc386f2338a65accab04f232966328c9b1912324e154878a98af14f461ec6b1233930860ef87fa97d314d48c34ba189da13c43a646578cae1ee63ed87b8880b1bcc3cf8407080a140c1c2835496eb13ac27686af09b92c6e025854906ad1f762f884068df31e8c37c4429844a3ff21fdc0551fc10d461a88b1b19c90d46672842907f6109c1a88c212396333c5f484ef09da1f7461e803916ea0cdc7ed8451192633ac061839f0eea1e0438d80e504fe47425bac53d0da21b1427784f119be116c23286af198601547f083610a2a0df42f485b08fbb10a41fd842706a230848e58ccf17d205a427786cf09e2115c22a8ceb224a337c1cf8c57091a119401d8cc3068241543bb879f2306324c219c78b021e0ada214c3fb084e0d4461084eb09da33bc2148ceb0a6210cc0a5845309ba449466f8ce50d2a1ad462b85ed163632d401d91c305263ea43be443399de14c41fd842706a2308427784ed187a10cc3ee83371fb6324c67280c320722c6e8e0836d19851f7622f83fa8f6b142c8ab4433852e4742214c4ad07f60d4461091cb199e13ac1cf912518ae2d8c6778281192647d422c43fb89de13b41fd8cdf066e3f6c8f1841f083a47946498c3d0182007428b85eb19de0a0c7f08cc3085233ac22691cb199e2fa42788531073e40e41a58bc688530a0c27584ed089e135c26c8695025e14c430c90590f690fee1a88c2109d613b41fd8cef0bda10a467584d709b2471c34a812f029632d42988437187a0a5401c91eb01d110a61fd8cef2396333c246843317410fee8e58ccf09da1c54675848d19ca10a41fd471589d613b48f443fb873e2f321a8d1cb199e13b41fd8b1b19d60e8c1a891e519be12342188bcc86a300d48e58ccf163633ac1d1806d17d213bc27684270fba337c19b8fdb08aa324c61e8177018604d407087151f1a1bc43be834123820d4466147dd963602140b2902f084e00d48e58ccf19d60e8c5f4816909de1b3c278848d16ea33942328cc320aa47041a087770f3e460c649878b0bf20adc1688ffb0fba04e465a4b7587ee116a58dc6af09d613b426b87070d5e14f45f4816908a2337c672811108ca330c02a8fe10a2e1c4616b86248e0f1abc27584ed08ae) (ReplayFast.packedGroup 6 0x8ac8674cb58d96059486c82f71fa23fea614c78b05521b440b58242974b17e4362832d0c2b1b143678ba48343023c1a886c50d9e30a40d091870e0e18546518273050a324465985f9174b19cc7fd46158e0e00ec2848cdd0a5e14f4671842b068a1ddc3c0873f0e7a185435887af233a31fa30ac70701da1b2c0b28cb304f23244677878b05ee0a7c154859b044601d40ff919118d9068661483510a5e023c00784ed181a44d48cf8ba50c2a00ec21883450eee1e043bc873f0e7a1bdc85c91c1196a32ac0e2827904ee3224102820d0f1631dc14f859b00ea06840ff51c189da44d429e86b10f5e467463b50b98c2a14bc0e88273050a15b46448cab0c9642e28cfc5090d8a1b3c0878673193e09cc1428c8d217232b28c8c1c5034308bc0d04ba5891a0d445d281cf091a0e7c8c84405880a1e463798790a32313b40328aaa974b13b41cf8ba4a31313bc27891be886705a43678432985330a48ff808ea2a310c41cf919e985310741a8852f011e142429e800f09da303489a803b03121ccc39d877f06860d1421387070c5217ac614839f08623322614c52f02e203b46668b6f0e61142622a91e2883b073c1a8408fa2ae003c1a88c07184a023c284841c8e5f0aa413445098a5e023c01d85090ef21bdc3c0873d0a7a45443d78c288a1313b489a8c3306860d141cf84270e2a30ea20ecc3f231213b40078c07226a30cc1a89157184a14bc0b88bcd00761424286850f083a0d143bb87810e621cf48c8441d884e10dc20e8c368a13309401d8c3f231213b489a8c330a5e05c45e684ef23860d0c1a2839f084e10dc61d8c37238e0cdc7ed841f185e30ac060829316de142439786f705ba47025b7c4ed09e20e241c38b6ea38713b489a8c330a5e05c45e687770ef21cc437b85932383454461451a98a5e073c8b551518a5e2f342cd8223039e45442da51918b2630a411180750402073c0c482810526464461551a189da13c403b839aa3230b94617518989de13b42f685ef186e47846155187801e30328b3c26b05f1455e0079125181942b622891e4a1570de488090a7068515a60ef8194832f17b430b408fa3820dbc618400fa396003c0478569032d1dee27584ed23b115a61a8862f0e721ef439d877f0ad200cc2978ce509d613b438391c709ae1a543bd8cc919a232ac2f68437232115a61a8842708ae00cc2978ce50ad23eae3c0873d0c5f00cc29782131f5515a61a283790c5d065e01a800f011e13ac27681970ad20854624814d0d6a13722b4c2052399065e007808f032e15a427584f121560e9c1d083f1198d42ae80783510a5633946288c4d086e01b48598347215a313a807c6c5239e0cba7d4c3ad163515a600785d7032e023c1a88fa90742313429f804719ca332421b86150a56332c7bf864f06f206fc2b490a706893ea60078351032e14ac0478fa9189a473410e85af18ee01ac8554fa9801e1b141a881970a56181c367806d215616bc7d4900f0cd62c4a7d4d1cd011d065e047800f06a23ea43838cd118b201b40cb852d074242ac2d791cca15713ac27684d709ba109c0978347215602527d4c00f011e065c7d4870719a1065e102821522ae40bc0cb8c48a2af31648e78cb69f530e8403683510a5a1c1c8598cd91f5242b605e90ac8107020c3bc44db825e1a5426d50b389d613c41f850938a5e09da82cc52d1f5140be0a684eb09da115c8fd500f8c9e314a7dcc59b04013ea61a18f9f86f20ddc66a4ce588a6478a600c5930e611dee3bd835097eb151c2a28bed988241546254bdb86f2416a3bdc62f0e970e841bc83428c5f332c6748cdb086e32021d1d0ab0685023e0078c33011e0e8c61a83ad186a0d4436886c509e2459a1d1c0850e9630e41a883a106de13ac27783a30c9e30fc2288c3708ca2f5a1d1c03506a214b41a187790dee2f3427584f1238a159a055c4eb09e20fb2047c00f0ef60d4461891c118660e8401a852d001e13c42779055184e2f3421383470ef21bdc04786af039230fc2b6864f1871023e007808509d60594276808f02a21372047cc33074200d41a8852d084e0d1c3bc86f70f021c2c3bb87830efe30c48e0800f074613c42779055184e05cc0368bcd180213ac27184ed17da1cb41c7867d17b613742b6856b025e1b6c2df808f07aa1de437b87770e7e15b431787bb0f320ec405580ad03452f6e0df81c517b52fb66188593185213bc27891a70a1646221d1c4eb09da0e845ec41878d6618aa007c00f030e30ec1d18c3297b7475c6124bcd89de13c42a38545184e415461843a3874630fc1a886c509d61b3c61c866b0c9e2f7a481c9030ca2193c650490399d2195465346f989d62ef230ac4ef09e2151c2a28c6520aa32e21d7d0b3075d1006282850123510d8665280c70df1061e367800f0d8a19ac0c3835112060d84328864f021e32821b0c0350a5a18548f687790dee0d842004bc789de13c46359055197d240e1a889030a8e15143c6490386a233a401a852d0c2a47b43bc86f70d9e1b1433584010caa1fae0878ca68c2b112421e8ce886c314b427585030a8e15143c6861508920d8230ac03509de13b427883371fb6478c21391ed0efa1ef430a86170d2e1fac82a8ca9190e473c1408c4a8fd7318462e91cf050231023c6c4ef09e231c482a8cc488030ea401a852d09de13b42008cd119d2)) (q (ReplayFast.packedGroup 6 0xcbc154816b0cd9138e15487410a2e1c5a10fc3cd1569067e0cf844f088a33a20cfc439084e47942228cda831713bc2788bec82633f9c803404d89c60da40cf855d0342087c0988c4b039e138c01d8bc706d2062c654852f18c6013428b8445068a450c3c0828b04fe1cf462f91c10f5e0aa413482e518e9138e10f84e3015632ea0c5c21f09c632ec27584f107da087c0988c4b0a5e08440e78c630316076462f8285030a1cd437b80ed06d215b432a8bc68317087c0988c4b0422073c0c590cf007a14bc631805301da13ac277806706d22f1c01d82770e761cd43bf86f7068a2af48094131843e04c2271c21f0f1a32a42ec86c50792157436885e918c6067c026851501da4764625852f0316073c10890cf234232e4284808f0522138a284c17109de13b42788509233e1fe45b98b81170606141c583ff21d91fe613c82852382324c62f478d843e176436283c90aba1b442f48c63033e013428a84ed23b2312c0e7878d001e023c8678509205e46848cf8cc1197212345618b83035e07643c58c5f04e647023c6c21f033e318c8ec8c4b0d8a0f242ae86d10bd2014c026851702d6138c13f828b2382317c15481d90e2f09a4336c2e50ff1138e2ec84eb1709062e0cf804d0a2e1574297800f09c600dc0c5842723ca467c2178bc689c713bc27680c1018a10948cf421f89de13c482a918906fa319c2ec84f109de41542718c41178e157410f808f088a46241b4852d00720d143bc86f7009a142c076856b037e1fea271c4f109de41545e3855d043e023c222918906d214b401c83450ef21bdc1be8c6701da46a210fd18906d2067c2ae80d70341067e026851b0a32145407686c509de1b3c278855d0f1a14ac10f819f20aa01548c48bc70cd60da432784430cda1c5c06b915709c631048e0803b0502416a38bc78d178e110c10f84ef09da023c22f80391fb6416c14191c08cdb13ac5fb44e3801e455c04790cf188200fc06691a102e200ec0168c65068a01d43bb8c0118b5087e27784ed0bda17bc8cf8fdb2381067e0988c4b02e2318c029878d0a56013428d85190a2e1454076855d09c619b4007808f039e433c01f819f234232e4398859318ea01d401680c1019a087c8e0466d8262312c3c68297006e14ac0e781890e721ef45fa44e38a561f3c271829717e918562b2861689c71ccc631852b009a145c2ae808f039e067c151c03b0311067e140828d2382317c1548f708263318c026850b03ae1fea026c6c50d9e15741fd8c63009a47048b98c5f0262312c8ab91d90f1a19b4147914a826301348e0917318be0fec2ae8131051a1852098c04d238245cc62f81d10a5e47d48cf83fb0aba00ec0c4873b0e6a1dfc37b8131219e003c05291cb197104c601d804d238245cc62f81d10a5e0fec07684eb09da13c4098874d19720e7465d83f107da175c1b4856a826301348e091f5233e0d1c2158bc6814b10e4640404d87f6318c0298c0301da1b440b5816909c61b3c0bb825d033e317c15a81bb037a06fc0eb8c4b048214bc13991fd19722f6c3c68cb5018600dc0c487330e761d4c38c87090e2e467c2f8873104c2098c10f82a3219e084c03686f116de0254048811502620294026421f84ba05dc03a8c05043e1d4c0bb873104c616348d74cb598c6075c625852f037e09740bb80ed0aba003c04790cf0a1201d48cf85f1180a052410f90d2980b01d4365816519520bd410881850e661cc42c6822304012f6e62f86c50d9e1574303914c833f0fec6318fd117b6067c62591d90f1a0a0c63191d90f1a14ac63185ef180a1d4c3e78bf5a2562f1a0cfcbdb01860a7c631852f04fe00dc0e78189033e1ccc39d878d0ea61c6460285f1233e1c5e38b91e497b7157465a40ed8aba150c2a3854507f62f6c04780ed238246440878c5e81db15742a185470a8a0fec5ed915717ea03b48b98c5f23a21856142878d195217e430a517387f645ca5edc5470a8a03b42a18c6317b62fd40eb87fb23b2143c3c6828f052a0a0c62f91d323812f6e13f828b23822f6c62f51d983ae44528c8c0ed0aba09cc13a9190a3a71b440b58c6319520aa41358269003a0b9412081bca38313bc27891c0a3a303b42ae828d051e4642076c5450a8e03b45e34c05853e0aa464380c304c1300e27784f1180a41546015117a22e06228c8d15717e945ce6318bdb83b22f36029874081db151c2a280ed23221e32076c0ed0a8a151c27d84ef09da2f6c8cf85090bee2f34212837922e52f6e1bc80ed17b6157465a84fb018a40e28e3c14b09b103b62a28547084e03b43c691e50856467a076c5450a8e1574216843f088e467c0768ce5011d2f6e2a28547178e2f6c8cf842b0a8e151462f855d2386455c5fa81d1178e13ec8a1c03b06f2450a5edc55d2386455c5fa808f0a8e151462f8bc70caa13ec281850923c61e34213803b17b5470e0b480d702214706643905518b9467e27784f118d2415465e51918c0e15142a386c50d9e15748c84c5f89de13c464c905518bd4646335911d178d433e27784f123a542e6111824321b13f460ec902a996b043c0474ca58a3a143c2dc4c298076450a5fac4ef09e22fd25d2c175041208c43ea41a1811e455c00783510d96059427685090342314460491350e0e313462a852d073e10c419f87770f3e32946228cef0bf21e2c5d28c29196a) (ReplayFast.packedGroup 6 0x45c61b180b3047945be0e981c71bf945364bb82571595452e02d81baa28f04340b651438506360a895ce451b160a0c7095101898643224bac97504ae092c12a8960a10301740dc42ad80b60ab2535c163210208f24d4c12b02420c7a4baca6b12ea091c4d44a6b8492094c53550f785ce09b2876caa104a6274a390c75f0e41436612f82a4a1ab39840e48df89f073e0c0b6497b9bfe36041418dea8f4b293c12c89888f131e24127825912f51e1e3a187871f7d0ab615681ba8f13257c1288a40828b01cc0a24471949209644c1437b86960dec23887a50f11433e3bb86f306b14206175807d210143061758200a17f1b44135826905ce42d6068816c96470c4c1364b21a17e264a3efcf7d0fa9176e2ed87de8f972bb4591860d1641025e0a7809e812709644aa4003812e000c049472986fe015439445db8f96176a855cfed07e136661418d98a13301541b1505da36a0d0a1b0c17706c1416e29690aa83ef44240fb503189ce4352345c6c90d1514ae2959170814b00e40524ff78a5a450a3a5c0350e953e3e01b8f8e9fcf12fc85a4db590a236d25c1c5351705320601a8c808df314b437c4fdb8a8e46ca7ecc03123493e3601a91ec9bab02b484c44938232124a3acc5351ba9114622887589ef31bb41984f71897a3e327b3c30521ed3d8e37087e88fab05d43ea47d182e21f42633c04118cd3b7611190d89ca7035c8ab445588aa40c21aec3e706b931be2768f78813302646374dd580760d0a428c24d049221426dac7ff048e200a65ac4950731011e0238ca1829a03d2649c647218131d62a5854d0da50a9631982a498d701d4038824098cf078c7ec4c618a3214442c04c5f8aa60d8a605cf6713b20f4c5e443d7981627bc1eb89d898170f741ec8bdc980b30146d982791b253016148827b1c35300e601827f052e3b42601cdd7050236ba600cc01050209fc6e54c019b5a0a5c7654bf597ea3b7414b8db497eb0a0413f8de680a3078c0284bef8ab23d8c0dd4bed82f60ccc2ad81928537097c14d4bdb9baa394c14b8f48978f01fc24e8398970700ec9014b7380ea08025b7c6dd0cd52b0e37491b685c7044c0b182e28ff333448fe8c828fbb07548eb4717852e0a0c62246f986de41722aec22301390d26026855d06de0d240d045098e9a332a1a9c46522310d261a480d7013205a43ee4349809a14241a9819f06de14b401c83450ef21bdc04c86f920721c5c8ec83488e2f03b413f91a919151be606087170d750d2602683490aba14241a983830132014c0cf836f0a5a00e41a287770f3e311406182750df114260cf852d009a0dbc04c8509191e030c81c827f23b2314a284c099033e01341b7852d23ea476466d8c53018a40e4145850919410d4e1a980aa8fbb142408846f98df2311c38b81d9002a019a37cc27f18a211943ee46bb818a030c646466d89221aec3804401859604421a9c19f009a0dbc2968039068a1df43d4848906a642b40cf804d06de14b401c83450ef21bdc04c80ed09d613c423286f9238a15aa1a9c19f009a0dbc2968039068a1e0438d80d7013205a427784ed022201948ec866d06a60cdc7ed85f70e2e030481c80e1044a1fe40e7916f08011fe6026819f0a5a0dbc01c83450ef21bdc076914722010d4e04c819f007201341b7852d068a47643be87a901ae116c3fc835308ca12223fcc4eb156d19b609780e10182031406187170cda323238bc4ef09da17dc21246f9a3b20d4a336c5f9231d10ce2fc8624880b3fdc0734401981204d462a4353839e3142112c225188a0a44642422584fe09ec624409998d60264026837301da1b14367855d0a5a2dbc1129157011e31040b8835318d2478c22a866b0cda1be21a9c46508560d143bb86f30f3e100439885ed0be231c42198c5c844b15745b7852d013201341b984eb09de067c1a2877d0f7a0894636835318d211945db435389de13b419b8fdb215a2b0a112c04d06e6026427584ef176e12b42ae8b6f009a0dcc296819f068a1df43de87810e36035c27784ed08ca31a419b8fdb0ff2317423080c3044a0d4c09b8c61207209fc2148c4086a7030c0704099809a0dcc27784ed0aba472c2968717084e101419b8fdb18ba2dbc1a287770f021df43bc871b0f7a1bdc1a9808f227631c48568c6d01860264112cb7318150266276840509de0cdc7ed8c5d0e2e109c02683730a5a15745b783450efa1ef48e587770ef21bdc1a9808f227631c42fb8425018642b4011801518da1e0438d80e1207204bc09b827f013231841128c4096e704d4070435381da339422a8c6d18e219b41a94b6f807200ec8ab8c40880b31a402684650e2e109c29683490aba0e0c8e58c6506e603b427584f116de0fc42eb84050eee1efc1a28567007206843364b6f809a11943c6c4eb09de2f5a38bc52d23963194026837309de13b43c68c0b0e2e31b421e839f067e1df43de87f918d211942468bee8ff313bc276855d066e3f6c8f191e518ba1fe4047478d8a5a01342ae91cb18ca13bc276800f00621d2c1d0819f0efa1ef43c68c69066e3f6c8f28ac398ba1fe689d8c708f1b11945e547178a5a01341a4855d07060dcc07684eb09da13c41f884d90bae04bc0a5808f033e00e41a287810ef21c6c37b85670cda42b407080c518d119b6638864f18d51426362805303b20aa43a0851704d2)))) (q (q (q (ReplayFast.packedGroup 6 0x27e635785b8934b173c4ab888320f6403427c85c90286161c16581b703221c3c908499995a62914126897e92af220c83d85cf15c921464fc8ad68bab145c28e85d48d4313a4249867f12ad171e0a185c70b921a842e7899910a1268e4c58a51049a2b724d0c13d20da4052428c5c90b8e173c0a186a110a240fa4cdc1c11b3d107e26a841e933321cc126885290a32144438498993122b6a2edc6db0c1a176a4b0c5950b65255e3d686bc911b152c2c048878b2a16d2341c683027922162eb88838b9e1b0c8398788900b006401380a08fdb18443edc0df011233f2237c7db08de181c87247e788ee149a2e7c5cd0b9e050c2da4477866e0ccc23b47df82fe0cdc30185268fb3223444785268faf221444385268f4f1b345f3446f8c6a03e436486cd0f4e1d8c23747b78506386a3d2cb2b090a2c923ccc7df0eed1d766ce81c11b291d6e2af856514ad1c7e36486d10d861fd4387d0d5039e1c3a237c46f216e0fdc12e86048e1f070474545db8bb61962206c40d20111ae635986268d432014401852687972c8459742df8f4a2c7a14ec485069602246ab4299817205b2119c25f0c660a64119875b02ba1c7a119c2990eb61d743b587d905c21ae432c4143828616ac3f3414384661f9c2e6907b15861c3411987e720f617348f587e70b9a08cc16f8253048e0f2c36183310596172c287850d03061b0c19782fb06620aec36485bd217e269c4ce89ad133226842b286d70c1a0c8c31984e90cb21f5c3ec910f0f6e1d744cd8679053a3dcc4d289571352037c17c89a303fe02042618142879713e44d342df84661f9c2e6907b23d61f9c2e682330d860cc4165832f20f6172c2de870f07963dcc8f2824905f61b5c192896d12ca259c274863303d619ec12f82de8cb709248ff43cb8fce08cc2e6907b23ca08cc3f3870f04921734441907b0d860cc4165832f05f60aec2e585bd0c1a47fc36b824920f625b44b289530c6625ac1e584c10d421fb43f787db0f32196c1b6907c8e1f173444186c3065e0bec19882cb20f6172c2de8a6714be29bc27486330dae183438789fb1ee647a4530470fa0f6298c533896120f629bc30686d7015205bc04383d30e1e2992441d07b09f247e238fc76105491c363868253048e26aa386ca6d049225da33bc6110c1a2aea119c7e70b561f9c2e6907b1586264c3f3907b04661c3452142338b7a1f9c2e685cb20f61b0c19882bb0596142c0db920d15be1ee42868529049a08cc8648669098617844c1898512fe261c4c683930aca066c1c28e7e84670c945968b05162e220c57c91d324061b5c2b284e9015a18cc0cd86590fc21f5c3cc871f221e1edc84b907d046619dc1a6915a8e1b16f43f385cd0b9641ec361833105760b2c9068adf0f72296c5268a55149629145248e810c663f2c4aa870d12bd1ee65208ae115b22b4c5688ae715aa13a419186330dae18342b290c90cb2130c3dc4adf8fce173483d8ac3241a189c9078adf15d22bbc57a8a4315da484a56fc7e70b9a41ec561920d241e189c56f8b1d242209344c19213849a1f9c2e6850b20f61b0c19882cb036e15944bf819b1d22178433452119496293c19c8a48963b2c1458783391639483e56b8adb06722b5256fc6110f951ee63dc8adea41b13e4572cae514a9482e5268a4b1baa294a5f3c0ff213211f24fcc24d130925564aa89f8931326241268a4e942f285c52d4bc580f207fa5dacbc5176a18445af4b6997ce18445b44f1f9e860dbc78f509d892642746ea52098c261c8a903c60d14e548163288f42a4072c1458b83cb161d3a065268a4b079629226facdf51d012bb6306860b15d93a0672a81c11d0137d60e781c91be941862669060a0cf1394833470f89821a8438780be94230224508470d811205bc05386d70c1a480c32d865906e60ec438680bea40702240b780a70fc21c4c05f50bf84d642fc011801d017147fe4ce824712d147ee08482b8a3f325cc8f8c24914d147ae8f58253048e265a8f5c963049229728f2ca6f049225e2572c98f049a2b82507c97d14860934568499394b2264c1268ae492ab25541268a0e942f26541268ae68fcf1b0c19791d10fce1b0c83991dd15891f9e8d691eb0fce09548ec47e78f12174c3618331065e1f9c2db82cb0a7e14dc29e850f06260fc4134810f22551f9e8f287e69413285c50451ed9b2e084c67e51eba3a23fb28f4c67b221e1a62833c32320cd479612c897ca3c738341058d14942f285c129895ca3bb27bc1298b28a3b325cc12b8a54a29b2c8412a914ca257300c2ec8bf597ea44ac8ec8e689807300c72b8d8f0506385a571cacb04a627d2238c47104aa2b8a8ecc283052e38728e9caef0c1a2cb28e8c5b70d6a43223c3c78723491ee633c87b88edb084410a8d0e85bf1db416f51c59f5a16da895cbf51b293006600912aa38329ac0b651b780760d1a8d9c12b0246108a8d7c109056d45ee8bd8732a35b1b0c83951a1807646821bdc0f906f546962a491aca1ef034c87b474f8e9e1cd413b51a1a2161d62862c117216243120adc07521a5050e4d484a8828305040ad8142a33f183436c87250fde1a828c8c3c91f0945ce0448a4a8fcf45cc53f46998fce1a628b9ca4304ae258a571ca4904ae25a2049cae304aa024a571c95304ae27e23c4c9750f12295c4c8824d15c53f5e82a8fd70479) (ReplayFast.packedGroup 6 0x3ee479585290a1e0b6c18882e50da64034087900d05ae4324275864908c6013c017864d0f861c3c76847c38e1e2ddc3e18a7714f72fd41b78c0094ef12b4391896313fa2a0c53b86d709860c3453d47c3884e18fc0778a828c9b19345aa8b0b15721c8c2438eac8c9b12b421384c315d21f0c7568b0b0e46258c4fe8a7b0c9a2a0a585cbf506e630023e1cb5909122fd460087a90c9e15143e1856695d32ddc7568b0b15d218345844ead9d5a07040e790609e7f06ec15680b302da09041758fb888fb190c23e4f2b85da431a768caa3240e2a925acc72316be28744d78b590c9b19341864ead86da384c7f28d8a95732ae4077848714ed2ed62e68f8923d208fa5d9c5150a1a161a5bbca5b14b218345214b6b8bfa09a23dcc10f20910a7630687b916ee26cc14e8b6a96ab2ed431f8b550c1a2eca740ce81125a254430888c89d0318fc495860d117d35fe7c18f8897ab08fc12080b303751cde00d80af03763e2231fc60b241117ee2ff85fb0da511fe31f86d30bfe11fa317cbd516c218345e945f58dda13ac2e685f31fda4034358853d1ff618ac32f90c90da6130c2cb85f50d25096e7f6900d0b9a08bc37685d7235e17a41f583e90fba432439b87510c5e096c6bf8d79039e14bc01d874f040e34b48d383791f5e356c8b487c50efe0d14222810f23d9096e376822f235e17342f483eb07d240347f687dd0e6e18bc2eb825b1eb63cfc740825b1eb6084c019853507421d3c58081bf03820db47488f2b05961fdc82a4e818bae08bc12d821304423ab43ea87490efe043c6f38535088a3202317cfed21921d447348e4f0c5e34523a8c22b012d18be864862f1fd91cde8cd80cb015e0902317ce6306f21d2c1d087771efa18bc5158fcb029a3b445d1462f840a0884740425b842618bc0e787370ea2096a3eec5cd0fba14fc7c4823f0b364674189821d23d302bc100474f8e9e096a8e9c5cd238331ac83245f5a11616e22f9c5f50be61b4a8d7c5e50cd11ae633386b88c73150431546378c7218dc2935185973e09644e34b6f85a2407a30fc61f16dd450e67882831a0538068a18e00a10b18ec23e441b883612aa33bc5570da5047637790f281df19dc55c40eb81de03ac829816d023a42128b2c56117e92b3e884802d20a6014c1214ab98e462ae43098acea2b7157c53f4e7183820734738514d802e007c033513d89620fe47a94ad395a6121c6f18ed904fe398a887c481125543b628b8058a1cb142c28a85b2a1ab25f45788259148540ee258860b20750c360b7830d010e431285fc5a10725425e2cb85b2a1030c647f4507d8aea15e40c94f8b8aee15cc0c9434986920d42074c6e71f09038e29a8439018a3e2a002c0e9000a038a837c5370a2a165c3308582a0db113c5c4506186da39e23a5c52d0e9540962e2907ca02b1a14830440d8c7e10327fbc647235d3cde2ad9080862b0c5481243af89d20eba57ccaf917790ede1db8c5e8a9717742a54baf9aea0e8479b4af995f22eba7e3c1c51ad93f061d48d689f4b0db41bc83751e4137768248445085637727aec5370b690ef62a983bd21312cae0298b2a9e2b0e7c6ae4bf3896e2fca77cce33086e38ea778c53500764592747cd0b073a342273bcf151cee071471d4bb19eba399c0e28e8e843f087c5564b3d9762093c59e45558aaa06da775c5931f8e1f52768c4451b2d3af6037913c9d5341fc5f44e8b874238ba740c7d51c192e265f4853500762e2268ec5311cd12fae706844f1b052f9e062843920712ede5f4907f0eb12cae2aa81b8964b17b47e04b21802a461258ec5ed0c312c5e24284871245152e2a58b038a6e161257cc483176d2bd601c844f1f812bbe29a91a095db110c7fb499981aa117a3f3d0d109b91d7e09289988823104427042e18a7a10ca14dc75f05350a9620687e682bb0a940ae82e095cf02248374ae581120f3c6a24ae382fa05e41164ae18dae41ba56fc3cf17d52b761488dd695b73bbc3278ef095b33bac9028f4495ab16542d84107820e02fa446c5dd11192b4e306861113d52b4600c802701352aee1f28f8494cf033c22c4025802e009404d4a519a3a08c46944a4d8602289a520c36f22d1287e772836f1df1285e29e85b09413097c5c849fb9da209e472b49a59c623af41408f0a934735241d08f049343154c1b34999895612a420984e093273aa41188e88911b14dc4464989898212e45ec48018d921b4436188008b9f16741cb40738b9e2622038c07300e205b24c4d1ad08de25d436185df1f0a47e41238253134d08e6368823704724702238c47121d9255e7f5809e8e3f1b4438f8bc51f491e5e008801301710b9e06982e704cd016602c83628cb7196c3cb48859fd616e2433c553213120062ac81bc8fd3116c23085f70c491ee6306860b143d1e9e3e4872a8f2f26741298a628e4319e425c811713411c7e2cf81fc8277045430880df05361c8409d45e19002095c4334093812628222e3d14d15c511be561846e8b7b1ac4315446f910a26242e781430d8616f4198907305760b2c0c889570fd213d47c284c30792264c2e584f90f4e17843dc89a30b8e266450b86d708de12144c1824d149111be38f846f0f2e482a4c9c5cf0f1126264c48885910a2cbc2e7907b132526264ab8883134a13e42e7907b1312121c2418b030f4f13e42e485cb0f4d)) (q (ReplayFast.packedGroup 6 0x37ec0e9849d213638a2858c37f06fa37d41ce8df30b3241547e78e7f077e0e940e381c91c52399424e909b89e2451a73fcdf5074e0e746f98fd320aa073c0e08d1e9be737cc0e781c11cfd37ce72681c91be541566fa83a719fe40de0e48d12956b0f3c55a4e299ce237b40e48e28a00701cc2dc86df0bd139c60e78e709ffb400c7fe4fc1874a3f02801c39d074235a27fecf2d074e35827c6c6c10d9a17a20fecfb903fa01e41214ea99de21d6412a8ea89f070734614c53518513b0e334898e9343172c4d04e478c7611ea5b9c59b04462dca69bc6dd1a6d36de07e914a800b40dc0024dab8c8e47ea68ec2fb061e0c64500815d141933b6180825f1f9a43bc85b441d883a41522fac5f513050e561cc8395232d15de2bb8636872b1f0c5b383948937126c85f4ce385020a4c14b8daa99bb337413f82911d8533766e282791b6d069e0d3824296df18f45b74cd785a60ca209fc115060a04fa667c4b9218933363748fae998714347c14cc18a6e17942d84cb38a2e143c2c34ca386320cba648c4ef213531fe18c908c84df17f41374c6d8a7a16d262ac461196a117a61dc431187530f635890031ff530ee29a8f8c819f00fc067444d987611342208e629877399c2238e5e983f0c648114bd3a1ca3f0a5b4c313065d18be180815c8be318bc31f8b68818f031c2f84bcb874e0e847234ba38a42144c2dc4b7b8a5a34724aec42b088635ca3e7c5370b0616c23abc52d0a623d6a2c1c5150a1a160a3aac5190a22160a28dc51b0a26160a37ac5210a2616c230cc51f0a2216c230bcbcb17a612145d1461586963c8a20ecf931ee9098e31e901e8453046c0a841a38dea068a10dc031026602520eac5470ad501261d9839680871b14024804318aa01040c781df066101260218c55083a394c8ab835100920f2436886c502ca17a42ec8229044e307c0a98cb3017a04cc4ae4049883a0d446618cd704c6010c62a841d22ae00e41a8852d068a086c3bb877d0f7a0124636834919da42c45bd8ca303aa18640218c550742011460f40498da205ac27684f1033201240348395199a0e840378c1f217231fa10dccd7083a0d44296804318aa455c01c83430efa1ef43bb91cb199a1d5460f821b18fe01bc30b421b808631548ab835104363ff48ea86148eab10741a8852d008631548ab803906861ddc8e58ccd008201b430b8c7f009231b40eb8173843a063a024c04318aa10748ab803919ba05cc37880490096330230bc04318aa10748ab803919ba0d44076852d02ea164c3788731009242c46608ced00960d2230acced194642c45bd441d8086014462a40438a6a00ec3aa804309da13c430a8351083a03b413b873b0e6a1dfc37b8cc3068615ac2eb90b30e9a335c1ce8ccc8c2b13ac278861507020fb230ac4f10eaa13b430a874d1999185630b8cd709e21ca466085350076010c1ce83ad068646843bb8781037e1bcc39e8b1b17d231b40298551039a328c08787410c2a30ea3aacc1f0066010c3aa841d0eae0e0466b83a70a6a098c1b483450f021c2c05e8091228201b463f91fd19991d5e05584eb09e2335c30b8a108eab307c01980430a6a09dc39d877f04c6320430cd1cb1999098e2138263199e33b2131c44319c5010e13180430a7a084461e8cb28c2f13c466b8f9f06d60d443948cc08c2b09fc64840438086098e1038c7e8087010c1098c1e808701d48638205008632441728fb88087010c6768cdd216208142278297006e14cc7dc82db04c61d5c3aa87530efe1ce43e783450312186430b83690c2a06fc34a864b0f6a411c1a84043a18e081461d82130085445e29991171639010e60f80750085431e1088cb299bb03140618cdca16317bc2f68cdd992247d466e4d4b8d5e1ac46a5507987da00bc1f74761a2f609da34cc4a1093e116a0aec2bf04be19ec36b860d0d321d843b5815c8537097c7b380df05361dba83bcf37016e0162310c121098e055230dc6210c36149a830c5d10da53b4681f85e8825304a47684b71807a2dc27f8c31721193e0e28e862a8d3742c434d43d787ae3e0a7f2c1dd0b113f2e28791529f5f0b5c1954f8b8bee45fa7c1cba713a20f6c5dd4f3f92e60f6c5624eeb882a11ea1adc35b1f7a1b341e04ed1824a00b2756c6e50afa1b4c8a686889aef153c8974d378b963e2c369468d8b320e62095c12b20f11a26344868d0a4d2eb603f839896f70a3c2954b779fe20d1230ac2970c2a1f325b8c07700592d660f28066819f033c0164b558c764022585c22918cd17c62f882608dfb14d437e4ae98ff6142c8354ab987aa2dc253bc1751dd529ae29e91531ff528465d68ba68fbb16a483b47c38102465202cc05d00b11ee62bb85730a4d1cde8f18213040e34b20f6c01503d900be3769073005d19366ab836f1aed17d60458a1084b7096c7f6429d9a220a0469b402f8dda3fb4017825b8d6a13d2017c5cd0dda46bc2f483e9201a3fb43ee83eb0bea096c275802f211643cc1158221047e09040b180b300b2193416b82cb17de06ec3638ff5213e44045aa87370e46432424b87b916c20a745bd4737821e29ea077c0ef14ea258c5418a7113fa1c8c044872f898205bc570464d8bfa1cba02cc55b06c500be80682cb0dda46bc2e685e90f6a0fa48068fed0fba0fac2fa825b09d6175c39b8f3f1f1208fc5358059233a) (ReplayFast.packedGroup 6 0x462468f8a61061e27fc3cb816f159229bc54d8a8f15061bbc1928251014e045412f82bf159a40c4864835f2222127c55f4a61a11a3fb410fc21f15891e5e0018d1f00aa019c00a801323122b9c54a8a610dde40341288d9d21920d7c88891bf093f0d8c3cb8f7b0aae04b424f86d295cf000c68f8f37056e0154033803d002601048af89ff02de0bec36b8d9502ba29f486484ad15ce29d215bc0fd0596191c15b4d9580aa000c033803d002601048af86d71a3e2a244ff816f219212b45738a869a3f42044bc897312c63fb4806830f0596259c31789649a3b0ee43cb4aa58a9e411a4ffc9fd1a3a27fa506c11f22bd191e2ab8647225d180e109820b0c050ace16582b294032804506862f13fd2a46548862f1549333e14880e294d3155c31d912e90cf39c48b78e288c07435c6f481c91c15110624b8692882f2a9c5598a751fce280a20acdf30742103e20781c1206d103e68f81cf19fd0d7e2e5886680072b0c001410586660d7c8b18e4681df16542cb86d2800703bc082800306fa103c3348ac4881f041400184f9158e103c4b98055020a000c1be837f0b5a16bc27c83331592218455686d7210e1bb47f886cd134240fc1978a072012105417d808902de333c560429980e20a62207c37d06fe08a6039908681df0df43348105000603bc10fc97304a229a2077c10501de1b8c8408073047e2da40fe40ef8bae041472d80ef1b2a3e4c6d5860304da422c2db40ef820a0df4334800323b2396c082800306fa0dfc02a833306d2018c07f80ef021e0ca419882210d8608fa077d1df01de088411f86cd08f63f1410f85f72199087e3348db281df422c10290bb0cd20cbc36086c308f608fc88481f70832105c2078fc5044608a486684dd01de44ac10f84411e89396e08290bb0bae01541b38e1d8a1645526d9d12b14f9171e29a89a6883b378c6c982811b6504167ba82cb0ab636dc7ba81050563387415a4105883a018c7ba82b102090f2e2e383ca9c3b1b04198441d8ab601546db8f37015e3f8420e8e1d0481107679b8f750d9a174c039841d21163a1c165904c9c3b01f40b644419bae395c7a48441171137fe31e90fc889b11346c94dfd9c6a084c6a44c57a176173c62b4d9d85963672286c50d229137de79583270da53676840875e9b2b36ac06ac0d51f25315e065823e974b396421c8d9296e30a2c2228c28952f0c5c19449a78076442c1a2410580aa156c7f08f751e6e05ec199802d020a03240884961a176032a44dc0af00fe05b23afca7f159a2a5c565862f151518e6536825112ed13ce3598638893b08648ea449592ba35c421b8d7888df0e9c01a834288a3077c88a400386fe000c8f783e38e1e10ac21e844307c607240e08e5b1cca114473443e3877e073c7428e8d08a23a421dfcdff1bee11446fd4003837e477c00141e989c2137424a845e838f438c27040c18ebe1372001c37d06fe127406081e90392000c1df8e0b0462071c11583e304a611bc01e8fb509e6269a237c073047d071e0f480c103920dfc38781c71c52000c1df8e0b046212741b48e3908de2d9c0878fd31b2a37cc3ba8745174911be8468b4504b2267a1f1c46f047e2b5a001c1e90392030424e837f06fa37d41b48d13006a02f41a087770f021de43cf870b0f3a000c71c88791c1608841f182551d8521e6105887880d3050c4b04003817a00d402a8333042a024443c800300d201b47058139026637cc0be859b1cca365465a803f0f86396c016848b019a460c70e41e9818212741bf83691bfa14b419f87770f021de47be870b0f3a0df41bf8df51bfa17641b48c5706fe37f41be8df50bb20da40f48de9077e33fc01a80bd01220f8403683ab019637ca1dfc17d00aa0ccc01e8075044607b401641e986fe37f40e98e2901320df46fa836900aa0ccc0f4887919fe00f45b8824d0faa04346f98fd3077e44d45b3816d113604a25b8cdfd0bb20f8a43cc0352169030624e837f06fa37d41b481cf038239c43ac87790f3a030443c8e6b16e2095462bc25307c52dc61bf83691712315c5b88e7498af0a440878d9c96e3088423781fd05ca39bc1408c571d2107f62cd81fc90f31d643bc879d0f021c2c3bb8f7d0382073c01d8207216a347c7e98df30faa093c12683e2818312741b4837f0eb21e0438587770f0607040e7803b06fa37d402a83330756030473f8f811f9e37cc84d8e6b040e2e2485a8d1f16e205fc43c8e6f045609e473a50b5817a450284dc37f06d20154199817d1dba020468f90d7005a084c110803f171239d41488d9c9f9f3af47358edd1a3e084c7e74e7f875602dc1df80b1213503061d5849d06d20dfc3ac87810e361ddc3c181c1039e39c401d837d1bea03040118e7f016e0efc0878df31b3a3af407282911cd639d4858c22121ad39fe01183ab0eb21e0438587770f0607040e7803b1f0239fc84dcdf31d7a39ac76e90d71a3e41561028fcf817a01b40484e7f8eb21de43ce87810e7a39c40e081cf1cfe347c05e83e1049e267a73fcedd021e39ac6ce82070fa22e247488291223e39d224ec37f06fa37d41b4805506660e9c1d2839d1cfe37cc27883bf0b32415429a803b039e07041a28e8d1a3e1ddc898803d00ee3f3c3cf8e85091612748c18e6f02fe42d4016505586fe0df46fa839d1be6166473f83bf074a41547e790b11bfa))) (q (q (ReplayFast.packedGroup 6 0x3e5a0aec0b70c8e422c0108519066a0cdc14f815d0226045c08a88e509561afc3649073065e06ec831464786660cdc27384e9231a245a0aed08b02de1f5c561864701ee03e43b288531586209c182894502ba23123b2c333066e11e447146478a46144431283230e02057c38e87650ee2191c47688b706163fcc09e88e101ae40d2323c6471192254415f90d88c8f1fc47b3825f0e461b5c32347d78646422c0b7870301ee03e44298ac30fae2304471862f1269214e30b8936904f2b0c07c80f71fda0bec3eb88c111c6057449a47d786660cdc23c42e38a46144428f851905c6209c84187d6904f0a6c17188530a46144428f851904b2222c01787d685c70a6c171802f104e094c4314827a0f60b8a409c335066e236c09588f685c70a6c17182572106250a171c2e30535203e11d86e30d6a0cba309d0e711990a6e411802f05363fb430986b5105d184e288851f0d2a16ca14dc8231fda0bec80682bb005e209c37780b7103243cc84583190ffa204c405882f13fe206c309829b0596203a4ffc4c3102e410c40f45e19fe23dcc5da423b847617824d4ce6704fe3b6a4cec0650ea9178686488228477178411d497786523de4288851f062e16ca4b8c31b204517862f08feb12df144428f85b88bc33fac7f886188477009c00c809b04750a7614e8d7c85c7094c2f0423b92de02dc288851f066a25c4171876b047616d418c8fed07e2129442480891aba0e7c6b5423b8dc616bc4bb875f00560084013851f0a322ed4100812d03763fe40b5816706620abc11d49778d4e42323b5c335066e468a171c5110a3e16e430c908b0b9a00bc84682fb10920b8c47344a5879e246a171c0b7123602240b78335128e130409f867b1ac61c741c2876b12720b8c252497192e21864017890c92e325bc42e908104a621ea4b7c96f0a22147c2da85b90ebe2ed40ec8f7892df420483d86188fcf1f9c2eb90810c311f9e2eb85110a3e16d23afc6e316d11a4e42484bf124d04fe044813e8ceb10ac6af44c7898e0482323c305144502de2e98333066a02dc1e3463b866e187a23bc63b08ed187e7a684371eb1185e19983372319155e2e583c0824304842524423897612bc49f43959142094449442a59fda249a137c0b71ed107e6846861883eb0b443c941098eda38d2024c6ed211a37dc19840038212000c024826f06be46240fa85150aae156c5da86750f6907d6024800321321a4c85d410984de000c02481f520ee3fe42ad835f22120ccc3ee861703f23dd4323861f021241d402c8055054a0f0c7758394854b0154033803f002a088c1f485e705490f8e376836385960cc2152c647231216b42d78221141a0a9426b8fb302b204b20fac26f00064624024835f0c2e108c85d805506c60f8c0b38f5f03ea1bb42ab89ff0da616bc1f68ff509ea125c23d4617a09642ec8df442380aa019c00a835f231229a437286d316aa03fc2fd861720ee02dc7af872906c607d433584231f1643447fa46179f1241d430b8f7484df000c13786999586162230fc01316a109be0018049094209bc8c480550d2642ec1f191bf06c6317c0b18517047e013c00a803f0d3207d41368dab0ebd108e342861f08451d7e0fa85170a162b0c840875f0c4a1f9c37783f31b651f9e110832e8d33000c8c4805500920f8c85d8c5f047e0d8c2ab80af0d324184795832e8d331b8c872469380aa000c033803f20963dd408484008c2f2d54743904e8c07180c1498cdc8c07180c6cb827d1b09180e13d82951c3d12860208b5087c742ec62f824287731aac35286d2856f1f9c270426f800609bc8258f7502120154033803f080109be02480032312015485d8c5f0486058c027803d0e1e103c1f783b882a338e40e48dee8093000c8c480551e6e019c01e803f00820544024878915862a9415b840f10ce1c3c086826f1bea0dd405e89d3076f093c4ce426f802a004c1db8d1d02da103c13782ef9fda0fd2137c3e310ce420418b830f064e04b41378ac307ea0fbc535910107662cf46f9837907422fd45b0404982a201540018067008200fc01e80150026453479b918906be0bbc20788670e1e0434561908d210e34740b680490c0621441d08df3093f0ecc8cd404986be0f8c84386ed231243cc18785a9025a01245068df30aae0e843698699094211ec30b43b99bea0dd405e83a713990bbe00187290a9e0d7c8a691890666411c2f285370bc629a469b8f991d5a03bc34582ee82a32b0c0a842ef9fea1a4c89785ff16a9054602a800300ce00f400a8f3723120544536863912ee1c345658a5906be3fc437682b714160cbc3918a8d061e088454c826f1562097c0448d17046234820a8c0550006019c01f918902a201cc3c486ed065e27fc54d831106261ed48979099093e0ee47bd89a905de13743698c3d08c211cc547897912e240ec4b74a9b800605443c486ed065e01cc8a6918906662a6c35386d30aae44bc6489056953705443c486ed000646240398f37056e0154033801504de27fc1978041007e1ed418f912f2132127c1dc8f7b028e30f42308a8f12d2258c569896e951f47c452a4a6193520bbc7fa4a0d8b5a0d7c199912f0fba1a2464849ff954a17a23cbc6eb09e9127e888909882a301540018067008200fc01e8013093e0c5c5068150893f000c79b82b72102015403380150026) (ReplayFast.packedGroup 6 0xcdc22d80f115a107c619a8337124a1dac09084a3125a1afc27a869281cf01bc1b483331cbe3c941b78f57007614d41998f250042009c28f801900ce06fc0f281dd04ee3bdc7448733009615243b0873f045e264c0d28203054208ec76b406f804e01bc0f881f906120b741c5831d20ca08ac0738f0e863b048418e90c9128e12d449c431d8032009c04e8121066e3eb418e8939095e0a9431dc0f108b50e2e09088c3071612d44648fad11890e2e291851117122314213863b1f5a18aa16ec30903f2052c16e88c51f5a134437388be855302a415488bd016e224a16ec30903f2052c037852305ba1f4429a91810d5e109c1c589a685bb0c240fc814b029e01bc291802b0a22370c14b828b04fe3c4c76f8ebf0d5e0b7431246e78a461444213862b0ec90c260fc81f10a22147c19a83ff0dce1e9c35a83088dcf07c441d81f900de144428f82fb0dce16c4382c5e7065d1b9e17d833507fe135435786ab0dce0a4c45f8765021e0cb2373c335101d07e60f883370dce1c1422f810f15a220ec42c902303f1216619b845f021e1164288851f0d6a16c42f3833090770cd47fe47058dce07c4037802b004e006407a8765117e23cc3e8809b066a0ffc3d386b50e091f4614982911bc51c16288851f09c213e42d846e783e2148c19a86e715a246041ff46e783e20cdc373845b0e0a148c3578ccd21991e9e19a89a28e0b0cdc0f886e70e0a116a396c4f90c311c1629185110d662b0c31246e7804e006419a845701360ffe42c8bae83e301bc0f8890d07fe1c1441f88bb05f6148c015851100320cd419b86e7120a03d431580df023a1acc6ef8dd922a2373a373c607107e23bc2918511066e1cb422d84ad099e130c48986251212139433c8117102e05bc40b8477120e1b9c27c8abb03ea243c48088cd201602a419180f90f4d1cb6291851108ae40cc87c862487ff1c1445d833707fe1cb4087845e8e5b00ac00c89050e3303d43b24705862e21ea1ffc52300560cd41ff828d04e63b6479d826d0eb20b6c172877710763aaa1ffc52300560cd4382826d0eb20b6c17287771efa0ffa382ceb905023bea1ffcee9200e3a6a0f8c06f03e21d643c0873d17d2148c015851107fe3c4c382862b0c4a1c6422b8dc304fe0a2c75f82dd1dbd1c6687c890c8e0b0cdc78683351e0a1abc787876b1ed90ffe5f4828d0fa23b7c0878dc2871706fc14882850042144428c8c05206a36f421987410cce366c0e28de08553029c40541f1917607c415442dd85a209aa10dc33704350aa643d883f0616244c089889d102e16bc128890e83e301bc19a82a903e21d643c0873d17d20a141488ee9021e373a154c3370eb21e0439e8be9050a0a4410dcef3021e37620f8c06f117605c4291802b06660cd419b828505260a440f88c051b7a372429a875904da09ac3bb877f0256439c15486f31212241c6cd83ff0a922c6c1c5872c83e3148c288833501e2043c30b89051df6241c31583f9202a2422073c28505223bdc0878dde80df039c43d80e703e21c6471a83331c820cdc72c83351c96147c0378d0f05ba086c19442dd8e0a1c2c3c18781068613f4036838f22da0eb472f82dd1ca1086e19a8e4b00da086c0878d9280df01bc1118e088e3300e46c986ff821e0ca20f8c06f1c12088442f406f81ce0cd47258523005601bc2c986ff0e9207c480382db04da1c6245ac02b0032328238cc22f004214641188df9056206f237fc3351c96164c03783331c820cdc72c802b0a3e1dfc37f8391071e12341d68e5f1ca20b741a1833f006a109c5d28f611a1d0b7629888b481cf0cdc72c83351c96009c28f8019073e0e841ce8e5f1a1e3944832822b0446026c45b8e351c1204bc6c98ba50072031416e90070e921c643bf80e7068a0a5445ac8b51cc50b7619a8e4b0742343c0139065044638241158e350a4600ac16d82dd04da386a45bc0270032458245ac52d1cc21abc660485f866a392c013887b20ca217a445c11303fd21d6725885f8742343a42cc39f07523582374c11311310cae17d86e90655214e2f285b482630a2c1468273050a37247948ec91e0233bc17282db1d3e081c098827690773df480348338a2200647bf48278a6a09da407cd7907423cea3f8c5c10b7e1f5e44e80b712011dc619a8337086e3cc23b2c3372092155e6f184391ea1119e233849087d30ccc19a855685c70ccc19a85cb07d20f0214dc2cb056208ee172832882bb217c494856112550476262876a822708ec089811d02ba0b8c14d45e199c63372171cfeb0c310a6e14d815d10960b8c12c883286c70e041f942e385a64034424415d853e0574171907b10650b8e288851f1fd63fc42dc415d8dda008428f8519037e06ec2f0802f1091047608985110a3e05741718977023a0c2618b85b8823b144400c811d0b760d8c16585230a22236445a8309199a0b4c31288d710b218340c18e3a823b0474323c2cb11a10d8e165887485c7148c015883b05963de4171908b04da0ac2171c5110a3e16ca0aec6e31fd60d8c41d41138476203c171908b053602dc0ae80a91242237c5618113117a18bc48f415d85c6422c14d84ad02ba044e0b784ad0a4600ac561826d02260ac446b88d9116a232c36b860d0cf60c1434d808911990ac616580fd0561044e0158335066e044c08b811511ca232c25582cb01fa)) (q (ReplayFast.packedGroup 6 0x3b2c01d86531649087619b8e191f063ada10dc0871711080e1998335066e12141b68ec51c263b1c6998ecb0a6a17b43e98c80826307c40c3813083e3148c01585110d66038c31281f103f307d413541f18a46144419a83370c4a11dc46081f908ca34d40f88ecc83f30ccc19a8ec51a6607c61d088ba830f109c0158019066e061c6508ddc830f109c2918511030d05c610382131a5104c681a88be81cf01bc102896e81c7115c45a40bb8a6a0a8a048c11320a101be037851100323dfc05d833501223c1403785230a22147c28c801903c6077c79c8ee9044e448c79d86710ca21f62048c0bb00de148c19a82fb01223cec228832b20464002048c333066a02ec78c8091006a021403785110a321dc429880e3068e0d147fe836906de3ce40f1878e81c702ec3b88337066a3cc42f6809100de14443c0877d0e361ef47ec8dcf0ad23ba4144852b00a23ce205dc0e3017601bc28880191efe16ec02881df03ae089c10e81f106660cdc7898f0d1e023c447398e9d0bda15141188a7681c701bc00c845122460ca205dc06f0a46006429680bb03c6077c3ab91231e220cac81190cc817720cc03740a5823e0bc2048c06f0a2200647bf809100ca01bc0ef88770652075c288900504322944374409180de077c0f183330c9a07c40488f0106de3c42048c06f0a224012037c02700320cdc03780e7012204c405281bf01760dbc0718ef31c4e34fc8a288b71dbe333c0b840e3837e009c00c8333066e079408780950c9a3d3c6f0914501c60a4478840bb86660cdc7918e411dca02ec0878f01199e3722098c09100de0da4288851906660cd419b81311c96389c04a83a103ca161c0878667174a40d4482413180de04c41b7809106d2008400c833503f23ce45ac8ee883f301bc1b4802100323e8c29a803500de0da429180210a220064413873b0efe3204213806703f2043c16c86290ec907e600c806f06d2008403380910666287c0ee820282e336f40f28de08263024403783690a4600ac010801906660cdc7918e411dca019c08781bf059e07946e4826b1e4e10e47c78ec881b73c7c1b583771e4d02961b480210032019a04ace4106de3982048c2bb01ce0cdc0f88131014a024472c8e3503f217b43598e62812313fc09880e7066e00ec0e682770e661cec384877f01221ad478685ed0d5e3c4a048c06f0a3e0ccc0488f0106d60dbc7848cc11e21024627f80e700de02441a38c81047502463c185070a0a039c256806f004e00641998337067205c479191451ae201b41c78391012a02441a781170cfa12440b786f10f62036c82241718bda098a098c0e700de0ccc19a83371e623c647258f0506d60dbc0e68f2d1e7204c428f8cc0826300ec34a86b31e7610dc1469116814b0aec0f880e70262086c15080a50d6a38d2052c03502e214d40e682770e661cec3c187310e121dfc05242a181ce0b0c29a803b05410b0e01380191c6a451468742a181ce1ad40378021066638d47808d4902e207341b5836f04ee3c2478887330f661cc40ee85491ce5086e09882bb03e2039c0378021066607e40b885350076073413b87330e761e0c39887090efe029410d8f011a920dac1b785491e123c4473981dd0f65086e10d823b804e147c00c833304764514660864c8477009c00c8335228a3ff210dc02700320d1c8a284270a46144419b862b092902ee0138019066645146ab40a581ce12b40378333066e0e84036809501220e441c7816f07a602ec08b834d0b860ec47918795014a1a0a0fcc06f0a3e0ccc720836b06de39446608e6082630aec0f880e70a22164c0988e35234e3822098c06f01ce0aec0f885930476163c2c884fd04360ccc01d81cd04ee1ccc39d87390f3e1dfc3b481f9051a09cc098836f05860a8413183470712100c273846d058a148c288864b0cae189467342a186de1da415d81f10b2608ec2c7859109fa086c01386ab05420d1c1c4840309ce11b41628657022632bc8588c7a8587148c0158027053e09ac0898ebf21623a4a150c33920e62172131c4270a461444373862b116a3c4a11dc511066e3c348d38ea483f3073401d84fd04ee1ce43b487330f3e163c2c880e7095a01bc1b4823b04c60ce41c4840309ce07e2131c00d039a00ec27e82770e721da439987830b1e164407384ad00de0da45c183fd071a13a40fc423b80de00ec27e81cd04ee1ccc3cf88bb06720e2420441f983f2086c15d81f10042144428c8113058e0b0c5618633053e0cc435e81bd0dc61bb43e485810d3a079c437421b85761b5419842038042006403381e715863de463041f986460b0a083c14102de041a0f8c2fb0651069630b890681cf006403783690042019c0df80e706660cdc0f8902d08621124225833b067a3c8c7a88dd9043609dc1b787331e9e1cfc0ee8e83009615240d2829f05421e2c76941f1803201bc1b4802100ce06fc0738335066e07c47988e59073e07e20f8c01900de0da40108067037e039c0138333066a07c478c8e4b06de14d401d8f3904ee077439d8e7d0efe012c2a48761187608c46b08ea3044641920f8c01900de0da40108067037e039c1cf81f103f314d48f941f186d2008400c848d03e20cdc22d810f00ce148c0158519066639041b5836f1ca239840ee8df9009607e4687803500da0d8470d826b04c645720fcc48d03e2) (ReplayFast.packedGroup 6 0x4fe40988f311fe0c1433d813f03fe1c9430387ef0d3d0456044816f0152139c199833709020d2c470892d1aaa305408a813f08d241c20f8c83d0902210a0a6c3cf015a00cc2918511066e0b440f981f9070a07c415482c311e620f47d6814d0c563772161c333066a12041a58843029a371c13f88be85530eac1998335084e0aa4242834b05863c5c87a83790bca3c6a0fcc84709a207e2168c3cf0666022416c838511ee0d2c1688d5306f217946ac42d986660cd419b8d5108ca357a168c2d1127502b630b80ac85a30944162c11311490b0e49584d110990aa647984d110790a867d68618815b24c4056820d9246083447a8339120d087645a8ddc841b13e4499821d103902b605686b5158624d449889370dae0bec25684d109862114483892f0cf2045c40e816f01121a6c30688c0815b02b41068936815b33340568845006609744838695126a148c288833511821894185860d1a620e84783420d899e24c2056c2a9199a148c28882a08067148c28880330c2e02b4106884505520b0c66682a085870aa46668935162e23d4396893085533eb4498420d806602b40f9820d090604c2106c20d006602b40f98849054607d401980ad03e6212410685230a220a840198ccc8547148c288864b124e0a86078823a841b00cc05681f3109213541068483124d083601980ad026207ce0f9820d1f5a210c2418ccd109908360f9820d125a120439688fe841b07cc1068483090a1cb4479420d83e6083448284810e5a23ba106c1f30a461444666892b0c4607fc215863f040507e6492848111ed07ce26884cf199a2134242872d107902b60fc820d0906121415180ad11e6133c0f988ff061622e2056c1f9041a120c01980ad01c607cc4824263933a0e0a0f9c1f9041a00cc07182a30c96148c267891304c6115c45d860d1fde432c15040ad854607e410684850906192c01980ad03e622ec044880a815b04bc18581131fde19a41e483e50552133c05689128553148c0158511003203d431482cb04d6180a056c4ad099e130c459882f124224fc0b7811701590a8e0fc820d090604bc0198927030e122c7f484dc84db022441142638a46144411dc625206908360fc8617006624c419a8337041a24dc370811d099e241c4978923162e23d455d881d122e02241c28674841b20741068933043b094408988a2841b0834483808905c6245c1998ae51a820fac1b688f4841b0c2c4604203866a0cdc1d08f3483ff0cdc4ae41f98066044c66688af211a252c128882a83eb333449541f3804e147c19b81f308ca34345c48205041a044c0ff8d2683e7009c28f83331a0e2e241068205111634920f8c333066a0cdc71e84651c91061e19a8337127204ac26488e7121a251c18280e381c60e8419983371a8211946a3413d89ca057c39587bb0f5a119a098cccd1289038e1998335066e3bfc2328f02815b0e141928dd50b8a02b43ca83af0f5a11a424740338c2e04c40c385230056144401988b51246038c49586b50c5607e409e81f1052e0a820aec12b11c1038e0c380331246192c58b88f3124e038c35a8e8081c713e428885230c5200ac19b82a104da019416d82e50eaa057415484651ea900ce291851101c6192c01990350d661892019c0e3029a00cc4228485109220f4267872c806704c422b80e3030e008428c8113006606f40878523005609ac1998335066e07cc3298e6d1a5e3acc7588eb71c1e012c2a4836d04c6119486741f38a4600ac1358ebb05420afc46740338056035c17d8523066a0cdc16582b104da2c8c0198937025624bc390816f1039038e071810f01c640d435985230a221c42071c131030e148c0158335066e08ec101826b04da04ac01989351bfe18f40fa845721f61372019c523005609b417282db04d6144419982a30d66038c312821d03e60b0c16280331a720a2c67a42c586660cd46e3828b1dc50b0e74b828b1b45098e29a8c8083e7008400c8333066a362c71e8e051a0e00e403683a10b26082c0f987490efe0d043a583691c86019c0ee8b6e843b144428f8335066e119410e82c31b2239246868e0706da0e843ba82630eed0b0e19a8337051633e46e680331b490a8e291802b04da0b9416d8335066e0a8c15484651e6a35cc72e80331d4d0aa619983351e3a356c7228ea1006701b41d080330a6a083c2c982c3068d0a8e199833505460aa4299828d1dc634e474b806d1902083c2c982c3a2b21dda154c333066a38f47028d070a6232043bb8f7d0416401a151c5110a3e0cd419b8465043a0a347248d0d1c0e14c464087770d6a098e7be91b1200d087619a83371dce389469e8e9900da0e84107859303e60db43a28758840704c4199833704c608740f8845705420a3410142a186660cdc76a84651d95098e5618934847704c42918511029a134426a90350c4a08ec10e89308477148c01581f8843b0ccc19b813d03e20a2c101ceb108ca3ada0f8c333066e38642328e12827b0ccc19b8db108ca36b2098c187095a07c4098814d027a185c460413d85f6148c0158335066e080c41c826b04da04ac461813d090a1c8c462821b85a218f487d413d8476045c27380d7101605bc154813d0e3a08743808469043508ee19281131125086e19983371aaa086c71f421d8f56139c232846b0cd9080e0878203066608742328e131d62))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc23c890684c724140198333066e23bc30b890707f2185211dc16101c63eb441f40b782c2038c48080b705c622744878251102d05860b0823b03fe12dc10e83c90232038c171802f18fe098c249909d0f62201c43987270606440a131c819113e092443e423b83fe008411d84af054a0c6c421423b843a0f240ff80e302263fac41b909d10820b8c3fe82511095087607186e109ee038c35a8fec83e307c46b3420d8db60ccc19b87f10f7618c43198613120d080e2df86a083ff0584010892501c602b407381ff07d623dc19c890883ff2204171891906660cd454088470606242440284bd011a352c80e86111185038e01980e300de207c12482c481c70584010890d124e12bc08988a903fe0fa448d909d01c6208a0ffc1131152243425783c9213a246c1f381f9867223e20fac08d00dd02b641580ad0492044c45741f3866a0cdc2559193094507c621b8d6e827f0cd419b91068043008441580910dc6008409f907b1946252c12b888e827f008408988af049a21aa010c13f0041061e15d833082c300cc288851f00de08142da415d8a5a1be42a28fdc827f3d8c048402181d202440ae8033066a3d8c49c882302c204fc01083e9121a246c1c28f2c8043024409f8f6302ba24e40c38021003241ec0334187904600cc0138019066a0f9c037891b121a08141c2808b013a358209fc0911ec600cc4a1813f11f201bc032825510c504fe09f80911ec60da41fa413f81223d8c4a1882302c2008400c8333066a04fc47c8c610abe3c84033834b123646b41e0416181223d8c1e4816112860f7409f88f882c3038c486415d89921daa0a6cd831b420a046d340a586220292098c58720f6160208acf790b65038e1e483e90949028607180a081cf00cc071c20500dd02b6019806e8123039c019c617158602440198337015a116422d85230a221894371905e815b038c2418033015a04c2048c0e3012200ac00c8945022a24ac07a815c822b0cdc01984590a46144487c8f630c49038e01990c912610246071803321f224c401990f9022a04840a68927090224e446288f907f201940b0809116dd05864318033066e234415e8161021e3bd20b0c337021e3daa0a6c033066e376c01990f9022a249a071c115029a038a0aec0330a46144419b84831bba25148198622829b045409880330242148c28883370c5202b42418945127a40cc4a88e81227902b60568926822b00cc19b863a81c724d40198b17126223d4056d0330e5900ce08a80330c2e038c56189450906249c0138019015a026a09fc33304c5045608a8033004e006404d814f211904c609888fd090623ca098c485221d0456019802700320a8404d40e381c62b4401940e3926200cc0a78fec815b148c288814b09aa08ea023c161022100ce0718047015a109c01985110a3e16e4113811510920a8c0984115808e02b430b89310066147c28880e30b72089c097818709161372071c0330a22006484085ba815b00cc2888019224200cc28880190dde0cb41698f7e808f02b408a8047029a04fc48280e302ba1b8408e892503e2206c55d8089122a0e1416c41f191e612140fa415d825e0cd419b892d09be0c140ae413f8066144428f86b5027d053602381150066144428f81f310863eb409fc2270b71011e08a8033008e07cc08a84830a4604fc41589110112453c0ff413f80663334023c52300560cdc02384f31bb9045630b820c815b02b4074c617126102b601985230a2202b431589270906251401583371bba011c66640ad924e120c09f8944806700cc05680e9022a05344938483128a07c435786b5085607fc071820304fa23120f8c25d209e234419a833709ae04ac473825f118905360748033066a0cdc0a6845f01e223140f886b50c32137409588e70dda0cc412f864683e303a419b814d08be02b446280f11092045401980e304f209f41368d14829b1abc2918ac3219904fe35a86ab1f5d04f6288851f21e616e208ac90d01d303a427c81150c31029e05480a70fad045605680e9006609742568fad0dc204742678abb022a04f409f881b103e20641c286af029904f609e81f9122904fe2678fad066e02240f988430d66087209ec0ad05b20e140fc8924822b139c40b8909107e2414480816f022e120c0548911209e233419180f90e061ec43f288dd06263332074c0ad00660454477848101d2133c48240e984ba23bc24284ad027e1344261883f12222424489904f01d223341e4881701f20c8c33c811702de07c448080b705c6227448785c1014e1b6409e41f182de03e4191811709ce02a41a587030f364094089889c827f23bc2408904822b04fc05681151036120440a414d866a0cdc1fc84431e6904fe0568115027e133c30c413f8a3e0ccc19a82e30dd63e1440a881909020d2c40d84cf0986207c1c2837919823c6a08ac0ad022a04fc0a6848105520b8c30c8fad099e07c2154c91509a221020a6c83d11e23eb41718618827f0454056851f0666022409f84cf029a0f6415484651aa60de46608d5885530ccc19b836d1aa9053647880b705c6226412888fa827f02b4044812f022a04fc26f814d11e607e635781fe827f122c261811d098e07c409f814d8902245405b82e3072904fe044816f095a04fa08ac0ad095a0cd419b814d091604ac261811d098e07c40b78089022a) (q (ReplayFast.packedGroup 6 0x8b600c87dc83ef00640fb421d80321a2a106c01920ad080e00c901083ff00643f141f980323f8a0c9c0190325040e00c8102805b006401641f58032149a0f9ccf3052e34b20f8d1431a29069e2ff84970849069601a8340833b1b242f4419b85f6180a0bfc3a710f105e601d86fc82c3302c508411d847204720afc5cd034d04fe29a8b7a827b075c5744125824a106a09dc019045e0094829412b857e04ea08ec59f0e3d0466102847081bb12f45f940a596ce3f5a048c6670c49007e7f48cd701ba0244292817f02f2144c66680d90a36189400f886d10d2215c30680a504e2043c08e401f8a261494312817f02f20464138801f021e253c8b2894c803f00940bf817902f609c408786031cee1834671801f11a90466012824f118d03766da802481b305fc0bd82b2803f066c6f74017803e005c06e40a582fe05f4180830b10b6029441840918dda43cc0484025804a036408c8861235a442208cc0d902f605f47af81188243346c7e38d0a823300944a082591041045670b8e2304ea363a012c17d02f6036488486c31ebe13d401284cf0de9009606c817b02fa3d7c88486c309ea009426286f4804b03640bd817d1ebe4424361811509ea009426f81790a2614840be85b50d6a08b208ac6c309ea134c37a40f79a0a082c70140f5840e084c69140dd89f2019a06cc17f02f60364159889481b32b0c06e80d901ee225c292817f115a03d4448825f057e3aec7fd8eae81eb22b406e80d901ee225c0bf817902f60aec169889110aa097c31788b101ea22ac63f8871030608cc0e48dea81eb03dc44b88ad0c5e22c412f885501ba03640bf85d70ac2146c1198ec103060c6443840d981b2037607b889711220bfc18080dd1161036644880f51162183445682d7112203d406c88350c0e05fc0bc85130a4209c418b811481eb036406ecfeb1069036608c88b10dc60cc406c81191162224407b889702fe0b2c169889510aa097c06e818310e20c640878ce281bb05fc0bc810f1b09036607a88ad023222c4448860f0c1203dc44b817f02f205ec0be80d701b20a5c06e8283051e38447008deb1c1e0c6416582d310e222540ce885481eb05fc0bc889101ea0a5c141828f05ae383a07ac891025e03dc44b817f005205e40bd8017024203d416b8b6f112a097c6c2828d1b51048608c88b11ec6229a08ccac3115a183444840f782fe05f405288350a4a144c44880f720820bcc45886bf06160cb408c810f0e2204760bf817919ba38ea08cc8910c1a0b5c45640f786260c3c5d140e98ba6173a073c55103ba40aa071c5df0bce17ca056cabd156d029e2a38cde814300e406286fb0689026e8248ddd0aad02460128ae280df14dc2d8403385ae25c2015c2d50afa079a013c6e5226d0066561801880431d9c39a40198032024448640198c2e006404880210142241200cc0a7012200ac013801911ba00cc41f858b0aba406a019c091102e00cc0138019066e04bc04d806f010e35c2050c0a11edd029e0488021120a028429185110042188c04880ad1226242430580a707f20692053c033066e3d42050c09100560cd419b812b11b902460508091014e1bac8c840a78042039c07180a70a461444311809100560cd419b88e70256135c1ce811c81c7028404883c907d2038c074809101ce00842918335066e03dc1d381191abe453c21b8d64823302441e48a8115a103de1ce809081d303dc04883c9004e006419a83a701d22a0404d8113873a358a074c0a101220f241f4876b01ce24e448d813f01d103de07384ad095e057c3b589388123039c01080f7022603dc04880e70042148c28881190c46047426b84e103e61afc09e41198066039c04885110a460084314811d00de081419a833702423cd42278dcd0232357c35a82151e0504861028335086e10e46e981191aca1ad410a8f06823b0cd419b8f33086e3cf208cc14b100903de0488033066a3cb409080a107d6039c19c802b10260fe430b88f48123046407b811d012103de048802b0142046407380210066148c199816109a607d40f885af229e0e144238881011a03dc1f585e50c9a204a0fac4d315a107c605082e309a6210407380210066148c19985af229e21f404680f707d6179432688f082c31e5c050415f814212b43cb4113895a044c3b580a6823300ac19a8337023204ac4734119814204641f483e703f2039a08cc939070a246a050c7e71286028408c8a810c3104663f3815f123a039c1f2811882bf02843f38337066a00ac475812b1276039c01080330a4614441c28fad0ee2188c79d4121866e0cd40198f30814300cc013801901421f9c425803303ea1f9c19b8335005623ac095893b024224741c280331ac104863f3894301ce18643708abb02330ce447d40f7866e07c2053c0a7097603dc4274113895e24e2073c0210226228440d80e7049221fa07bc4ad0242108a05bc3210db6080a053c0a7098212f449640a7922612fc482402b8122029c19b8c6f016e008442180190066148c01585110c521c6205bc0a7023a02dc48640e3894a208a05bc0b7004e029c00c833718de026c08e80ad0042148c01585110c5203d441187ed118902de053811d0042249a053c0e303fe08740b080b70476046433f84e5064202b40108333066e241440b84b302de029c13183eb121e08343b9815f0fca) (ReplayFast.packedGroup 6 0x13bc2768c8923c2332205dd1b720fe02ea0a9d1f5188905268c48cbe826f07241a840f99912322c1d68c8681e7003c60d40f1890a2fc2048cc1d0426314a019cc8d08ca321a015c02b0d8a0cbc8798319061100ae0a484eb16c613ac0a48b0f006612b427684f1239203cc29e80f102aa054c07c8b9d05fa00ac28e85f70b721ac430e8136805713ac485809100562e4207cc6cb02ca0c5417a919d05f1024629e86cb02d21b1436782b5057206640f08349041a0242015c4eb161e2e7417e84ed17b213bc5eb863501f23f3412f876f188a32143b181831ff60a9c55681990055055607880f309d605244858b0f00661b2c0b486c502ca1b3c171830914661874358820d060e321417a81e1173a0ae450440f181e613b427891c909d605245ec8b0f00661b2c0b584ef02ca47842fc8155239a33bc3c581eb03062ab40af80f1061228cc3588307063a0bdc76e8c1281e300cc0b5815f01e212b40b2830505a2406c76e815682ab13b427791e102aa03cc27684f1239213ac0a48b0f061228cc3588307185e05d4655415581e617e4256816502aa06447fd41eb989a123462841918d8a1b3c17882d70ce503ce27684ad09de03cc184830502a606448f080f108b9064607882f282a7059489291cd02a503ce01980f305763de2079c4eb029200cc2d58b0f01e628cc18e819120f62ab20c8c4eb02922c3c0df81830322027c60440f389d6052436586c5095a1adc079832100662c3c8fb81eb155a060c62c8c25087e03c45e740f38d961b1425686b7006616ac19084eb02922c3c019907b06362ab40c882e3030603cc612432189d6052401985ab09da13c48e48bd9161e13bc83d8aad0322060c1228c4d23c21234180431d89d60c72178c1690cce04420f5c0650da21b1427584f102c20fb47ef8c9c831f00f48bc8066830f006c033413789da32ac8a88cac81e703cc0c78c528067052409b8033025e0bc4171830903d61b1427586cf17ba061c5ef832106a215848398aac864313ac5ee86cf161e0c1c2df818717be1b6c2778bd70c6213b45ec8bfb05a60b2c0728aad1722060c8338c4906262e7218ec08713b10c361408c46860b052427584ed17b22f842588bce80670c1409b8149095a1b2c36284eb09da2f640788bcf09622f8418d803303421adc29e8628860b05243628a13146a09548398a02830f0b5c87e415d8d8a061a09bc4ad02ca05740a98309060a052427584ed09e22f645198137026a304c8e486b11832308c2468c1b23ea303c1418b628613052427584ed17c22f6425c8a32860b0574603808f029213ac58785370b6a166c3d04303991e09fc62941eb829213ac5b1415d895a1b2c36285b702ba1adc18d81ea8603338414b8c5085e7091461f8c25050230aa122c717192a09fc62c41eb8342057425684ef09da2c84212845d05c5068628e850f0b6905762db84ed09e21d340a484ad0da21b2c0b584ef02ca14f435885b502aa145428e859b1642437c17b84251fc205740478349033209140ba8cab18ee04dc5148a1303d628620aec4ad02ca055427684f10e9a05240ae81a1186232a465e81371461068617883ad03410bc60a484eb09e22f220d0c4eb09e206841b18c34834312b40b2815502eb052427584ed17b228cc2468137195905760b284ad02aa05246198cab18ee04dc1048a128293472c1cf8149074a42cc663414982ba1b4436285e9073e13c427681490726057427583a918320fb41a8852d09e213b41c980ed0bae0da48928c4d039e00ec2b587c50f8e1dfc39e83450f5e112c22481a10ff105761cf84f109da05241c983a50bca331a0a4c39f0b3205241d28cc68293166c2cc85150a3a1484116820d09d617941a8839f18ee0bc417981751972057418080d71ca605241b481a1189a32ac66882070d2e2cb20bac4ef09e20d9c008917882bb12b40b282f302aa179404785150a4214741168599073e166c63b82f106a2163427784ed03da1094664843502ea00e437c815d0f0217b439e8cd10f5e10a4626430189d613b41b78bb9096a2efa179c5150a42147411685990bca0e7c2cd8c77013e0bc625684eb02ca3064007820b01ae04d40a98a1485c713ac27682e3146e28cc2578a3a85c713ac2768f7101ba2f3a16ec05f00c60434850802c85b701f48a342d98dda17ea072c53b01c9092e0628439080d092629c8667086503662058478802f005c12482db1022092c16c882d004a202406c880d0c5e20a4878824f0ffd0b6616c88028497092c01242db804a094400b4249802e00941248251004a092c4014249861e007a00bc249002e009416d824d20f6218216dc017104109264a08017804a005c41282db129a0934806824910ca0b5416488e91292234c31788c68493007c012830f04910b6e00b8825004a0b64124c24911110b6618c801e802f41ec00b42d18a7a16f2162c4b90619046e08d815283c306642ac85510691065671d82831c2102d605a802c81cb07840ca400b8002002c07242c388a6409a15ec4c309e90ace2a8817b0a72198c32e85f30b4607d2154c55103ba0e042c242a58ae213ec2b742a38aa619da00cc01921790a8600c8576819f006406742758032186a138c0190d1104a600c812884db0064768426380322b3a08dc019023508ee00c863681d700640754239803241f2119c0190f71))) (q (q (ReplayFast.packedGroup 6 0x13ac27684d9013e109c1028b8881e7060c04884650056010c079808f001e339460d40f383060db4048846503de03cc112835100661be43be87bd041e092462c864f034509260c18fab0df108961a8802b008642b41a4824718a107be1a8818301221194015804322ae111437c87810ef21c6c37b81ef215a0d242288fdb193d07be8ab844500720d4401986c50d9e19ac1128ce123ea07bc64a422580664472107c02b0086306c85691f5184644ec6074199888a00e429680330056010c27584ed09ba04bc0024183844a0d441bc852d009a083c65d8183048e312c85991570bae00e41a287790dee3f6c0cc8c9908a23312107c22506a20134296837923120df41078247189e05a48ab424780660714614422589e21ca465d81df89e20e0427583ec830700ac02180a70856060a048c247044a077c04882490702472c663424986da00cc2778b5681230d44124808f001e043c13c8655012109e664d8ba11821092629680ed06da00cc22286f920721e443bb424786da00cc27786cf16ae01944da8a7904b22e04013857b06a207241a4424580a607748344225806613bc2788b6c81e700ac02180a70856111485680f2841f00ac02180a7085642b466941df8f1a00cc27784ed070a2df20edd0dd17bd068e0a98af4830742b465e4177813231120b4c0330056010c5f38cd3215a47d466c80991915055e754825307c1053e60e84ed09e20e74284414980662f9a09ec48316fd04de015804318a2339461240a78056010c2228443187e10ac6728ce0813314c46cc409180661c8a035c02b2402010a01bd1f518e500ce0ae8bfb006e00cc0878c38806701ac01b81770066068c0ab8c3f085a117c048406b97f6043c01b8c39006613c40ab808f08ca1ca4618403782ee00cc27880d7060201ac01b872908be02642328cc5052e312a04cc03302ee0c04217809189de13ac5f84037806601ac06b8177006e1b14367866b06a213ac277845f06f2019457c4037806e01ae0198ce9052e314a01bc0370d8a00cc367866b01ae05dc22f82b4806f00cc122813d17f605ac0df81370132014c2714033827a2fec0158043215a1acc0ed8033006e01ac1248351069203b40488c5118a610e401c852d068a1ddc3bc86f30dee05d462583fb0a16060a048c45117f501ae035803301222fea01bc033027a00ac02186b317f601ac01b837906a20924048c451188900de0198bfb08a2314a019c03306a200dc1b4836f06f2052201bc03306920d440e2814f0302076c0158043215a00dc66d84390122171a01bc03306920d440e2852f01da076c01b813d0056010c3598445068a171c3bc86f7014e15ac32585d705c2053c09e806b181e083c639853d02d100ce0ed8037027a00ac02186b317f642b403584f10cce14e435c82490c4a109c6468c8f0d7617ac29a81e50e5232cc019836922ed053e0a7813c83b704f401580430d6640bc5fd806b011e0924615413d827a077c0ed824705220892123c02b00861c1c0474225827a00ec0ed802b00861abc29e81df06920d440e2852f01da05740bb806b190a32b41688cb1086610e41bc864b21520d1209ec1db03be0d44076834902ba05dc035802b00863114628813d18a610bc01c83790a5a0d143bb87790de61bdc0ba8c4b07f6142c35781838866192c0c141df83b600ac0218bfb02ba077c11286af0491077e0ed802b0086077c22b842709e21ca45fd815d02ee01ac6128c39186230dc615836d007614d41a287770de605d40d28c2683bf076c29c8bfb0cce05740359019044a043c61541db82ba076c62c8cb70522068c61f41db83b60574624829705a1076e0ae8293052a068c61241a583b615445e641a3821e2fea0c8c1db235505de015804307ee42b4672815682bb2fec072c1df23bd01ae0ae806b04fa09ec13c80e502ee311c028915681cb30fc62c80e51ca505de228810f184904f6015804309d613b48ab808f001e115c8e38c0880d709740ae8191050601ac64b822508a232da035c1912386064413f80d704ba00ac02181a506a201ac17990ad06920c0c628842f027a312c0158043215a314421786b301da13bc27883fb237e142c28b8369007214b41a286250ef2192c37b856d037e000a09ec373048d01ae0c881a506a203b414180c302ee1b440b581df08a212743fd8af30482320c2858c23027a01ac01c83fb18e2331411881c90096068a0d2c05104fe035c12e802b008613c417990ad0d661ae43338539060631442138625029e30240f287291966312c1b4838106a6313c3d183a70efa06920a7c02b00861acc27584ed029e13720c8c25d02ba00ac02182d1050230b404782e305e6309485686b30d72199c29c8c39186e109c312803b0a6a097427881e50e5232cc0c8836905e10b8e028808e850305741718281021e014462340e5994e039462c42f196ee0d4a140c2810056010c817815d0fd50b8e0158043205e0574729810f061a329a168cc2f02ba043c64b42b589d613bc056c0ad158d062e628846503150a9e6288fa11849097e27784f10a9e0d9a123c46502ea1e1488c41eba3c232f20f0cc6b005906660769198832330c413f8c86830707242b6417588ca3efa0b4c59b0d6208842d9416584a6091c4d6415f93e62b241298b2c82af13b427782f323c20c0461b41538bda17bc0a98c5082ab) (ReplayFast.packedGroup 6 0x2fa2026c00900990116015804309da13ac21391c68073109c004802b008613ac27691c7011d00de00481370856314a005c005079200cc0158043006e2e8401c85350076002c672804506a23e7c1238c2921d60d240e8877d0f7a043c64f8ca71206065a022c00509e21ca4022836b06ea32fa022c4f10e5200ac0218ba10072002c672803b007a00cc3688c2921d61ddc3a98045197a0704631817b00a6039c122829f018e01ac6434045807200ec87587770ea61bcc01580431742002c6728045199201d46328175199501d6015804319ca2e84664803d00661b440bd805301ce091414f80c7191201ae06681e0808b00e401d90eb0eee1e0c37980331712081401580431742002c0a5803d000a0e741d68fa91d7a01147c38c5a808b00e40198b89040a2e8400586d102d60914120802b0086052c0ad400b8a6a0024002803309e2023c6198729073a002c6184039801200e4296853106a20114026cb0b18490116015804302962c2c015804316ea316201ccba1001200141e4802b008600e41a8808f22ae03b47cf8ce502ee313419f87770de6011402683ad06aa062c6294045800a0f2401c83511f3e00248ab8177067e1de437b80ed011e314c0e5810f188d00e600284f10e5200e41b5806a807313c43948ba1007a002400280330da200e40738245053e01140bb8c4b189a309409b833f075a1ddc3a98783018e3af46228c43019a01d41314045848a0774368816b1faa090201cc4f10e52011401c806b9616312a022cb0b188100e65d08051000a05dc626833f1f6e3ea201bc009180e00dc8078c08806f0024002803309da13c429a91c9230e3064394839d182e002e05d8b83236e0dac1d687790f3a055a004d1cb006e13c40058729000a00e46688cc5073a00246744039808a031421c800b015600e400280330056010c03583a7073a30645858b7502ee04bc20290ea80d700cc01c8045018a10e4055917d068100260228439007202ac1a087770f3e1e0c379800508ca0eb4004824a808b00dc03591cb008901ae01b8091015601ac67091f5192a02643bb877519d102660618005006e13c40058729198a0eb405580330de61d4c3c18fa9001231c404c826080d700dc04884f100161ca405580050056010c8568cbd075a01ac3bb86f30f0600240a480d7191900262828503001101ae01580430d5e00dc04880ab00720d04213806a81af030c278800b0e5232f4055800500661bcc3a98fa904c231a404cc29f01cd0116015804500850246002802b00860e748e5804581e642b46644037800a011401b839d239602640aa40378a6202ac01c844f068a1de43ce87810e7a1ddc3c186f309e2002c3948091037e00141e4803309da052404c8c87239214dc0aa80d701f23ea401b8c5d02fa166c2a881f50bd62bd4325903d00a2175c62283e104a62fa20a4c6f309e2002c39480910156001427784ed04ba478465e91c902aa3ea463480530322327c0e6805118a1035e00283c909de13b40aa8ebd01f20eb40f54009871e00241ab409981560262022c5310156052201bc03718f1002e8e58005079200e41a880d720b21e043858091037e05a400580451f624154606400b80160d4404881c9000a0f2401c835101ae41643bc879d012202ac019804d06920eb462c815315ea15841ef400b800a0f2401c835101ae41643c0871b0eee1bcc0768091015600cc0e2804d033e0eb4005835682d300141e4803906a2035c82c87810e1602440df817302d231320b9c005008201140b98c0d02fe31da0b4c351000a0f2401c80d720b21de437b80ed015646a206bc3510a5a03b404881bf015600e400283a7073a035c1a287790dee472c60c8045235205da079c4ed09e2472466840d7888a03ca048c0ab007200141e4802b008613ac27680d701220d44296905908de0d141ce91e7084e113c26b8ba10d5e3342048c0d7012202ac01c816906821dd47cd84390056010c67490ad19b505a60bb81e302d105de002839d09da13c48e48c4c82d3001427584f1029f2ad44b940f3800a0e9c0a740d781e605a402880d682d31de437b80ab000a0d44076852d22d5035e3c0871b012200e406b80330056010c62c90ad18a210e415340f381e6014405580910a62181c3be87bd0f021c6c0b48c5123ea05da079c0ab0ef21bdc0c180f30a6200141b88350830714c400283fb00aa097c2a1916b06a103ce29886070efa1ef43c0871b015605a465e91f50132321a055c00509de13c40554091800a13bc278809101570da41b58375237e32fa048c4f109da00ac02191c9006600146148ef1084e113c1ce871519a1001600280ab06d20242055c005006602ac66a838106a214b40798cdb17ce00ac0218c39001e455c60e8c530296068a079c0050056010c67280f3187105a6227803901ae00cc015804309d613b41fb843b163a117c26d40f38056010c85691f519d2026464740ab800a02460558cd4800b00140ef818301221194669818306da00ac02190ad19ca47d466c8c8b013230d2002c18306da00ac021835101e60014672808f02d206640f685af216505a60158043000a339404783510a5a060c1b6816883db00ac02184ef09da066404f81ed083d001607981ef06a214b40c1809108ca0db4019802b0086314401d81a3025e052c04784450009068e019802b0086)) (q (ReplayFast.packedGroup 6 0x166c0f6801f040a001c2e685e30afe15d4022814b03ea40ac11a8201009a1904076904c800f00cc10b8001806601b410a8d1302120204000870505dd0006040803300da085468980f70b3607b4117820506fa341c687852d000233fc20791a50e7e1efc0aa91690c9e175c6368d14800300cc07b859b00da0854689808106fa341c68780010a5a08141d583e70b6a14f468a84430c9e05543df87c50de61dfc3e08344800300cc03682151a2602041be8d070a8a14b468780f70b36007c10280f90196054c6848d150886193c0aa87bf0f8a1bcc3bf833f068a1be41cf800700021f046788d1106b20e1c23184650e6234342f582c281f342ac040c03300da085468581ed0102436c09b8383010300cc03682151a1607b41028247010242ec84c820f0449020600181d9065101b6040806d03da42ec0c185e5070203e20c1c08103da01b485d80331c62060c11281df8bc60cba0c1c033010214dc07b859b040a07b403685b5008b14dc00f85cd1f12178c5da857502c60112040c0810066042471c4081806601b46f78e390a8e05440f690bb1a0a03dc04081ff1a0a42ec6f78151010238c409bc2250b9a17a43758160810338e4117808106fa38b48d287870e861cfc3bf87bf1c6a14b401a911b09060d12040ce390a8e38c42ec81ee80db00cc07b81ed003e081411b806d06d202040c180f38a6e166c09b4081806638e40ef806d80da14dc04085e50551020603681dd0006039c01980f70b3614dc00f855103ea07b411b80331a0a38c405e81ed21b638b407b8e351926032c104896d04aa27944f08465000a38ca036c0331c7203dc0f68237046a34142cd8205006a092c71880f304ba01b4716854503fe0f1c04087c304ae08144e6808d0752256471b84cb042232d477c89ce83ff00d407c85d703fe032c745406d806a14b42cd801f2266156c0018059209638bc74581d9075601b41a18e210eee1de43c186f7071e14040ff856d0bae194471d853d049109760198e3901e603dc682824b1c6200d41be8e2d0a8a097412bc257011607fa12ece3906fa38b42a28e35006a166c102825d011a3a2c1d480cb0f8638dc1f382110b6e38ec26684c90886256a12ed05b12d619540ec8e2081e7094c12a80f3211a274a079c205006603dc0f6823503a638840768fb9003e03ca125c52d0bb202f41d3846f0ef21bdc3ce83e10756092c8b48e2d0006019402c424b875606fc00180cb0411084629e89f882a714f40a985b883473b8414b8db88067423401941838bc614dc2cd855103ea013407381dd209e161a0a9c5ab0dbe038c35181a2826f16cc11b8551023103d60c18f0a806703d410290a3006504662c0802b847600aa019c211042607b401990bb02a608946a280f99fda0fca019c15301ea166c109821103da007c10282370232353429b81370aa216cc2c08033047603e436e866e8233054c66b8118849316cc5f681f50dc6324208cc213042204641b780031a81067e354809882a708140a990a301e9054e07a859b040a3d7412482110426353407a859b040a16d429e8d4f00760da4109821106fa067c6a0864f0886054c0aa42498422084c07a82051a8a3534124839d0b6e350c3af9016849300ec2ec81cf06d207fc2a282471a8108967f68f6481eb084407a81ed040a474c112424780ca000a112c21101ea08140fc42178a6e08147c880f6841f142c28a9002841338bc1d68e2c83ff14b482e40f781ee082410a8d0080e3043403841f992ae16da0f7c52d236a11ba0f6ccd7211a25d20f5d0d700f203b2084c3790211078629b8f9083bf0de40cf41cb851e38ea0e2c39d1de10276038809c838708142db41a3807207d2022c04503e9067e3b68dfc822f045c33c869a833301fc00441978252129a0cac6a700d5064684f815c83170a2c1478e5682eb05d43914183852e37020bdc04d04d504b6342812c82ef47ac507417596b612145bf41738dda01aa0b6c41d052e09fc76c416b82d60a2c1398dae82d736ec13f8eb482d3346c0e18d3a82bb1e94582415b8bc206546c4415781fe044202dc05b00ae00220aac52d0a8a446c12a856682a7429c875414b8aa2039c2f1821d03ea19040054149852e41b209bc53703fe425a002c00505b103e600282b281e7001416e40ef800a0a8a076c00505b5038e00280e281d700145b540d7800a226a064c0050531031e00280ee818b00141dc4049800a0122061c00508fd02ee00280ea815700146bf4071800a01c2053c0050bf5026600285f2809f00140274091800a41ba047c0051f3901d60028bee80d7001463a404d800a17f2022c0052129010e00280c8807300142ac4037800a1fd2019c0050cc100ae00281f8801f00147cc400b800a1b4a004c16d000b02ac01584f10012002c0078729000a0e9c01a84ed2392057401b8c4b18a604dc626834108ca01b41d687770de61e0c1aa8501071d00ae27880090016003c3948005074e00d40198535005630c41b583430f021cf41098be88057001400583a7006600ac1098b82805700ac0218ce50a6a001400583a7006a00cc05583430f021cf45f48217007240bc658842b195900e6213802b0086029c3bd8cb0801700240058039180e476c60e40398012001401984f1174200e43948045186630c41ce836b075a013477887590f021de439e879d02ae) (ReplayFast.packedGroup 6 0xa0e6c68e4f05063852069c001039e171a068c0d301a20022168c72305a229cc2b08b5c85a315948ad414b82960e62166c001039a2bba0a5c59d02950b162868a168587387481542b5817a103a159cb85157226da158c1d3039a395213ec27d0526385a157c3a11e2d0ab66618a168423084471142a9819a2662153c2a714fe258c1288a5c854f0a9c1268259166d0a9e4dc824f132d0a8e230819508bd09ee000827a853f160c7ae40c78cca031a0a8c151039e070473a429b9a360e8473d429996ce405c13742919bc2113c7ad428f93b22f241ea8bdc8503039c7ba838284f726145258259162109ce2188f5084cb09cc132427984a2297a13ac275049e09644d6427593ee09345a6427384e6093c12c89aa84e72d2c12689f484cb18e45654261849a09645a2425f88c2117c261842484bb2edc22640a59e6e156c0524165884e059212ac2550742344a12bcb8910e9095672682551711020e296808284ab3934767827f1ba1094e3ea8747225908ee29781cf0475020e0418344818f197c0638274814310e40504019a2120062101c0170405064e300819282f300040bc406d844201b2125c37f1aed09262d585a7002e07d2082c1052109091e2cc8c54847700043a7412b85fe04aa048c595012108de00088508417082c51b41b39f4e06cc3ef422985220a4c6df4225887a035622180d4842f2cd412689b2842b00540274007800e44120c3c013030d084e0898f2f074235aa089c3a5022508460e78eee828b051400440f181e22fda093c023024e459a055c0ff015508365a98ba9172a2eac3178b8a83c3078450e420b897a13045fc420995122b2453e8ac70c5e2a520f0c1e11459081e7e08d75074e3d020ffc6d70c1a19620cec19d177d07ee138860483d7040c23d41e1944e28bc3178a24808b01142304113874e044a0d3c1ff0015007e36f801e834317342aa419186da30020aec15d03221b1c0ff419385d209a20c5c039036d00ae015904682cb028c04d4125805a466c092414582522eb207bcbd9179e12cc51940ed88c22be206dc0990c45030e7d280da8157030c23e81f480f32f2c747406980fe04a41cd4045834e117a00fc5a70b56064c0d04001840a000400f853700f201144ba8145015603b4166888700d103b60228079040a000400f90e90289001e003818b051a375a064cc7d06264222055c01f040a078403cc01f040a178c2ee80c900f2319c83d8ac307c603dc19880e70aea043c7af91eb0156013404c80ec815747ac38680790192005c000820d1ff6059439b4079803e14dc00082051ef207ec03680ab00f207ac7dc41fb840a000400f8537211207ae189919c82cf059c08841c38a6e16e2064c01f0bba08148e0907b040a000400f8537038617742f185e501ee0cc4001803d00be04341e080c881ef41ec00f85e30002081456180f68387166444291b882cb18340b291e480fb01f4860414597a61ab40a28bd2832b104426e4145832a3f0a07bc5371766161c0ca85b881e714e404c862481ab11146f240a78132029c22f403781aa3e9a00fc001040a03cc022801f007a0514027401f808a000c0798037040a1e2432d86ed06623ec40f580f706de007a076c73701da07c41058e00803f007c10382131a4903ce00b80370002081407986b100ca1e242d585a7004e081401b800101e6019418990891fd6027c7d886b103f5009e11d802681e72b0c0e182090bce0cc40e1820907ce179c1028073006e00048ea81fd00ca1c3402f8063021a0324079806d0b362f1400440c9828a0322104c1c3040a08a2100c53d0a1a16ca0fec099219907ee38680f381ee1cdc32780f283bf029c81040f781ee081c1098d2a833b2e5c5c681df16b5016e35f819c8093016c0da4037808a0124000820503fa3d7c01b87b507c640aa01bc6df03f61a9c01b41fd840a070c0398045009201a43718049000208143538073047e002c157833083f7173411780250b4e1b7c2d586a70343055400540698002081403486e30d4e057e11f824100ae0822034d0e500d22f520a1c0570375004600d80108093011400082050b36012435686a706263ee400d8023040206847c88b23028607f4158820880930814000806d0b3601142db85b90f6a173401786ed0a1e14fc10a831f013e07ec176829b15860124324807518ae2e1c0af82531be6103c1d089d882bf057c4b98211158d057e102815e842b173403683111ef23ee40fe82ad015e0022108c6d7140e0b145604201845e00942e685ab04022ed2107c0030705082601c81ba8403002c01c81550375011683d8044803f341c1058e048023004400f41ff9922190c0fa41f397ea0de40b6c41d02da1edc73141ef86f20db472141ed889e35e20efc62f1779060e4f589b313d2270431789c882e3099417c868f03e90556322864103e9054e09484a8829716840054045800208140229072826f3f148c6410983fa08fa07cc59b03e903de705820b1a2503ce0b88d0f04163822076c207042607ca040c00b05f20134324406d85d601f47dc40458d5a16da000c001040a4292019c08d0116256200fc01d04c5000600081ed040a474c00081ed040a220c8e040078316363a000c03301ee166c10280010a6e214c003803300da0854685800101ee07b410281df003e03cc85d8224800f00cc000853701ee)))) (q (q (q (ReplayFast.packedGroup 6 0x3a45198a3f096a28ea0cac039045901fe2538197094601fc1ae8396830b42340a2412389ba06540fd40278b5a16a401340298052048a0bec597062903e60be80f88057152c01541258a4a0492064c2210191045e25c811682c706cc7fb415985e60b1c346414d821a018c04e4145828a05267f485b681eb052407a814d039636220a6c289050e365a0a4c1a3045238ac14a8d86828b0244194413995b22b6c32986551e95040e0f5810305e903d61458285051a3712074c98904b9035e4d48de481a33d243278f4680af3dd41378056818f06a40fb40a383ee06f2048c09103ca42040374091a102031c04882d30596028c18780e90442477c087833501a2030c0f9832b054d034604882d30596028c1878317044208ac8ef82d7021a043c19a9081040a034406b40e985ce085413340d7827e3f2c1068269027208bc5b380d707de10540a640d185960b0a051d081018e0b4c19a832f0d82427c35f8fed23be0b2c16b810f0122028c06883f5018503460688a7302ea1c3a068c14906020c143878a9c8147477c02980a3205606d41fa815b2052145c86d82b301e9028e0298067002a463c28b8740812342040518595142e028c36190f306d20cd4840820501220564032810f05ae0cbc165838323be08ac110830f01a204e2048c0a30d861b341b483352102081415d822f0ba2422c032810f00be018c16b909f065e0b2c1c191df045608840dd813b004603a415c845f048e2b542098529012205141748302828b2acc5558aa9150e2a4c6768a7481d3422c36190f3040a174c1178fcb15aa03a41f882690a52432426f848b012217c40a28163030609645e841639be60ba45db825317d505164b58a0314ea0c745534091882a0514048414d829a01e46018bf50076176411d409182c60a3c04885ef0b8e340c1d082828123171c048416384aa1c8a0a2c325028905660ec8b2a829b01e40c287330e761cfc3bf814d073a071423791a51aa1053614d91a5055e354a0a2c8750076066c16840a385ae028a072c0b10789028e07290811f9638741b48335040a043c02f8065014608ac11090cd05960c9c1878317037603ac11f813984ca0a9c13a814d180205b45fa82e90a8a04fc1968307055a09e4069862f061607c2051c06300ca017c086810f066a0e0c8408e1d002e0da47f682cb065e0fc417881bb0d821afc7de8145078e058c1538fcb219a0814180815b014609a425582f709ae088c0ac8138855b11142218cfd1b3e365c01a804b066503a615680e885eb1b0417a433585a6000a199c2310ec1080e101913884eb09d45378acd04a225e2196c96512ce18bc4bc432388b20c8c212420396ce080a195cb6707dd080e10180590a1645c2192c443088a374c1d08cfc84bb2f8425b8bfe83db05b41ff825d03d90c8e53384608643258489f40dd98062f6c86180dc863b037c3ed8aef1b2d0c2e0448a928613022409543079402282a11ec30916f104ee09d823c85ff26c45b28251166509e613c8a8a84e734440698d7a84af27c44f989c30c5e272a12ac25717120244327825481ab09cc06a40c78dea031a170cb5f16a6130450e42d18b8e0d1472587991c110ab60658f94818f3f2c70e80c70559037618380dc851f30045fa814d0a8a04fc0698a770505080e5b38059040643b411e40b5816a0a3a0f6c4e103da2f3a15cc2e11f8a117a120c13b048101ee03d919a84fb0aa415c40c7818e43320b8d10d02e22934517417186160bfc5cd40579e6e06d42aa8057078d03d607a82d102ea3d0a05ac17113c60f344f740b1816202d207ac0f519d609f218dc48709022ff2046cbc701190bd617a847a84fb09f44d243158d4a17fc22040c58a9a0312157c46f055d071614d83a7038a3462048c0911a29034613380eb04d203441dd85d4861b00743a040f781ee0c32139c4bb097a12bc51e40f7889210f413940dd81ba03da07fc0ff08f61b0417a430d8c3e110c2158f528613288425e8b62860f03dc25784bd1475082e1058bce860b03c457c42e382de0b8a181c9b114ea09645b240918742393a037c09100dd0c0622f8fc502b50bf601a8d0a84fb09f44fd42f58d8e1b340d342f38b322eb2178c3f1028a09ba0f6cb891a1e0ea472f419b83da0e846e7844f1e7505162cc83b5028905260b2815a8273056c0b28149027202b45fc830b1cee18345fb41499472286c1278a0481af16643f980d701d104e609c8dc31c6a052478941398fa2343c09c8e5e825b1a3426c811281eb03d40cd8e57052a363a00dc1b700721a1c0db81b5009200e400d801d02590bbe0008a4e85d7263c0448a1482ab055480f4033806628aa171c08915c100ce01985f4811b0ed40044087811a280c043896a83db07b467d42c780f600220a7c14f1559084e22f847504250ade4f389ed090627c209ec723027a2de20c4c563165d0086163802103110a4e068826a84ff3cfc55641f580d607d2046c08d0116254a109c45f08c211cc15b41a383463882099ccff026636020a6c14d05c609fc14b8e9483370a4c56e40f581ea38c20b8c3db15bd044e08981710425037606e8a3682b7066c0ad417187523c520a3c1470011048e091817083df2a145488aa2812b07bc04a42e997ea073c0e4897a85c7380470642dd838239e20c8c19102d90b6e5248b090ac22c1a16cc00121a9) (ReplayFast.packedGroup 6 0x22e1c083f507de0eac58d8d9f01ce086c7f2406b874a0e7c6eb806b1ba5020629b888d0b02031470e4077844e0ca2035c077093d01160d781548057258c045808914863fc44fe401da132030a007d07b1ef2018c007810f1ef1003e001802b0b52003c2d785e50bc6177429b8017002a061c4dd80ab008a077c0358fbb09c2020465980db003a02ec1038bce810317947dd85e30bba14dc00b8573046609c404c812d01362f3a035c02b0bc643ca022c5e3002e14dc2ee802b0b5202ac00a800f0b5e029c022823303f900764dd801c8057179429b806b0b72003c35285dd002e00ac2a786810d8e1a1407f85e3002e00540c3818f0156052c0898001064602ec586406b95862eca007c5e30a6e005c007806b0542161a034c0912019013600085d9160d007e0d380cc801716dc03986ed0212000c8468ac30016013407590f7032601a417287b50101002e2db86ed00e62b0c0fe810f000604247d88001002e042c843800b00c61ed47e8870f05d205dc017801f02b9042e561908d021e000c3768fb10002005c03985e50a6e039c4dd8063030e161c5d9815d02e605b4795823f02ed007e28a859b003d04261f185b680f300042db86ed00e63de416b81fd14aa00043768a431ef2043c1f18fb100e619a41f585e5149200540bd8078820b0004371825b14a903de56b8b1104a2261205dc427204203da01cc10b0175002e7bc85370a7a14fc2ef85e700c641ec287800b007200541f1826a8073043c285803905d20f8c7e8403982ee00441f19079037642ea005c10f001600040018a490322290a005c10f020a0004001806902ca293c0058038820b143c285830d231d04060008b0081ff1b7c29c86a30b4e17740cf81f48127024c8418a1481272854049802f12a903ce2cc8c6c806b00d41d1908e81df14dc08c401d860a0c6c57c4015802a007403340e3814e097a005c2ab00150376053819508c205f422f40d9813e47141fa40d595ee2bac5898b150c5e2bf2066c0ef06c902e600180c2815b05ac08a407f80fe0b6c3ad8188814b2e4c3178b9e80ff29643ad8a4880f7048c0e781c91bf501e60018a7a80d3324c09b406380ca0012005c00b008a040413e4039855205ea014cd0b1ade0a5c67b400585ae001200fcff9028608fa002c005004e0a7c0344005800a009c00f86b11fd1007e29e8ca50c4900160138073004e00a42d386df0072005c2f48fe90aea08e435a84f9021a018c0a68249003e40ac1898005176a01fc0ac8113046e2ab2034c039041d00a6013814d00724234165810d021e0a04031805f0cd21bb40138fb100520c440018027194a09a41c185dd038604242cc800102ee300c06a823700f20e9c1ce81c11a3100a60138ca50f6a005c18f821d00523f1417382b905ca0a4c2708f5f024e43fc05c868d0b960d6c04040298f6a0c7c10e8ca5005215e47bb83831f1a04744d0900905f2084c8d94029a33a00a4093802c80b71ad40a24039804e029401c86b1219a038c1004039814a0c9c165803900b60c4c353802700d1016e01385b700730b2c01380a5019a0c9c8eb80170bbe179403d85a70b560c4c35a86a7034e03ac02d9113021e118401c80ad02da035e0008a4280f7043c03d40d5948e296c522862f14b101ee2f282cb004e1ed48158ca50bbe0f9c05280cd064e475c00b810d00be018c1be814d00f6118408d831f01ae105c06c8fff07fe035417740d98b32032c1c9919b0d22049a06bc4610e1e08941058bb100021f2a03dc7b5194a035c7b9814704d2042403d819b0002295206bc31f09c2137406c86491f91034601385b6819b0fac8e840a5a11a009c0a4406980e61e2402dc15f021201b403a402780ca061418c8ac300b6009c7bc87ce80b7061418c8ac300b6009c806405b814a01a402d8027058a09fc09c8ac6814b01a40c280270442089c00b886701a23e1436086c3019a142c28a80a4819b018c02f906b037636dc120904d019a0442068c185044e009c03480d110ce016c11080d6814b0e0c1408f37014a058c07f40d79c3a02d45b3906a81a30ac4108406f9c56073c77e4069830a017c02d80270442089c806806907e22d9c10f4069a01a219c70e83f116ce06e202dcf79004f061418b8027030a0c640378027030a0c640798017004e15d411685dd0bc617940c283190456089c087857b09f2016c270830f05960014026809b0416060c5bc80dd017a0a7202dc4f90545009e0c28319062e009c04840398e1e0ba409e4027802e16b42d480270072043402f80690dca041402d85e880d3009c0c28ffb0c4e103401c805f210e016e4d083828073009c16b8196804f043c1658185002e009c01c90870b9a15542e485cb0b5a1bb4136830f044e016c7c684f9021a017c031806901ae034407481290346054a068c0d10e46076c5ed40d181a2053c5d8864f024739940e08e8c81af1c3c104406989ba048c8ba81248073043c0c285e70bbe0c3c16580eb07ce13e42d485ad0456089c1028369002e043402f806306fa02ac01c84e101ae07b403481a380f6002206bc4e1044a2de415b820b146e09cc06b80890be100e62f385df01d616b41028017084e1fa4053845f03d208b40e3817d03ee00e40cd8aad14fa0c1c12b85c7011207c20cdc2e9082a26c41268b32832f038c86640f38cce178c2ee80f281d3)) (q (ReplayFast.packedGroup 6 0x5400f802b0c5e4612015c9df04b22f9200fcb6504b226c200acb9304b226fa008c00b0012000452590810596422c5598a87152618bc53a400b95862ac44ee8259000a2f8a004c0050012002c4ed8261155e00445f282ff17ba43c48068fed17c60b2418780a480234204004400b8012002c008908116910046005899f04b2299400482ff00222cec1878cd680232d0c878900d168e0b243178b3880170024128824f12d6002c1878319138e0bfc4ef801105aa0b244ee862f137d004680689d8801709441278cd712d5002600080f6800700c400a810f0022000c1488443088a0022001c1bf002a043c008800323be1d72001c00b000500360df801e801700f400a81bf00c60014048807300161e22001c015006200cc0df810d0022000c00091ef0e1e00ac207836d001a01ec0318187006a37d402684150b3202348cd4035874e0ad44e640338a52308409f4031802a018c0df800300220054228802b0e1e0db400080050062260c12c8b0680630054017c0050121007e00f8259076d00ae16e8e428023004400ad1ef10cd004600a81c90022073c8f78cff0bae02440fc4015837e072400881cf23de33fc038803d00560de40318015009e00bc5b98223023e434a017c017005a04ec02f8005003d00ae8f7870e802300ac04281c9039e074c0df8003000247bc6f681510e1e37c408783731b0204cc01880110a5a111400680a1077d00ae0df91d70392073c0df81d31bda043c6c080310022000c6f8870f06e600042968445001a0d141df877d08ca1ea42444011839e07240df81d31bda043c6c080031be2151438783730002111c32780630106175c12c8091130500361d481350019002e0088066800b003c0158f7920f600140058f7907c6423483d802b000a01ac37685e923ae2b0c0fe810f00c600540bd8033061e3fc40174033a3ae0ba40058033222500ae83d8ac3211a0f8c7bc80350bca0014015806300da0c3c03c402b805600d42f2800520f601e2015c02b158601ac37680350bca00140fe8f79211a41ec8eb83e3061e03ac08781f280572b0c01a85e5000a41ec846872301ae0c3c7f8802a806b00d4035c3e3158641ec2ee806b000a4234039830f004e01b42e585df0b920072036c1ef14e501ae1f1907b0342177c7bc908d23ae37d44dd85cb00c60582002c5af00e616bc83d8005020901a6043809322e6257a002c6ed0b56423435380170b4e069c83d8feb07c616bc189806900361ac435a8f7923ae2b0c08790c90e1e1184002822501e203b2034d07b0dda42341f185cd02be2ed403e80748067009c1108b6720f100ae53a8963150629c44fe802b0e5d00be1f18ac3211a0c7c0178723004e078401989af169e2d7c17082e2805f423483d8f79021e2b0c37683e30172177c034800320f6423418f80270172177c00a8f79021e16a42d68ac30dda0f8c00b80ab012a0704035802f01c6444c10b81df084101ae013801709c205d406e870e80d30da418f90c907da17940fe822108c207cc5b3823d14fa444c03d404d8066040201ac00f210d00ce019908d0069012e00785e88067040418c830f006600d60348ba680672b0c1f1820c803f274c5a0824d1541003601883430f021c6c01a800d01c100260048de70116012c6cb803b0a6a00040358277012e00246f3801f006602446df87350dee378c32a90132236150c6e58157225d00ce004801f013201346eb806d01b200cc67e406d8116379a019c5b707ea3eb4019401f812e007c0364097804e0262036c06b0096365c0048de71bc60de40008aee80d700246f3804b039e365a00fc09b00d6372c0df805506be2d4400f806c80d700246f3804b1b2e14bc04d8dcb00aa0d7c00f8cfd007a2d44045806a803f005c00f406b86be015400b806b19fa007e1d38dd70bce007a035c04b1b2e00ec0048de70bae01ac6f280970e6a1bdc0ea82a51b3e07646df86551bc5025e01e90930f9a081404e8097021a03d204dc04b1b2e00246f385d7007614bc00081cf21264244520401f87520e846f28dd3231616641d9849b003d013604d804d014e0f5c1d3839d074a33f46e98de50456088c89a8dc5237613143108170809b026c004804d1bcd029e102809b0096365c0048de7039e2bba04dc3770012379a04cc0650096365c0048de700c636fc0e88de30ce219540008a5881170de46f1404ba14a477c1138cd6801300240288d968013022c6eb8009074e0e9467e8de50ea20612004c0010012012c0458dd70006372c86d836b048a266c577406d807a33f2004c04b0a6a00ec0c0808b1bae1ca46e5836b0132374c1ce83ad06861ddc37987831f523af46cf8da7048a154411a8001059a36dc5db8dbf034a056c03680088133022c6eb87291b960dac0258099039a07046df8d9f0aa2018c0078b028133000457783a71fa633f2025c08b1bae06fc0ee8d9f02f21ccc379873f01321ca46e5836b009615247d491bd1ba6032c6d3409983ba367c0bc87330e7e3df400081bf002e42ec007809b19fa3b746d38231234a1f546e58dd306fe0ef42a785990131026e007853703ba42ec6cf81790e761c240f281810116375c0bf80bd074e369c06480f51361026629b80ef0b61022e04c81e51bc6022c6e581570495022e04c81e31b2e07746cf81790e661bcc2f2836d011502662f28ac321c1) (ReplayFast.packedGroup 5 0x761b4801c806b44a4089403380760bf2016c0b1005a06641e140238b3216e42da86ad004500be1698002805714dc098401b8006009c34c401580b60342009c0170a161454022401180ca000e5618001000629540018001005609644c74003800600ac0088259201a0aec7f686ef0bae00041e5856105963e1455d84f512fa25fc1e48987095a001c31985bf0bb6265418984c5130202dc4c640038056004412c8fed201a1bbc2eb80010b1201fc00183cb13060b2c4bf801b130e0f4400987f71315004e319848506f50046000801114b600ac52c86db1fda0bec00a895f1486024c30680332202294c003802f002500ce000801114b62964521801501263fb417d802b149e037c25f919f00d20502008c00114b23fb48068feb0626024c0038a4714860b2c7b1895f005e2914008803280570004015800514ad00ae02182cb0072010c1938ac3000200d40028b2f15e20b04188809306262cc457d8633132205bc024858900fe2c1c00181ff00361f8458c871301520f4c01580be8093000401a800500862b0c01c91dd0622024c4c8816f064e2cbc1898b310dae2bc430682fb1f0a2aec27a83c9163212b400380a90112045c59382bd163e037c08340438002001401ed00d165100e600080051fda2ca201ac005000200d40498feb15862cbc57f8b3100722bc431782cb15f500e60008aff006a024c7f58b3115862cbc578862f15f6005c0398789036200e43c94035800a2b0c00083cb165200044c8816f15fe04bc8068fed05960b6418f8afb1ec6001c18480328037006c7ba80350531006e01e8feb003500d602b8313006a2d9c01ec1b7009229840c540358b4a01f417680748067001400086e3210241cc16f403181fa1002017c087005d008e2d78022805f0224049402b8112001a011c0730095007e1c083f4802b00547d68019800a16da00ac02f2019004e0b78116802305bc095400b86f22dc2004c01300460022003c00b05a6002c83d80068013031c00c40078016420c0048001000e422c5874007801641cc3718ac3001242bc00080d50016420c5618bdf0016420c5b1800700160024839862d152e1b8c36186bf210642bc00b8243047e42ec19080b3016a0fc45c8806104c603040a982bf01d23bb2003c00900160044839862d0d861b0484190af0356019403081dd04c60f5c1fa8ba7000e010c0614007800e449c0564011a0e61b0c66b821903ae08fa005c0090016192c0028011006209ec8458c1f06621b0455691850056007c160862f0c1a005482680fd203e01dc019850f19d60442019d03d086601ba018d00d00230044002800b00120b2c13d908b2102))) (q (q (ReplayFast.packedGroup 4 0x86005803f004a019c029800d1ade008c68585350066043c69d81691ad2194c0104025801a35bc0118d0b06d200045c484431ad1002e0068d6f004600a40058d690062444c00a80231a1635b40908aec801b00546b6800d004e35a41bc8002801b001c2db80f30d5e044a005c00b1aa635a41b680150019002e00f8d3b1ad2008c68580151ada0de40058cf701a601541178025088610f42158d6f1ad6359c22a80cf093202bc047402380a235b401183791ad1008e0118051005e083c001402f80a20da425080c280470194001400d8706000e0028023001a000c01c8a9e80072b0c0118003001a00bc4b4825114c6422c840806c801b008c001802f1586003412c803b2116420401a403b859600bc12c900d13a100be000802f00462a84561800d21162e648408bc3007640345dd403b97822d7431782cb171d008e83d8022806b26f44ea89af138a18bc4eb4023a0e6420c66b8ac3004600d45dd89d104a22cfa01ac6e3061e42bc0ce4023a1060004582401f85a60014048800280373d9400e800102722c22007c00f002b005400d81e52019005600a801b003e46e466b401f803607947f58a970b6d0056561801f003607940038537004600540404023806a044c60f8023204500be017803c80730b2c806400b83a2002a009c2cf0025) (ReplayFast.packedGroup 3 0x9c00f801b0026009c00283f50006003c03080c300b2412c02e855b2272080c00b80a30012166c07c84190029005e2e988008027009c0018021004e001400983f50171004e00f8027004200340d6801300c203f400283f5235a030c00e8365006e005a010c027000a00ac00985888037003c006c00d03cd005e00b802c802b005c081400d9586007c020800d02ce0144002900d008e013c7bd811101f60cc4361801500ee16ea00ac0170a1615040c6912f07ea039400d400da39e1bfa005c0050016007c69d400b802a008c685800b037e00346b7828d1ada2bb46b4400b801a35bc0118d0b00160084146810f1a75)) (q (ReplayFast.packedGroup 1 0xf5c1fa809f000e0004175800a80072b0c01380050012162400283f50172000a004c013004e001400f80090a6e00341fa80030186080c1108cd68013) (ReplayFast.packedGroup 0 0x3e40340018011000600647f58003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26721 : (runProg 6 (evenMask 217) (s26721,get4 s26721 0) p26721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h68 h72 h76 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3984 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1074,Z5061,Z1074,Z1074⟩,⟨Z2096,Z5882,Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z7189,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4296,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R Z5233 u90 90),Z1297,Z1297⟩,⟨Z2244,Z6340,Z2244,Z2244⟩,⟨(R u127 Z3151 127),Z7380,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4592 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,(R Z5373 u102 102),Z1507,Z1507⟩,⟨(R u49 Z2514 49),Z6902,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z7700 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z864,(R Z4787 u72 72),Z864,Z864⟩,⟨(R u68 Z1863 68),(R Z5574 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,Z7037,Z2694,Z2694⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4034 u48 48) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 Z1111 118),(R (R Z5111 u48 48) u90 90),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2133,Z6092,Z2133,Z2133⟩,⟨Z3005,Z7227,Z3005,Z3005⟩⟩,⟨⟨(R Z298 u102 102),Z4344,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1343,Z5274,Z1343,Z1343⟩,⟨Z2340,(R Z6476 u108 108),Z2340,Z2340⟩,⟨(R Z3203 u54 54),Z7460,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),Z4648,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5401,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6933,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,Z7779,Z3454,Z3454⟩⟩,⟨⟨Z939,(R Z4805 u72 72),Z939,Z939⟩,⟨(R u34 Z1931 34),(R Z5704 u48 48),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2743 113),Z7069,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4160,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5193,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2149,Z6172,Z2149,Z2149⟩,⟨(R u127 Z3057 127),(R Z7260 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4400 u90 90),Z406,Z406⟩,⟨Z1409,(R Z5303 u48 48),Z1409,Z1409⟩,⟨Z2368,Z6588,Z2368,Z2368⟩,⟨(R u127 Z3249 127),Z7585,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,(R Z4710 u48 48),Z696,Z696⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5470,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2576 113),Z6983,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3500,(R Z7823 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z971 24),(R Z4831 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2024,Z5786,Z2024,Z2024⟩,⟨(R u63 Z2815 63),Z7121,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4238 u48 48),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1259,Z5210,Z1259,Z1259⟩,⟨(R (R Z2188 u98 98) u108 108),Z6252,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3106,(R Z7284 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z481 u12 12),Z4488,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1470,(R Z5323 u48 48),Z1470,Z1470⟩,⟨(R Z2400 u102 102),Z6672,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3293 127),Z7642,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4769 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R (R Z5552 u90 90) u102 102),Z1813,Z1813⟩,⟨Z2665,(R Z7011 u108 108),Z2665,Z2665⟩,Z3572⟩,⟨⟨Z1011,(R Z4877 u72 72),Z1011,Z1011⟩,⟨Z2053,(R (R Z5813 u48 48) u102 102),Z2053,Z2053⟩,⟨Z2891,(R Z7164 u108 108),Z2891,Z2891⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3994 u72 72) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1078 24),Z5070,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2108 u33 33),Z6036,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2969,(R Z7197 u108 108),Z2969,Z2969⟩⟩,⟨⟨Z262,Z4302,Z262,Z262⟩,⟨Z1301,(R Z5243 u48 48),Z1301,Z1301⟩,⟨(R (R Z2264 u12 12) u48 48),Z6420,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3162 127),(R Z7388 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4604 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1518,Z5380,Z1518,Z1518⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6909,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3378,(R Z7713 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z888,(R Z4792 u72 72),Z888,Z888⟩,⟨Z1879,(R Z5584 u90 90),Z1879,Z1879⟩,⟨Z2698,Z7042,Z2698,Z2698⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4042 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u118 Z1121 118),(R Z5129 u102 102),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2137,Z6112,Z2137,Z2137⟩,⟨(R Z3015 u90 90),Z7235,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4356 u48 48),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,(R Z5279 u102 102),Z1369,Z1369⟩,⟨Z2345,Z6500,Z2345,Z2345⟩,⟨(R u118 Z3214 118),(R Z7479 u108 108),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4664,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z5412 u48 48),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨Z2541,(R Z6941 u108 108),Z2541,Z2541⟩,⟨Z3460,(R Z7790 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z949,(R Z4810 u72 72),Z949,Z949⟩,⟨(R u34 Z1942 34),(R Z5759 u102 102),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 Z2783 118),Z7095,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3729⟩⟩,⟨⟨⟨Z88,(R Z4176 u48 48),Z88,Z88⟩,⟨(R u24 Z1185 24),Z5198,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u34 Z2153 34),Z6192,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3068,Z7266,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R Z4420 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1425 96),(R Z5309 u48 48),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2380,Z6608,Z2380,Z2380⟩,⟨(R u127 Z3254 127),(R Z7600 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,Z4722,Z714,Z714⟩,⟨Z1765,(R Z5480 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z6987 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,Z7829,Z3524,Z3524⟩⟩,⟨⟨(R u24 Z977 24),(R Z4842 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2030,(R (R Z5792 u48 48) u102 102),Z2030,Z2030⟩,⟨(R u127 Z2837 127),(R Z7140 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4246,Z194,Z194⟩,⟨(R Z1283 u90 90),(R Z5218 u48 48),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2193,Z6272,Z2193,Z2193⟩,⟨Z3115,Z7291,Z3115,Z3115⟩⟩,⟨⟨(R Z485 u12 12),Z4502,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1480,(R Z5330 u90 90),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6688 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7662 u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4774 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,(R (R Z5558 u90 90) u102 102),Z1818,Z1818⟩,⟨Z2669,(R Z7017 u108 108),Z2669,Z2669⟩,Z3585⟩,⟨⟨Z1023,(R Z4887 u72 72),Z1023,Z1023⟩,⟨Z2064,(R Z5824 u48 48),Z2064,Z2064⟩,⟨(R Z2910 u88 88),Z7173,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1087 24),Z5078,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2115,Z6056,Z2115,Z2115⟩,⟨Z2981,Z7216,Z2981,Z2981⟩⟩,⟨⟨Z270,(R Z4314 u90 90),Z270,Z270⟩,⟨Z1305,Z5248,Z1305,Z1305⟩,⟨Z2318,Z6436,Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z7396,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4616 u102 102),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u96 Z1529 96),(R Z5387 u102 102),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2528 113),Z6913,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R Z7724 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z912 u90 90),(R Z4796 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1896 u33 33),(R (R Z5621 u48 48) u102 102),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2717 49),Z7047,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1130 24),(R Z5160 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u34 Z2141 34),Z6136,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3024 63),Z7241,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4366,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R Z5283 u102 102),Z1382,Z1382⟩,⟨Z2354,(R Z6516 u108 108),Z2354,Z2354⟩,⟨(R u118 Z3221 118),Z7569,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z682,(R Z4680 u48 48),Z682,Z682⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5416,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6960,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3467,(R Z7803 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z960,(R (R (R Z4817 u72 72) u90 90) u102 102),Z960,Z960⟩,⟨Z2002,Z5771,Z2002,Z2002⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7101,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4190,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1192 24),Z5202,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2168,Z6212,Z2168,Z2168⟩,⟨Z3086,(R Z7273 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),(R Z4456 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1430 76),(R Z5313 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2387,Z6628,Z2387,Z2387⟩,⟨(R u127 Z3260 127),Z7617,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4732,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1774,(R Z5530 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2624 113),Z7001,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3547,(R Z7836 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z985,(R (R Z4864 u48 48) u72 72),Z985,Z985⟩,⟨Z2036,(R Z5799 u102 102),Z2036,Z2036⟩,⟨(R u127 Z2850 127),Z7149,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4254,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R Z5223 u90 90),Z1289,Z1289⟩,⟨Z2214,Z6292,Z2214,Z2214⟩,⟨(R Z3121 u108 108),Z7340,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z498 76),Z4560,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1494 u95 95),(R Z5337 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6884,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7672,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4779 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1824,(R (R Z5562 u48 48) u90 90),Z1824,Z1824⟩,⟨Z2673,(R Z7022 u108 108),Z2673,Z2673⟩,Z3595⟩,⟨⟨Z1046,(R (R Z4899 u48 48) u72 72),Z1046,Z1046⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5839 u48 48),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u49 Z2932 49),Z7179,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4020 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,(R Z5093 u102 102),Z1107,Z1107⟩,⟨Z2125,Z6072,Z2125,Z2125⟩,⟨Z2990,Z7221,Z2990,Z2990⟩⟩,⟨⟨(R Z294 u72 72),Z4332,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1310,Z5256,Z1310,Z1310⟩,⟨Z2328,Z6460,Z2328,Z2328⟩,⟨(R Z3199 u54 54),Z7428,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z634 15),Z4632,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1541 96),Z5394,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2532 113),Z6924,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z7771 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z917,(R Z4800 u72 72),Z917,Z917⟩,⟨(R Z1922 u102 102),Z5669,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7062,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4136 u90 90),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1171,Z5175,Z1171,Z1171⟩,⟨(R u34 Z2145 34),(R Z6152 u108 108),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3049 127),Z7245,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4384 u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1393 u95 95),Z5296,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,Z6572,Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z7573 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,(R Z4696 u48 48),Z691,Z691⟩,⟨(R u34 Z1723 34),(R Z5434 u102 102),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2569 113),Z6973,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R Z7809 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z966,(R (R Z4823 u72 72) u90 90),Z966,Z966⟩,⟨Z2010,(R Z5779 u48 48),Z2010,Z2010⟩,⟨(R u118 (R Z2804 u102 102) 118),Z7107,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1201 24),Z5206,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6232,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3093,(R Z7278 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z465,Z4468,Z465,Z465⟩,⟨(R u76 Z1440 76),Z5319,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2396 u102 102),Z6652,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3266 63),(R Z7626 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4758 u72 72),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1789 u33 33),(R Z5546 u90 90),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2635 113),Z7006,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,(R Z7845 u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2043,(R (R Z5807 u48 48) u102 102),Z2043,Z2043⟩,⟨(R u24 Z2878 24),(R Z7158 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4278 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,(R Z5229 u90 90),Z1293,Z1293⟩,⟨(R Z2237 u108 108),Z6328,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),Z7367,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4576 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1499 u95 95),(R Z5348 u48 48),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6895,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3323,(R Z7679 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4783 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1832 34),(R (R Z5568 u48 48) u90 90),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2685,(R Z7030 u108 108),Z2685,Z2685⟩,Z3633⟩,⟨⟨Z1053,Z5057,Z1053,Z1053⟩,⟨Z2084,(R Z5849 u48 48),Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R Z7183 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1075,(R Z5064 u102 102),Z1075,Z1075⟩,⟨(R Z2104 u33 33),Z5890,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2958 113),Z7191,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4297 u48 48),Z244,Z244⟩,⟨Z1298,(R Z5234 u90 90),Z1298,Z1298⟩,⟨Z2245,Z6348,Z2245,Z2245⟩,⟨(R u127 Z3152 127),(R Z7383 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4593 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,Z5376,Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z6904,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3345,Z7706,Z3345,Z3345⟩⟩,⟨⟨Z875,(R Z4789 u72 72),Z875,Z875⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5578 u90 90),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2695,Z7038,Z2695,Z2695⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4036 u48 48) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1112 118),(R Z5113 u90 90),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2134,Z6100,Z2134,Z2134⟩,⟨Z3012,Z7231,Z3012,Z3012⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4348,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1344,Z5275,Z1344,Z1344⟩,⟨Z2342,Z6480,Z2342,Z2342⟩,⟨(R u118 Z3208 118),(R Z7463 u108 108),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4652,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5402,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6935,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R Z7782 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z940,(R Z4806 u72 72),Z940,Z940⟩,⟨Z1933,(R Z5754 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z7073,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4164,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5194 u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u34 Z2150 34),Z6176,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3061 127),Z7262,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4404 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5304,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2375,Z6592,Z2375,Z2375⟩,⟨(R u127 Z3250 127),Z7587,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,(R Z4712 u48 48),Z697,Z697⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5477 u48 48) u102 102),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2594,Z6984,Z2594,Z2594⟩,⟨Z3505,(R Z7824 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z972,(R (R Z4834 u48 48) u72 72),Z972,Z972⟩,⟨Z2027,Z5787,Z2027,Z2027⟩,⟨(R u63 Z2823 63),(R Z7123 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3797⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4240 u48 48),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1260,Z5212,Z1260,Z1260⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨Z3108,(R Z7286 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R Z482 u12 12),Z4492,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1471,Z5324,Z1471,Z1471⟩,⟨Z2401,(R Z6676 u108 108),Z2401,Z2401⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7652,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4770 u72 72) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R (R (R Z5555 u48 48) u90 90) u102 102),Z1814,Z1814⟩,⟨Z2666,Z7012,Z2666,Z2666⟩,Z3575⟩,⟨⟨(R u68 Z1012 68),(R (R Z4879 u48 48) u72 72),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2056 u48 48),(R Z5814 u102 102),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u118 Z2896 118),(R Z7166 u108 108),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3996 u72 72) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1079 24),Z5071,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2110,Z6040,Z2110,Z2110⟩,⟨Z2977,Z7199,Z2977,Z2977⟩⟩,⟨⟨Z263,Z4304,Z263,Z263⟩,⟨Z1302,Z5244,Z1302,Z1302⟩,⟨Z2295,Z6424,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z7389 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4606 u48 48) u102 102),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1519,Z5381,Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z6910,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7717,Z3380,Z3380⟩⟩,⟨⟨Z889,(R Z4793 u72 72),Z889,Z889⟩,⟨Z1885,(R Z5608 u102 102),Z1885,Z1885⟩,⟨Z2699,Z7044,Z2699,Z2699⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4044 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u118 Z1122 118),(R Z5148 u102 102),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u34 Z2138 34),Z6120,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R Z3016 u90 90),Z7237,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4358,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1371,(R Z5280 u102 102),Z1371,Z1371⟩,⟨Z2347,Z6504,Z2347,Z2347⟩,⟨(R u118 Z3217 118),(R Z7482 u108 108),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4668,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5413 u48 48),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2543 49),Z6943,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,Z7795,Z3462,Z3462⟩⟩,⟨⟨Z950,(R Z4811 u72 72),Z950,Z950⟩,⟨Z1977,(R Z5760 u102 102),Z1977,Z1977⟩,⟨(R u118 Z2790 118),Z7096,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4180,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1186 24),(R Z5199 u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u34 Z2154 34),Z6200,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3071,(R Z7267 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4424,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5310,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2381,(R Z6612 u108 108),Z2381,Z2381⟩,⟨(R u127 Z3255 127),Z7604,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,Z4724,Z715,Z715⟩,⟨Z1770,Z5506,Z1770,Z1770⟩,⟨(R u113 Z2621 113),Z6988,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3525,Z7831,Z3525,Z3525⟩⟩,⟨⟨Z979,(R (R Z4845 u48 48) u72 72),Z979,Z979⟩,⟨Z2031,(R Z5796 u102 102),Z2031,Z2031⟩,⟨(R u127 Z2840 127),Z7144,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4248,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),Z5219,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2198,(R Z6276 u108 108),Z2198,Z2198⟩,⟨(R Z3118 u108 108),Z7304,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z486 76),Z4504,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1481,(R (R Z5331 u90 90) u102 102),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6692,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7668 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4775 u72 72) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u34 Z1819 34),(R Z5559 u90 90),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2670,Z7018,Z2670,Z2670⟩,Z3589⟩,⟨⟨Z1025,(R Z4888 u72 72),Z1025,Z1025⟩,⟨Z2073,(R Z5832 u48 48),Z2073,Z2073⟩,⟨Z2912,Z7175,Z2912,Z2912⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1088 24),(R Z5079 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2116,Z6060,Z2116,Z2116⟩,⟨Z2984,Z7218,Z2984,Z2984⟩⟩,⟨⟨Z271,(R Z4316 u90 90),Z271,Z271⟩,⟨Z1306,(R Z5249 u102 102),Z1306,Z1306⟩,⟨Z2319,Z6440,Z2319,Z2319⟩,⟨Z3175,(R Z7418 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z618,(R Z4620 u102 102),Z618,Z618⟩,⟨(R u96 Z1530 96),(R Z5388 u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2529 113),Z6914,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z7726 u108 108),Z3397,Z3397⟩⟩,⟨⟨Z913,(R Z4797 u72 72),Z913,Z913⟩,⟨(R Z1918 u102 102),(R Z5622 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),(R Z7048 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4124,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,(R (R Z5161 u48 48) u102 102),Z1155,Z1155⟩,⟨Z2142,Z6140,Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z7242,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4368,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u95 95),(R Z5284 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2355,Z6520,Z2355,Z2355⟩,⟨Z3222,Z7570,Z3222,Z3222⟩⟩,⟨⟨Z688,Z4684,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5422 u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6962,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z7804,Z3488,Z3488⟩⟩,⟨⟨Z961,(R (R Z4819 u72 72) u90 90),Z961,Z961⟩,⟨Z2004,Z5772,Z2004,Z2004⟩,⟨(R u118 Z2801 118),(R Z7102 u108 108),(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4192,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1194 24),Z5203,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2169,(R Z6216 u108 108),Z2169,Z2169⟩,⟨Z3087,Z7274,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),Z4458,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5314,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2390,Z6632,Z2390,Z2390⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7618 u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4751 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1783,(R (R Z5542 u90 90) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z7002,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7839,Z3553,Z3553⟩⟩,⟨⟨(R u24 Z988 24),(R Z4865 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2037,(R Z5800 u102 102),Z2037,Z2037⟩,⟨(R u127 Z2852 127),Z7151,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4256,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R Z5225 u90 90),Z1290,Z1290⟩,⟨Z2229,Z6300,Z2229,Z2229⟩,⟨(R Z3122 u108 108),(R Z7348 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z500 76),Z4564,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1495 u95 95),(R Z5338 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6886,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3318,(R Z7673 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4780 u48 48) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1826,(R Z5563 u90 90),Z1826,Z1826⟩,⟨Z2678,Z7026,Z2678,Z2678⟩,Z3613⟩,⟨⟨Z1048,(R (R Z4900 u48 48) u72 72),Z1048,Z1048⟩,⟨(R Z2081 u72 72),(R Z5843 u48 48),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u113 Z2940 113),Z7180,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,Z5095,Z1108,Z1108⟩,⟨Z2128,Z6080,Z2128,Z2128⟩,⟨Z2994,(R Z7222 u108 108),Z2994,Z2994⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4334 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1311,Z5257,Z1311,Z1311⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨Z3200,(R Z7429 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R Z4636 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1542 96),Z5398,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2533 113),Z6925,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7773,Z3420,Z3420⟩⟩,⟨⟨Z922,(R Z4801 u72 72),Z922,Z922⟩,⟨Z1923,Z5671,Z1923,Z1923⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7063 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3688⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4140,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1174,(R Z5183 u48 48),Z1174,Z1174⟩,⟨Z2146,Z6156,Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z7247,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4388 u90 90) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1394,Z5297,Z1394,Z1394⟩,⟨Z2365,Z6576,Z2365,Z2365⟩,⟨(R u63 Z3240 63),Z7577,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z692,Z4700,Z692,Z692⟩,⟨(R u34 Z1726 34),(R Z5445 u102 102),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u113 Z2571 113),Z6975,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3495,(R Z7811 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z967,(R (R Z4824 u72 72) u90 90),Z967,Z967⟩,⟨Z2013,(R Z5783 u48 48),Z2013,Z2013⟩,⟨(R u118 (R Z2805 u102 102) 118),Z7111,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4206,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u24 Z1204 24) u32 32),Z5207,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6236,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3094,Z7280,Z3094,Z3094⟩⟩,⟨⟨Z466,Z4476,Z466,Z466⟩,⟨Z1447,Z5320,Z1447,Z1447⟩,⟨Z2397,(R Z6656 u108 108),Z2397,Z2397⟩,⟨(R u63 Z3269 63),Z7629,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4761 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1796,(R (R Z5547 u48 48) u90 90),Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z7008,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3563,(R Z7847 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z1005,(R (R Z4873 u72 72) u102 102),Z1005,Z1005⟩,⟨Z2046,(R Z5809 u102 102),Z2046,Z2046⟩,⟨(R Z2880 u54 54),Z7159,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4280 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,(R Z5230 u90 90),Z1294,Z1294⟩,⟨(R Z2238 u108 108),(R Z6329 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),Z7370,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4580,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1500,Z5349,Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R Z6896 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7681 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4784 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1843 u4 4),(R Z5571 u90 90),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2690,Z7031,Z2690,Z2690⟩,Z3635⟩,⟨⟨Z1063,Z5058,Z1063,Z1063⟩,⟨Z2087,(R Z5853 u48 48),Z2087,Z2087⟩,⟨(R u113 Z2952 113),Z7184,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3988 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z5066,Z1076,Z1076⟩,⟨(R Z2105 u33 33),Z5918,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2961,Z7193,Z2961,Z2961⟩⟩,⟨⟨Z247,(R Z4298 u48 48),Z247,Z247⟩,⟨Z1299,Z5237,Z1299,Z1299⟩,⟨Z2250,Z6408,Z2250,Z2250⟩,⟨(R u127 Z3153 127),Z7385,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4596 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z5378 u48 48),Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z6906,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z7707 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z886,(R (R Z4790 u72 72) u102 102),Z886,Z886⟩,⟨Z1873,(R (R Z5581 u48 48) u90 90),Z1873,Z1873⟩,⟨Z2696,Z7040,Z2696,Z2696⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4038 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,Z5117,Z1119,Z1119⟩,⟨Z2135,Z6104,Z2135,Z2135⟩,⟨(R Z3013 u90 90),Z7232,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z305 15),Z4352,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,Z5276,Z1364,Z1364⟩,⟨Z2343,Z6484,Z2343,Z2343⟩,⟨(R u118 Z3211 118),(R Z7474 u108 108),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4656,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5404 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6937,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7787 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z941,(R Z4808 u72 72),Z941,Z941⟩,⟨(R u34 Z1935 34),(R Z5756 u102 102),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2745 113),Z7076,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4168,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1181 u95 95),Z5195,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u34 Z2151 34),Z6184,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3062 127),Z7264,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4408 u48 48) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5307 u48 48),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2377,Z6600,Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z7597,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z705,(R Z4716 u48 48),Z705,Z705⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5478 u102 102),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2597 49),Z6985,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R Z7826 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z974,(R Z4839 u72 72),Z974,Z974⟩,⟨Z2028,Z5788,Z2028,Z2028⟩,⟨(R u63 Z2826 63),Z7127,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z4242,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1280,(R Z5213 u102 102),Z1280,Z1280⟩,⟨Z2191,Z6264,Z2191,Z2191⟩,⟨Z3110,Z7287,Z3110,Z3110⟩⟩,⟨⟨(R Z483 u12 12),Z4496,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1478,Z5325,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6680 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7655 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4771 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,(R (R Z5556 u90 90) u102 102),Z1815,Z1815⟩,⟨Z2667,Z7015,Z2667,Z2667⟩,Z3578⟩,⟨⟨(R u68 Z1016 68),(R Z4880 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2061,(R Z5815 u102 102),Z2061,Z2061⟩,⟨(R u118 Z2897 118),Z7169,(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3998 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1081,Z5072,Z1081,Z1081⟩,⟨Z2112,Z6044,Z2112,Z2112⟩,⟨Z2978,Z7201,Z2978,Z2978⟩⟩,⟨⟨Z267,Z4306,Z267,Z267⟩,⟨Z1303,Z5245,Z1303,Z1303⟩,⟨Z2300,Z6428,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7392,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4608 u48 48) u102 102),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1520,(R Z5383 u102 102),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6911,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7718 u108 108),Z3392,Z3392⟩⟩,⟨⟨Z903,(R Z4794 u72 72),Z903,Z903⟩,⟨(R Z1893 u33 33),(R Z5613 u48 48),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2700,Z7045,Z2700,Z2700⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4046 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1123 u88 88),Z5155,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2139,Z6124,Z2139,Z2139⟩,⟨(R Z3017 u90 90),Z7239,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4362,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R (R Z5281 u48 48) u102 102),Z1375,Z1375⟩,⟨Z2348,Z6512,Z2348,Z2348⟩,⟨(R u118 Z3218 118),Z7487,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z669,Z4672,Z669,Z669⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5414 u48 48),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6945,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3464,(R Z7798 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z951,(R Z4812 u72 72),Z951,Z951⟩,⟨Z1978,(R Z5764 u48 48),Z1978,Z1978⟩,⟨(R u118 Z2792 118),Z7098,(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3735⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4184,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u24 Z1188 24),Z5200,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2155,Z6204,Z2155,Z2155⟩,⟨Z3083,Z7269,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z440 65),(R Z4436 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1427 96),Z5311,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2384,Z6616,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z7606,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z716,Z4726,Z716,Z716⟩,⟨Z1771,Z5507,Z1771,Z1771⟩,⟨(R u113 Z2622 113),Z6989,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,(R Z7833 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4859 u72 72) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2033,(R Z5797 u102 102),Z2033,Z2033⟩,⟨(R u127 Z2841 127),Z7146,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4250,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),Z5220,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2203,Z6280,Z2203,Z2203⟩,⟨Z3119,Z7320,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z489 76),Z4512,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1482,(R Z5333 u90 90),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6700,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7669,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4776 u72 72),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u34 Z1820 34),(R Z5560 u90 90),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2671,Z7019,Z2671,Z2671⟩,Z3591⟩,⟨⟨Z1031,(R (R Z4890 u48 48) u72 72),Z1031,Z1031⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5833 u48 48),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u49 Z2920 49),Z7176,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4012 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1090 24),(R Z5084 u48 48),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2121,Z6065,Z2121,Z2121⟩,⟨Z2986,Z7219,Z2986,Z2986⟩⟩,⟨⟨Z272,Z4318,Z272,Z272⟩,⟨Z1307,(R Z5254 u48 48),Z1307,Z1307⟩,⟨Z2326,Z6448,Z2326,Z2326⟩,⟨Z3177,Z7422,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4624,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R Z5389 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6916,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,Z7731,Z3412,Z3412⟩⟩,⟨⟨(R Z914 u90 90),(R Z4798 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1919 u102 102),(R Z5663 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7050,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3682⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4130,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1167,(R Z5162 u102 102),Z1167,Z1167⟩,⟨Z2143,Z6144,Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R Z7243 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4372 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1390 u95 95),(R Z5288 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2356,Z6524,Z2356,Z2356⟩,⟨(R u118 Z3223 118),Z7571,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z689,Z4688,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6965,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3489,Z7807,Z3489,Z3489⟩⟩,⟨⟨Z964,(R (R Z4820 u72 72) u90 90),Z964,Z964⟩,⟨Z2007,Z5773,Z2007,Z2007⟩,⟨(R u118 (R Z2802 u102 102) 118),Z7104,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4194,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1195 24),(R Z5204 u48 48),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2172,Z6220,Z2172,Z2172⟩,⟨Z3091,Z7275,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z452 65),Z4462,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1438 96),Z5317,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2393,(R Z6636 u108 108),Z2393,Z2393⟩,⟨Z3264,Z7622,Z3264,Z3264⟩⟩,⟨⟨(R Z720 u80 80),(R Z4752 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1786 u33 33),(R Z5544 u90 90),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2633 113),Z7003,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,Z7841,Z3559,Z3559⟩⟩,⟨⟨Z998,(R Z4866 u72 72),Z998,Z998⟩,⟨Z2040,(R Z5801 u102 102),Z2040,Z2040⟩,⟨Z2855,Z7154,Z2855,Z2855⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4264,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,(R (R Z5226 u90 90) u102 102),Z1291,Z1291⟩,⟨Z2230,Z6316,Z2230,Z2230⟩,⟨(R Z3123 u108 108),Z7350,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z510 u90 90),Z4568,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1496 u95 95),(R Z5339 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6892,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3319,Z7674,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4781 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1829 34),(R Z5564 u90 90),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2679,(R Z7027 u108 108),Z2679,Z2679⟩,Z3620⟩,⟨⟨Z1051,(R Z4901 u72 72),Z1051,Z1051⟩,⟨(R (R Z2082 u72 72) u102 102),Z5845,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2943 113),Z7181,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u118 Z1109 118),(R Z5105 u90 90),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2130,(R Z6084 u108 108),Z2130,Z2130⟩,⟨Z2997,Z7224,Z2997,Z2997⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4336 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1314,Z5270,Z1314,Z1314⟩,⟨Z2330,Z6468,Z2330,Z2330⟩,⟨(R Z3201 u54 54),(R Z7439 u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),Z4640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1546,(R Z5399 u48 48),Z1546,Z1546⟩,⟨(R u113 Z2534 113),(R Z6927 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,Z7775,Z3451,Z3451⟩⟩,⟨⟨Z925,(R Z4803 u72 72),Z925,Z925⟩,⟨(R u34 Z1925 34),(R (R Z5676 u48 48) u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2738 113),Z7065,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4152,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5186,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u34 Z2147 34),Z6160,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3051 127),Z7257,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4392 u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1396,(R Z5299 u48 48),Z1396,Z1396⟩,⟨Z2366,Z6580,Z2366,Z2366⟩,⟨(R u63 Z3247 63),Z7581,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,Z4704,Z694,Z694⟩,⟨(R u34 Z1727 34),Z5466,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6976,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3496,Z7814,Z3496,Z3496⟩⟩,⟨⟨Z969,(R Z4828 u72 72),Z969,Z969⟩,⟨Z2015,(R Z5784 u48 48),Z2015,Z2015⟩,⟨Z2806,(R Z7113 u108 108),Z2806,Z2806⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4220 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5208 u90 90),Z1235,Z1235⟩,⟨(R Z2185 u108 108),Z6244,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3099,Z7282,Z3099,Z3099⟩⟩,⟨⟨Z476,(R Z4480 u102 102),Z476,Z476⟩,⟨Z1452,Z5321,Z1452,Z1452⟩,⟨(R Z2398 u102 102),Z6660,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3291 127),Z7631,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4765 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,(R Z5548 u90 90),Z1798,Z1798⟩,⟨Z2647,Z7009,Z2647,Z2647⟩,⟨Z3564,Z7850,Z3564,Z3564⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4874 u72 72) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2049,(R (R Z5811 u48 48) u102 102),Z2049,Z2049⟩,⟨(R u118 Z2886 118),Z7162,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4284,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R (R Z5231 u48 48) u90 90),Z1295,Z1295⟩,⟨(R Z2240 u108 108),(R Z6332 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3136 63),(R Z7372 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4584,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1505,(R Z5354 u102 102),Z1505,Z1505⟩,⟨(R u49 Z2510 49),Z6900,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z7686,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4785 u72 72) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u68 Z1851 68),(R Z5572 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2691,Z7033,Z2691,Z2691⟩,Z3637⟩,⟨⟨Z1071,(R Z5059 u90 90),Z1071,Z1071⟩,⟨Z2090,(R Z5858 u48 48),Z2090,Z2090⟩,⟨(R u113 Z2953 113),Z7185,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3992 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1077 24),(R Z5069 u48 48),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2107 u33 33),Z6032,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2965,Z7196,Z2965,Z2965⟩⟩,⟨⟨Z261,(R Z4300 u48 48),Z261,Z261⟩,⟨Z1300,(R Z5238 u102 102),Z1300,Z1300⟩,⟨Z2256,Z6416,Z2256,Z2256⟩,⟨(R u127 Z3154 127),Z7387,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4600 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,Z5379,Z1517,Z1517⟩,⟨(R u49 Z2522 49),Z6908,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3375,Z7711,Z3375,Z3375⟩⟩,⟨⟨Z887,(R Z4791 u72 72),Z887,Z887⟩,⟨Z1874,(R (R Z5582 u48 48) u90 90),Z1874,Z1874⟩,⟨Z2697,Z7041,Z2697,Z2697⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4040 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1120 118),Z5128,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,⟨(R Z3014 u90 90),(R Z7233 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4354 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1367,(R Z5278 u102 102),Z1367,Z1367⟩,⟨Z2344,Z6492,Z2344,Z2344⟩,⟨(R u118 Z3212 118),Z7478,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4660 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1645 96),Z5409,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2540 113),Z6940,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7788 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z948,(R (R Z4809 u48 48) u72 72),Z948,Z948⟩,⟨(R u34 Z1937 34),(R (R Z5757 u48 48) u102 102),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2781 118),Z7081,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4172,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1183 24),Z5196,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2152,Z6188,Z2152,Z2152⟩,⟨(R u127 Z3063 127),Z7265,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4410 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5308 u48 48),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2378,Z6604,Z2378,Z2378⟩,⟨(R u127 Z3253 127),Z7599,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z707,(R Z4720 u48 48),Z707,Z707⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5479 u102 102),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2598 49),Z6986,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3521,Z7827,Z3521,Z3521⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4840 u72 72) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2029,(R Z5789 u102 102),Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z7137,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3800⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4244,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1282 u90 90),Z5214,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2192,Z6268,Z2192,Z2192⟩,⟨Z3112,Z7289,Z3112,Z3112⟩⟩,⟨⟨Z484,(R Z4500 u48 48),Z484,Z484⟩,⟨Z1479,Z5326,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6685 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),Z7661,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4772 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R (R Z5557 u90 90) u102 102),Z1817,Z1817⟩,⟨Z2668,Z7016,Z2668,Z2668⟩,Z3582⟩,⟨⟨(R Z1018 u88 88),(R (R Z4885 u48 48) u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2062,(R Z5816 u102 102),Z2062,Z2062⟩,⟨(R u118 Z2899 118),Z7171,(R u118 Z2899 118),(R u118 Z2899 118)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4000 u72 72),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1082,Z5073,Z1082,Z1082⟩,⟨Z2113,Z6052,Z2113,Z2113⟩,⟨Z2980,Z7215,Z2980,Z2980⟩⟩,⟨⟨Z269,Z4308,Z269,Z269⟩,⟨Z1304,Z5246,Z1304,Z1304⟩,⟨Z2317,(R Z6432 u108 108),Z2317,Z2317⟩,⟨(R u127 Z3165 127),Z7394,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4612 u102 102),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u96 Z1528 96),(R (R Z5386 u48 48) u102 102),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2527 113),(R Z6912 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,(R Z7723 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4795 u48 48) u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1894 u33 33),Z5614,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2712 49),Z7046,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3668⟩⟩,⟨⟨⟨Z35,(R Z4048 u72 72),Z35,Z35⟩,⟨Z1129,Z5156,Z1129,Z1129⟩,⟨Z2140,Z6128,Z2140,Z2140⟩,⟨(R u63 Z3019 63),Z7240,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4364,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R Z5282 u102 102),Z1376,Z1376⟩,⟨Z2353,(R Z6513 u108 108),Z2353,Z2353⟩,⟨(R u118 Z3220 118),Z7567,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5415,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2545 49),Z6959,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7799,Z3465,Z3465⟩⟩,⟨⟨Z952,(R (R Z4816 u72 72) u90 90),Z952,Z952⟩,⟨Z2001,(R Z5770 u48 48),Z2001,Z2001⟩,⟨(R u118 Z2794 118),Z7100,(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4188,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1189 24),Z5201,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u34 Z2156 34),Z6208,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3085,Z7271,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z441 65),Z4448,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1428 76),Z5312,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2386,Z6620,Z2386,Z2386⟩,⟨(R u127 Z3258 127),Z7609,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z717,Z4730,Z717,Z717⟩,⟨Z1772,(R Z5522 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2623 113),Z6991,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3546,(R Z7834 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u24 Z983 24),(R Z4861 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2034,(R (R Z5798 u48 48) u102 102),Z2034,Z2034⟩,⟨(R u127 Z2847 127),(R Z7147 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4252,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,Z5221,Z1287,Z1287⟩,⟨Z2212,Z6284,Z2212,Z2212⟩,⟨(R Z3120 u108 108),Z7329,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4556 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1483,(R (R Z5336 u48 48) u90 90),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6708,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7670,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4777 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1821 34),(R Z5561 u90 90),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2672,Z7021,Z2672,Z2672⟩,Z3593⟩,⟨⟨Z1032,(R (R Z4898 u48 48) u72 72),Z1032,Z1032⟩,⟨(R (R Z2079 u72 72) u102 102),Z5838,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u49 Z2921 49),Z7177,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u72 72) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z5085,Z1093,Z1093⟩,⟨Z2122,Z6068,Z2122,Z2122⟩,⟨Z2989,Z7220,Z2989,Z2989⟩⟩,⟨⟨Z273,Z4322,Z273,Z273⟩,⟨Z1308,Z5255,Z1308,Z1308⟩,⟨Z2327,Z6452,Z2327,Z2327⟩,⟨Z3196,Z7425,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4628,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1540 96),(R Z5393 u48 48),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2531 113),Z6919,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7769,Z3417,Z3417⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4799 u72 72) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u102 102),(R Z5668 u48 48),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7052,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1168,(R Z5174 u48 48),Z1168,Z1168⟩,⟨(R u34 Z2144 34),Z6148,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3045 127),Z7244,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4376 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1392 u95 95),(R Z5294 u48 48),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2357,Z6532,Z2357,Z2357⟩,⟨Z3226,Z7572,Z3226,Z3226⟩⟩,⟨⟨Z690,Z4692,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5428 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6967,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3491,(R Z7808 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z965,(R (R (R Z4822 u48 48) u72 72) u90 90),Z965,Z965⟩,⟨Z2009,(R Z5775 u48 48),Z2009,Z2009⟩,⟨(R u118 (R Z2803 u102 102) 118),Z7106,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4198 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1198 24),Z5205,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2181,Z6224,Z2181,Z2181⟩,⟨Z3092,Z7277,Z3092,Z3092⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5318 u102 102),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R Z2395 u102 102),Z6640,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3265 63),(R Z7623 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4753 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1788 u33 33),(R Z5545 u90 90),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2634 113),(R Z7004 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R Z7843 u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u68 Z999 68),(R Z4867 u72 72),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2042,(R (R Z5803 u48 48) u102 102),Z2042,Z2042⟩,⟨Z2859,Z7157,Z2859,Z2859⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4276,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R Z5228 u90 90),Z1292,Z1292⟩,⟨(R Z2236 u108 108),Z6320,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3125 63),Z7352,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R Z1497 u95 95),(R Z5343 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2504 u80 80),Z6894,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3320,(R Z7678 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1830 34),(R Z5566 u90 90),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2684,(R Z7028 u108 108),Z2684,Z2684⟩,Z3632⟩,⟨⟨Z1052,(R Z4902 u72 72),Z1052,Z1052⟩,⟨Z2083,(R Z5848 u48 48),Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z7182,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,(R Z5108 u90 90),Z1110,Z1110⟩,⟨Z2131,Z6088,Z2131,Z2131⟩,⟨Z3003,Z7226,Z3003,Z3003⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4340,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1341,(R Z5273 u48 48),Z1341,Z1341⟩,⟨Z2331,Z6472,Z2331,Z2331⟩,⟨(R Z3202 u54 54),(R Z7456 u108 108),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),Z4644,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1551 u90 90),Z5400,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2535 113),Z6929,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7777 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z926,(R (R Z4804 u72 72) u102 102),Z926,Z926⟩,⟨(R u34 Z1929 34),(R Z5677 u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2739 113),Z7067,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4156 u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5189 u48 48),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2148,Z6168,Z2148,Z2148⟩,⟨(R u127 Z3056 127),Z7259,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4396 u90 90),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1398,Z5302,Z1398,Z1398⟩,⟨Z2367,(R Z6584 u108 108),Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R Z7583 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4708,Z695,Z695⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5469 u48 48),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6977 u108 108),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3498,Z7816,Z3498,Z3498⟩⟩,⟨⟨Z970,(R (R Z4829 u72 72) u102 102),Z970,Z970⟩,⟨Z2016,(R Z5785 u48 48),Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z7117,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4228,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1236,Z5209,Z1236,Z1236⟩,⟨(R (R Z2186 u98 98) u108 108),Z6248,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3101,(R Z7283 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z478,Z4484,Z478,Z478⟩,⟨Z1469,Z5322,Z1469,Z1469⟩,⟨(R Z2399 u102 102),Z6664,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3292 127),(R Z7638 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4768 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,(R Z5550 u90 90),Z1799,Z1799⟩,⟨Z2664,Z7010,Z2664,Z2664⟩,Z3566⟩,⟨⟨(R u68 Z1010 68),(R (R Z4875 u72 72) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2051 u48 48),(R (R Z5812 u48 48) u102 102),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u118 Z2888 118),(R Z7163 u108 108),(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4288,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R Z5232 u90 90),Z1296,Z1296⟩,⟨Z2241,Z6336,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7374,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4588,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1506,Z5360,Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z6901,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,Z7697,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4786 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u68 Z1854 68),(R (R Z5573 u48 48) u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2692,Z7035,Z2692,Z2692⟩,Z3639⟩,⟨⟨Z1072,Z5060,Z1072,Z1072⟩,⟨Z2095,(R Z5865 u48 48),Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z7187,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3982 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26721 ok26721)
