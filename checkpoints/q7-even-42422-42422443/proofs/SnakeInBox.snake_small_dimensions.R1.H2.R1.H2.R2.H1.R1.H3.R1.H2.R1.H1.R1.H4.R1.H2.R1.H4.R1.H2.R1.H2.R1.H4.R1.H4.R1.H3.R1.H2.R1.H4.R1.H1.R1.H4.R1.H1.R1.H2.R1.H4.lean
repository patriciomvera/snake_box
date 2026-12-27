import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s26399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 990907372917112888) (lf 57349)) (node (lf 303139) (lf 864774695634173976) (lf 303139) (lf 303139)) (node (lf 7583948873) (lf 9150566962934502342742) (lf 7583948873) (lf 7583948873)) (node (lf 2040053) (lf 1062942977795899400) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 819744752848519196) (lf 1155085) (lf 1155085)) (node (lf 16174817425) (lf 927827290380140572) (lf 16174817425) (lf 16174817425)) (node (lf 66526426882121) (lf 909832137485139980) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224522429) (lf 8117333081340843999244) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1253525) (lf 1135009371618508858) (lf 1253525) (lf 1253525)) (node (lf 35738222026781) (lf 927851479636181036) (lf 35738222026781) (lf 35738222026781)) (node (lf 827459) (lf 111063492804646) (lf 827459) (lf 827459)) (node (lf 3178761) (lf 909808493555810324) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 702640709660016656) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 9150548933142830039098) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 1062960569982378058) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 129749620555812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1062952873400926268) (lf 1335443)) (node (lf 10847144907794593103878) (lf 7600878297068635340824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 107764958093380) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1062952873400696840) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 1135014318951071772) (lf 3154239499) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 9150422815860589019164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 860285395295158292) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 7305757406889440149516) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 1008916280780783688) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 1135030259721961516) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 945860937054306354) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 9002920916466635718676) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615890572) (lf 7084369458605781860368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490512069) (lf 8265069192104676802624) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 134153237332056) (lf 7584211023) (lf 7584211023)) (node (lf 3211601) (lf 1062957271447273510) (lf 3211601) (lf 3211601)))) (node (node (node (lf 107762072780933) (lf 963877532305375248) (lf 1098986069003272260) (lf 107762072780933)) (node (lf 8633913991695749628042) (lf 8855301930079440338968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400389) (lf 107764957872136) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 666609713080860684) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662170764) (lf 864786796906020910) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 8043744272225569259548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 1098959680724262932) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 8707754992490189996044) (lf 2023615) (lf 2023615))) (node (node (lf 10738671766) (lf 1117010366271782998) (lf 10738671766) (lf 10738671766)) (node (lf 11806492703664705601568) (lf 9150548926545760272430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 105015977639996) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 1098971775351734308) (lf 3211559) (lf 3211559))) (node (node (lf 1269903) (lf 7896134284241535614992) (lf 1269903) (lf 1269903)) (node (lf 614413) (lf 8043708267617806041160) (lf 614413) (lf 614413)) (node (lf 17248952557) (lf 76971719622664) (lf 17248952557) (lf 17248952557)) (node (lf 3490139) (lf 9003074050948594499626) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205143287027277830) (lf 864780748853870616) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11142328850567594852390) (lf 8855401009271242670104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254343) (lf 129749620613128) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329235005) (lf 990868890009763852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 1008906378532012076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 122609640030244) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 882786895388770324) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 1135039058432458864) (lf 14698373275) (lf 14698373275)) (node (lf 15369576645) (lf 8265123229802647207990) (lf 15369576645) (lf 15369576645)) (node (lf 16712081609) (lf 1062957277017636932) (lf 16712081609) (lf 16712081609)) (node (lf 3326259) (lf 909830483788398628) (lf 3326259) (lf 3326259))) (node (node (lf 6509830169) (lf 9150666003643397701648) (lf 6509830169) (lf 6509830169)) (node (lf 5302214727) (lf 9298239987019668127816) (lf 5302214727) (lf 5302214727)) (node (lf 16846315699) (lf 3758391304) (lf 16846315699) (lf 16846315699)) (node (lf 3375473) (lf 909830483788398648) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1098999263142838328) (lf 1106053)) (node (lf 1400995) (lf 1008889885857513496) (lf 1400995) (lf 1400995)) (node (lf 7583948817) (lf 9298167937122211463254) (lf 7583948817) (lf 7583948817)) (node (lf 2023543) (lf 1062947375842476040) (lf 2023543) (lf 2023543))) (node (node (lf 3020038157) (lf 878307490923020316) (lf 3020038157) (lf 3020038157)) (node (lf 11289668611578869858322) (lf 1080949679992438812) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287234073) (lf 105012756414476) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104127525053) (lf 6936777489418304241676) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237015) (lf 981891934036115520) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1080973869248479276) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 129755190755366) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1062930883168108564) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 783705503087034384) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 115455096979538) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 93462246801446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 734172510832263184) (lf 7748524331441874059332) (lf 872488965)) (node (lf 58827026571307) (lf 8855256894083166552088) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470512453668770955282) (lf 81368088477704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 1062957271447273480) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 105564055535660) (lf 9731956871) (lf 9731956871)) (node (lf 16443220117) (lf 8265006121918684200988) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675162) (lf 882786897200971796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 8707709956493916209164) (lf 909407) (lf 909407))) (node (node (lf 13745439023113) (lf 1135017070347386952) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 122608700391480) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 9003074038853966594068) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 9297996761853464100880) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 8265105220901695832128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347)) (node (lf 3293523) (lf 846770192461004842) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2617368583) (lf 1080953530431176720) (lf 1062958370959065158) (lf 2617368583)) (node (lf 33538124898317) (lf 7896107267041817853976) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832672917) (lf 122608834625544) (lf 14832672917) (lf 14832672917)) (node (lf 16980599003) (lf 666609716570521612) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422740499) (lf 963865988708352046) (lf 3422740499) (lf 3422740499)) (node (lf 135252682399922) (lf 8855419025868775440412) (lf 135252682399922) (lf 135252682399922)) (node (lf 123709890977949) (lf 105014769303588) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067577) (lf 8707773006888699510796) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 1008926176385433690) (lf 6107144219) (lf 6107144219)) (node (lf 17248559265) (lf 7084387493895012302902) (lf 17248559265) (lf 17248559265)) (node (lf 1892551) (lf 909834883244310596) (lf 1892551) (lf 1892551)) (node (lf 3309867) (lf 945853783786012708) (lf 3309867) (lf 3309867))) (node (node (lf 1564823) (lf 9150512881256066826256) (lf 1564823) (lf 1564823)) (node (lf 6241738765) (lf 8043744296414825070664) (lf 6241738765) (lf 6241738765)) (node (lf 8255348851) (lf 765693303332175880) (lf 8255348851) (lf 8255348851)) (node (lf 3408225) (lf 909824986230226994) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033271307) (lf 963859940656201752) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 8855419023669752184856) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164807) (lf 860268902083624972) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 76969572352012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1243006692703223812) (lf 1116992774085738550) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916399648923) (lf 864793387331960876) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 129755190755364) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 1062930883167944724) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888187405) (lf 5756068777307456864272) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122824) (lf 1099000917779185732) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3522871) (lf 1062952873400696868) (lf 3522871) (lf 3522871))) (node (node (lf 10805813401) (lf 6715317487938654404632) (lf 10805813401) (lf 10805813401)) (node (lf 113813078204559) (lf 8855401038958056620110) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 111055640756232) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3482023) (lf 1062952873400696888) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 882808886963765308) (lf 1597573)) (node (lf 10773348923200854310916) (lf 6715398552731947221016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 925793) (lf 9298167939321234718810) (lf 925793) (lf 925793)) (node (lf 7986798679) (lf 5906038792) (lf 7986798679) (lf 7986798679))) (node (node (lf 702640716170477700) (lf 981874339434151964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550856883) (lf 7600842270470639566876) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210438467608) (lf 1062954524816015372) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445872513899808129212) (lf 9002812825677532119052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5838921751) (lf 1080971125838446656) (lf 5838921751) (lf 5838921751)) (node (lf 68723570745373) (lf 1080977167783411756) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 801734198536060970) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 846758099712180244) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 900799095143497744) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 7896107289032050409536) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 1062964968028889170) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 103358120001574) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 819744752043212816) (lf 7748542345840383574084) (lf 1409392645)) (node (lf 102816082649227) (lf 8264979098121896673304) (lf 102816082649227) (lf 102816082649227)) (node (lf 16309248211) (lf 12818087944) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259515448) (lf 1098987168514752520) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222791) (lf 123156241842220) (lf 11745222791) (lf 11745222791)) (node (lf 16376021140) (lf 7896107269240841109532) (lf 16376021140) (lf 16376021140)) (node (lf 6510321755) (lf 1004413777510744084) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 7748515293456293724172) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846101) (lf 1080977171206242382) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581247) (lf 7379562416274619760686) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 122609640030264) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 129749620146212) (lf 3522847) (lf 3522847))) (node (node (lf 516111) (lf 9150449830861283524624) (lf 516111) (lf 516111)) (node (lf 129207314768011) (lf 9150566950839874437184) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 1099008059235991647) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 846770194340085802) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 734172511369134104) (lf 8707854105766852788298) (lf 13355835527)) (node (lf 59927477723173) (lf 9150485864056349065240) (lf 59927477723173) (lf 59927477723173)) (node (lf 120960373522580) (lf 122609640030216) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846250203) (lf 765688905285795852) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 1080971124630487086) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 9298167905236374257692) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 14965735460) (lf 16980386013) (lf 16980386013)) (node (lf 8658034801) (lf 1062926485121859596) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 1080987066810892384) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 8043645207327418089526) (lf 614467) (lf 614467)) (node (lf 1974503) (lf 945863680263340100) (lf 1974503) (lf 1974503)) (node (lf 3359023) (lf 108856349229092) (lf 3359023) (lf 3359023))) (node (node (lf 8191210140627507527822) (lf 9150548910053085855760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565261) (lf 8265123239698251857992) (lf 565261) (lf 565261)) (node (lf 7718199347) (lf 882786895388639240) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 7748515314347014651954) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10403029131) (lf 1008913529116033048) (lf 10403029131) (lf 10403029131)) (node (lf 1581231) (lf 9298167903037351002136) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951430) (lf 860280996711710732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245789) (lf 1062926485121449996) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268876947) (lf 900827140340645946) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109995) (lf 1116994970222805036) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 105014769303590) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 765693304271880212) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569869) (lf 7379382255796850196496) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 9150449853951027707962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 122608834773062) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 107758045659172) (lf 3440955) (lf 3440955))) (node (node (lf 10805780625) (lf 7895909108658213191704) (lf 10805780625) (lf 10805780625)) (node (lf 1071978770998050958) (lf 9150566958536455831630) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 134148203511816) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309941) (lf 107758045659192) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 891816086218522684) (lf 1597575)) (node (lf 56628540203047) (lf 8264925054926368129048) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510157841) (lf 9298276029010826690656) (lf 6510157841) (lf 6510157841)) (node (lf 16712130791) (lf 882808885621522440) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771370446980) (lf 1080953531236483100) (lf 85771370446980) (lf 85771370446980)) (node (lf 16308986035) (lf 7084387479601361141788) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 1098955282677751820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 76971719983116) (lf 1056879) (lf 1056879))) (node (node (lf 14429659287) (lf 1135014321366990912) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472891) (lf 1008926169741606956) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 105015306289202) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 7748515297854340235284) (lf 3326229) (lf 3326229))) (node (node (lf 8117288054694580748428) (lf 1116971880478507024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973286981) (lf 9150485886046581620800) (lf 5973286981) (lf 5973286981)) (node (lf 138554573168874) (lf 120959097602136) (lf 138554573168874) (lf 138554573168874)) (node (lf 3260743) (lf 882808885621522470) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 8707809066472044118084) (lf 4630814725)) (node (lf 837765199679471754) (lf 7600923333064909127704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 122607492284424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 129749620555784) (lf 17249018101) (lf 17249018101))) (node (node (lf 1140957193) (lf 136352529055788) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 9150485866255372320796) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 990896931314827284) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 9002893890470824935436) (lf 2056431) (lf 2056431))) (node (node (lf 87971199107220) (lf 1008923975214694486) (lf 87971199107220) (lf 87971199107220)) (node (lf 1581121) (lf 8265042160611307880494) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 120959097602104) (lf 1876165) (lf 1876165)) (node (lf 3260709) (lf 891806189405683748) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 8265042144118633463824) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 9150666030031676768320) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 76969572139016) (lf 1974385) (lf 1974385)) (node (lf 3342681) (lf 8707746001783609655338) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9739988966106397196292) (lf 878297595049787416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532865973856059404) (lf 8265069170114444247064) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134155184144532) (lf 14965997576) (lf 134155184144532) (lf 134155184144532)) (node (lf 2072701) (lf 882782497342259212) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1008901980485435436) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 122608700391460) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 765693303332306964) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627475) (lf 1135030262339436640) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 8265042165009354391606) (lf 1663171) (lf 1663171)) (node (lf 1974501) (lf 122608700555332) (lf 1974501) (lf 1974501)) (node (lf 3506479) (lf 129749620293668) (lf 3506479) (lf 3506479))) (node (node (lf 4362346525) (lf 9150566924451595370512) (lf 4362346525) (lf 4362346525)) (node (lf 7315628101) (lf 8855446071655795523656) (lf 7315628101) (lf 7315628101)) (node (lf 16443662515) (lf 1062930883167813640) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 7748524321546269409330) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11476885643) (lf 1134996726496591896) (lf 11476885643) (lf 11476885643)) (node (lf 16174669969) (lf 783712100156801052) (lf 16174669969) (lf 16174669969)) (node (lf 9076798001593970114710) (lf 860290892316508172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 7231889365801174908940) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537345173) (lf 1008913531397734458) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150619963546) (lf 1008911876090232876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 14965735462) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 7231925398996240449556) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 8264825971336519286800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 9150485882748046737466) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 111063492919370) (lf 16040943819) (lf 16040943819)) (node (lf 3277117) (lf 945864778902454308) (lf 3277117) (lf 3277117))) (node (node (lf 15100813457) (lf 9150287705672744402968) (lf 15100813457) (lf 15100813457)) (node (lf 794703) (lf 9298167932724164952142) (lf 794703) (lf 794703)) (node (lf 2007283) (lf 846770192460890120) (lf 2007283) (lf 2007283)) (node (lf 3408249) (lf 108857557303352) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 120952453791800) (lf 155653)) (node (lf 319523) (lf 900803493190008856) (lf 319523) (lf 319523)) (node (lf 5302198289) (lf 9298140915524447191126) (lf 5302198289) (lf 5302198289)) (node (lf 16980549861) (lf 1098971775351734280) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946263563) (lf 878301993364799516) (lf 1946263563) (lf 1946263563)) (node (lf 131954281660560) (lf 963856087935975452) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106505241) (lf 1004413776973873164) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104664527069) (lf 8707628891700623392780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537312389) (lf 927847087293972544) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 963880277192015916) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 115461539381286) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 945837291111645204) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 7084252365015470014480) (lf 103914386186381) (lf 103914386186381)) (node (lf 7896134315035445444742) (lf 9298122885732774887482) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 1062972121162809418) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 1062970465587003428) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 89619861889040) (lf 8707854098070271393852) (lf 1597587)) (node (lf 10847144912192639614982) (lf 7896026202248525037592) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668972421186) (lf 129755190755423) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 1098981670956531720) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 95668450738220) (lf 3154239495) (lf 3154239495)) (node (lf 12685041813) (lf 9297996768450533867548) (lf 12685041813) (lf 12685041813)) (node (lf 138003407855819) (lf 105013293023252) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007679) (lf 7453331359479384997900) (lf 1007679) (lf 1007679))) (node (node (lf 14429905047) (lf 1080973872671359048) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 1117024657037197356) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 105015306551346) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 990873288056700948) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 8264961079325340647440) (lf 270363) (lf 270363)) (node (lf 13490503876) (lf 8855365002464456196160) (lf 13490503876) (lf 13490503876)) (node (lf 7584210991) (lf 134148203995224) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 129749620555814) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1105927) (lf 981874338628845584) (lf 8707854102468317904964) (lf 1105927)) (node (lf 33538124898341) (lf 9150449835259330035736) (lf 33538124898341) (lf 33538124898341)) (node (lf 14161584277) (lf 107758515421192) (lf 14161584277) (lf 14161584277)) (node (lf 8255135803) (lf 6272559594774731063308) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 900815593925050414) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 8265105201110486532124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 1099000914557960212) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 7748542315054057996300) (lf 1958079) (lf 1958079))) (node (node (lf 10738671764) (lf 1117010368419266646) (lf 10738671764) (lf 10738671764)) (node (lf 11806492703664705568800) (lf 8855446057362144362542) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 990896933999181884) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 882803388063301668) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 8043708236831480463376) (lf 1564827) (lf 1564827)) (node (lf 6241738821) (lf 8265069196502723313736) (lf 6241738821) (lf 6241738821)) (node (lf 1974509) (lf 1062926485121237000) (lf 1974509) (lf 1974509)) (node (lf 3539291) (lf 846774590507515954) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205143287027277828) (lf 878307490654584856) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11142328850567594852366) (lf 9150548914451132366872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 134153237331976) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658419804) (lf 1062926485121433612) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1080963973643681836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 12818513956) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 891794094777729044) (lf 17249018097) (lf 17249018097))) (node (node (lf 1286173) (lf 1135039060579942512) (lf 1286173) (lf 1286173)) (node (lf 13490495621) (lf 8855446061760190873654) (lf 13490495621) (lf 13490495621)) (node (lf 2040049) (lf 1062957271447494724) (lf 2040049) (lf 2040049)) (node (lf 3359031) (lf 945859281344233508) (lf 3359031) (lf 3359031))) (node (node (lf 4362346513) (lf 9298239956233342550032) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 9298276015816687157320) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 103358119837704) (lf 16309182643) (lf 16309182643)) (node (lf 3408241) (lf 945859281344233528) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 7305793462074738245692) (lf 1138821)) (node (lf 1466531) (lf 1080947480969183256) (lf 1466531) (lf 1466531)) (node (lf 794697) (lf 9150666042126304673878) (lf 794697) (lf 794697)) (node (lf 8121147495) (lf 103358120001544) (lf 8121147495) (lf 8121147495))) (node (node (lf 3020136461) (lf 900809546141335580) (lf 3020136461) (lf 3020136461)) (node (lf 11289920815357227327522) (lf 1116978477548273692) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526963769369) (lf 76972190007308) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345131228) (lf 7231925394598193938444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691192343) (lf 1008911880586788928) (lf 3691192343) (lf 3691192343)) (node (lf 35738221912093) (lf 1117002666804314156) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 134153237332006) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 1098959680723943444) (lf 3375377) (lf 3375377))) (node (node (lf 103914654638221) (lf 819734300642869264) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646665) (lf 9150666026733141884986) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 990907373118521426) (lf 7584194605) (lf 7584194605)) (node (lf 3178821) (lf 846770192460890150) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 89619861700624) (lf 891820484265033796) (lf 1409359877)) (node (lf 58827831894059) (lf 9150404799263056248856) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698602707) (lf 105013292728328) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 909835981346619400) (lf 2039929) (lf 2039929))) (node (node (lf 13892722831) (lf 109962102112300) (lf 13892722831) (lf 13892722831)) (node (lf 12617924756) (lf 8855301932278463594524) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956933029609626) (lf 1004410478975811604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 9002857861673805905932) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31338296188949) (lf 963883583041880142) (lf 31338296188949) (lf 31338296188949)) (node (lf 516155) (lf 8043600166933097791534) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 108858027065400) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 93461307244580) (lf 3408159) (lf 3408159))) (node (node (lf 221199) (lf 7379562399781945344016) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 9150548936441364922432) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 1062972122370768988) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 93464394399786) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4764852231) (lf 1116999919636250640) (lf 8707854103567829532742) (lf 4764852231)) (node (lf 59927477723179) (lf 8043681219631762702360) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482261) (lf 122609103093768) (lf 16443482261) (lf 16443482261)) (node (lf 16980598971) (lf 8707529812508821061644) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 1008901984982138926) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220161174) (lf 9298140883638609985564) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 105015306240036) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 945832893468000268) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644179) (lf 1080983768276009050) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231151776) (lf 9150422830154240180278) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 1004413780731969604) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 1098976173398310948) (lf 3375405) (lf 3375405))) (node (node (lf 1826967) (lf 8043744265628499492880) (lf 1826967) (lf 1826967)) (node (lf 7315480589) (lf 8265105225299742343240) (lf 7315480589) (lf 7315480589)) (node (lf 7852679251) (lf 801722100888010760) (lf 7852679251) (lf 7852679251)) (node (lf 3440993) (lf 990889780730855474) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885804043) (lf 963877532842246168) (lf 2885804043) (lf 2885804043)) (node (lf 16040452239) (lf 9298140881439586730008) (lf 16040452239) (lf 16040452239)) (node (lf 118211661586583) (lf 666609717040283660) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 846753699786440716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1243008891726479364) (lf 1116999922186387510) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001394393267) (lf 900822184887795756) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 134153237332004) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 1098959680723779604) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 684626311150501904) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687883271) (lf 8043645209526441345082) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227)) (node (lf 3277113) (lf 1098981670956531748) (lf 3277113) (lf 3277113))) (node (node (lf 10805813393) (lf 6862891440528599253016) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717199) (lf 9150548944137946316878) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675405039932162148) (lf 5905874952) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3539313) (lf 1098981670956531768) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 8707746011679214305340) (lf 1138823)) (node (lf 1315106069256880132) (lf 7084333434206809341976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 794641) (lf 9150666044325327929434) (lf 794641) (lf 794641)) (node (lf 7986798647) (lf 120952453529608) (lf 7986798647) (lf 7986798647))) (node (node (lf 702640716170477700) (lf 981891931620196380) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 8264925057125391384604) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 846753699786588172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268893331) (lf 1116998271643877440) (lf 10268893331) (lf 10268893331)) (node (lf 11658900734477227884572) (lf 1008923970718318636) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925351) (lf 93464864161834) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 8117414150532183326740) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730837) (lf 927820693310373904) (lf 121508719730837) (lf 121508719730837)) (node (lf 5973286983) (lf 8043681241621995257920) (lf 5973286983) (lf 5973286983)) (node (lf 1135039063399416036) (lf 1098993770618060882) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 5906038822) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 878301992559493136) (lf 909834882774548548) (lf 2483134469)) (node (lf 129205167055019) (lf 8855274908481676066840) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569875) (lf 14965571592) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950812216) (lf 111056580591624) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706439) (lf 123158389325868) (lf 13892706439) (lf 13892706439)) (node (lf 134153036513428) (lf 8043681221830785957916) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725987057755) (lf 945837291984273428) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 882782498684698636) (lf 2105567) (lf 2105567))) (node (node (lf 48932092846089) (lf 1117005970372755534) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564859) (lf 8265006131814288850990) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 12818513976) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 93462246801444) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 9298023783451228373008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 8855446067257749012544) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 666609712007053320) (lf 16040911023) (lf 16040911023)) (node (lf 3178841) (lf 8117414162626811232298) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355901063) (lf 878287699444989976) (lf 1062964968028831826) (lf 13355901063)) (node (lf 59926403915789) (lf 9298059816646293913624) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184259220) (lf 5906096136) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846250171) (lf 801717702841630732) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 9150666010240467468316) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304989) (lf 105015977410596) (lf 15101304989) (lf 15101304989)) (node (lf 8658034785) (lf 1098955282677694476) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 1080987068958376032) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 16711999689) (lf 1004418178778546244) (lf 16711999689) (lf 16711999689)) (node (lf 3408175) (lf 115454224302116) (lf 3408175) (lf 3408175))) (node (node (lf 1318945) (lf 9298122862643030704144) (lf 1318945) (lf 1318945)) (node (lf 893021) (lf 8855419050058031251528) (lf 893021) (lf 893021)) (node (lf 16577896691) (lf 891794094777597960) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 8707746006181656166450) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476770955) (lf 1080953530968047640) (lf 11476770955) (lf 11476770955)) (node (lf 1433745) (lf 9150666008041444212760) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 765688908842614796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067180253) (lf 6567806579146423091212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537312403) (lf 963877535123947578) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 1135009369000722476) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668572) (lf 93464864047142) (lf 140752589668572) (lf 140752589668572)) (node (lf 3187075) (lf 8707628896098669903892) (lf 3187075) (lf 3187075))) (node (node (lf 85835946946058649289785356) (lf 7600743184681767469072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 9298023806540972556346) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 1004423676470984774) (lf 16846266603) (lf 16846266603)) (node (lf 3473723) (lf 1062957271447273508) (lf 3473723) (lf 3473723))) (node (node (lf 12953329817) (lf 8043483061248158040088) (lf 12953329817) (lf 12953329817)) (node (lf 1071978770998018190) (lf 9298140911126400680014) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 134148203528200) (lf 16712114419) (lf 16712114419)) (node (lf 3342709) (lf 990899676335603768) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 7748542341442337062972) (lf 1204363)) (node (lf 56628003266567) (lf 8855220865286147522584) (lf 56628003266567) (lf 56628003266567)) (node (lf 7583899665) (lf 9298276037806919712880) (lf 7583899665) (lf 7583899665)) (node (lf 16712130775) (lf 891816085010481160) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771571798148) (lf 1116982328255512604) (lf 85771571798148) (lf 85771571798148)) (node (lf 16308920467) (lf 7379535384781250838556) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357895706) (lf 105013292859412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 990868890009927692) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 927851487487967304) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 1080983764853276716) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 122607492333618) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 882786896731209748) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615939732) (lf 1134986279256424464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4899512329) (lf 9298059838636526469184) (lf 4899512329) (lf 4899512329)) (node (lf 138554371817700) (lf 122610311200856) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293511) (lf 891816085010481190) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 900827137522073616) (lf 9002956971651933814852) (lf 10000375941)) (node (lf 1053944579064422562) (lf 7896071238244798824472) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832787653) (lf 12818251784) (lf 14832787653) (lf 14832787653)) (node (lf 140754200477940) (lf 134148203937800) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10035172900632860393480) (lf 138549404860460) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796951) (lf 9298059818845317169180) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 1004423673115541524) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 7453376395475658784780) (lf 2056383) (lf 2056383))) (node (node (lf 87971199107220) (lf 1008923977362178134) (lf 87971199107220) (lf 87971199107220)) (node (lf 11806208975238779568160) (lf 8855337970971087274030) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 134155384815672) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 93464394285092) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 8855337954478412857360) (lf 1564833) (lf 1564833)) (node (lf 614469) (lf 9298239982621621616704) (lf 614469) (lf 614469)) (node (lf 1657395039200723052) (lf 846753699786227720) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359067) (lf 8707755008982864412714) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 819744752580083736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 8855364980474223640600) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 120959097602056) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 891789696731217932) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12013756563) (lf 878307492667850806) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 837769590141796396) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 108864469516324) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 801722100888141844) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111123) (lf 1135030264486920288) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 9150485880549023481910) (lf 1728707) (lf 1728707)) (node (lf 16711983305) (lf 990899682979577924) (lf 16711983305) (lf 16711983305)) (node (lf 3162419) (lf 134148203675684) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 8855446040869469945872) (lf 6509830173) (lf 6509830173)) (node (lf 6241689613) (lf 9150593976835685220424) (lf 6241689613) (lf 6241689613)) (node (lf 16577880275) (lf 1098959680723648520) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 9002902918560800620594) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13624369291) (lf 1135014318682636312) (lf 13624369291) (lf 13624369291)) (node (lf 1581201) (lf 819740897712635932) (lf 1581201) (lf 1581201)) (node (lf 53332287348809) (lf 882810539720867852) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719069) (lf 7305676342096147333132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537345173) (lf 1080966176089964602) (lf 10537345173) (lf 10537345173)) (node (lf 9224227823600260169882) (lf 1080969471201902636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668512) (lf 105015977410598) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326211) (lf 846758097833099284) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 8855121781696298680336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118210990497927) (lf 9298059835337991585850) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 122609103208522) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 108857557303332) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 9297861658262689251352) (lf 15101075617) (lf 15101075617)) (node (lf 925775) (lf 9150666037728258162766) (lf 925775) (lf 925775)) (node (lf 139104933028069) (lf 882798990016725000) (lf 139104933028069) (lf 139104933028069)) (node (lf 3424633) (lf 990900775847247928) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 129749620555832) (lf 155655)) (node (lf 352291) (lf 963853888912719896) (lf 352291) (lf 352291)) (node (lf 7584096335) (lf 8855446079352376918102) (lf 7584096335) (lf 7584096335)) (node (lf 2072821) (lf 846774590507466760) (lf 2072821) (lf 2072821))) (node (node (lf 24740957921293) (lf 837759151358033948) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 981870486713892892) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 945860934504169484) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664527037) (lf 9002776796880513089548) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286293) (lf 927848738507571264) (lf 1286293) (lf 1286293)) (node (lf 33539064438813) (lf 981894675969933356) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 12818513958) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 81369766494228) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 7379400270195359711248) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 8265123232001670463546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 1098989367538212938) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 1099008059235991588) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 138549404860483) (lf 9003074060844199149628) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8043600154838469885976) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 105012755791880) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 891820483057057800) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 100066497314860) (lf 5301985295) (lf 5301985295)) (node (lf 16443220147) (lf 7379562406379015110684) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029675210) (lf 122605479067668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 7748479264659274694668) (lf 974959) (lf 974959))) (node (node (lf 7896026202252887867526) (lf 1080973874818842696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091037) (lf 1135039055815114796) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 990896933328093234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 1062930883168370708) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 9150404794865009737744) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 9150512907644345892928) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 134155384815704) (lf 7449927727) (lf 7449927727)) (node (lf 3195219) (lf 801734195918815274) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2617319431) (lf 1008895936393117712) (lf 9003074065242245660740) (lf 2617319431)) (node (lf 24741897609229) (lf 9298023787849274884120) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443400341) (lf 122608700391432) (lf 16443400341) (lf 16443400341)) (node (lf 16980599027) (lf 666609714423037964) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 900827139535339566) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418967) (lf 9150548916650155622428) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305051) (lf 12818104356) (lf 15101305051) (lf 15101305051)) (node (lf 9445859000902036996286) (lf 909804096448970764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 12953559201) (lf 9150593962542034059310) (lf 12953559201) (lf 12953559201)) (node (lf 1958119) (lf 990895278490615868) (lf 1958119) (lf 1958119)) (node (lf 3162411) (lf 891810587452260388) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 8265069165716397735952) (lf 1826971) (lf 1826971)) (node (lf 7315480645) (lf 8855365006862502707272) (lf 7315480645) (lf 7315480645)) (node (lf 2105585) (lf 1098955282677071880) (lf 2105585) (lf 2105585)) (node (lf 3318163) (lf 882803388063350834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 900827138058944536) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 9298122867041077215256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151126) (lf 134148203995144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419772) (lf 1098955282677268492) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182728842672787832836) (lf 1080963977066709046) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 1116992771199516716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 14965997604) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 945837291111481364) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 1135043456478969976) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543813) (lf 9150593966940080570422) (lf 15369543813) (lf 15369543813)) (node (lf 1974473) (lf 1098986074036666436) (lf 1974473) (lf 1974473)) (node (lf 3424567) (lf 103359999082532) (lf 3424567) (lf 3424567))) (node (node (lf 6509830161) (lf 9298275985030361579536) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 8043744299713359953998) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 107756703219720) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441009) (lf 103359999082552) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 7453367414664683094076) (lf 1204357)) (node (lf 1315075282931302404) (lf 1116976278525018136) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 925769) (lf 8855446081551400173658) (lf 925769) (lf 925769)) (node (lf 8121147479) (lf 107756703383560) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720907) (lf 900827138327379996) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920813158002606098) (lf 1134992876326191132) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426767385) (lf 990896930777956364) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445872513900345131196) (lf 7305712370893166362636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838675991) (lf 1008913531800387648) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311917) (lf 1135017065582231596) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 134155384815654) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 7231970434992514236436) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 837748699420786704) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899528773) (lf 9298276008120105762874) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 1004423677276291154) (lf 8389500973) (lf 8389500973)) (node (lf 3195205) (lf 1062942977795899430) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 783715955024183312) (lf 8707755023276515573828) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7084387477402337886232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309215443) (lf 81370235961352) (lf 16309215443) (lf 16309215443)) (node (lf 66528305946681) (lf 108857557303304) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222795) (lf 109964249595948) (lf 11745222795) (lf 11745222795)) (node (lf 16376103090) (lf 9150449837458353291292) (lf 16376103090) (lf 16376103090)) (node (lf 9224371956382669815962) (lf 1004411578487455764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 7305793435686459179020) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 1008919577168183374) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 8264961095818015064110) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 122608834625592) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 3758407716) (lf 3473695) (lf 3473695))) (node (node (lf 778267) (lf 7600923328666862616592) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 9298122889031309770816) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 1098999263142862940) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 1062942977796014122) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 1134996725959720976) (lf 8707809069770579001418) (lf 4765048839)) (node (lf 59926403964941) (lf 8265042148516679974936) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443285653) (lf 115461539381256) (lf 16443285653) (lf 16443285653)) (node (lf 16846315739) (lf 9002677717688710758412) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 1008913530592428078) (lf 5570453523) (lf 5570453523)) (node (lf 135252682399894) (lf 8855446047466539712540) (lf 135252682399894) (lf 135252682399894)) (node (lf 14832853149) (lf 122607492284452) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 8707809035685718540300) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644171) (lf 1135026963804553306) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 7379562420672666271798) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 945863679390810175) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 103358120001572) (lf 3391789) (lf 3391789))) (node (node (lf 1564815) (lf 8265105194513416765456) (lf 1564815) (lf 1564815)) (node (lf 761925) (lf 8855401035659521736776) (lf 761925) (lf 761925)) (node (lf 7852679219) (lf 81367618715656) (lf 7852679219) (lf 7852679219)) (node (lf 3490145) (lf 7305793456577180106802) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033517067) (lf 981891931351760920) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 8855446045267516456984) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164759) (lf 105012755988492) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792886373586534460) (lf 882782497342275596) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1243008891927830532) (lf 1135007172595253302) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 103916399583387) (lf 1008908577555300396) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 134148203995172) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 846758097832951828) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237020685) (lf 6715299469142098378768) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 8265006138411358617658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742763) (lf 945864779774967878) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 891820483057057828) (lf 3359035) (lf 3359035))) (node (node (lf 12953329821) (lf 7084252369413516525592) (lf 12953329821) (lf 12953329821)) (node (lf 1071978770998051014) (lf 8265123242996786741326) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675407238955417700) (lf 120952453365768) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3178869) (lf 891820483057057848) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 7453376421863937851452) (lf 1204359)) (node (lf 10773348923200854310916) (lf 7379481339386699038744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 925713) (lf 9150666047623862812768) (lf 925713) (lf 925713)) (node (lf 7986667575) (lf 129749620293640) (lf 7986667575) (lf 7986667575))) (node (node (lf 79174300680324) (lf 1008895937198424092) (lf 79174300680324) (lf 79174300680324)) (node (lf 16308953267) (lf 7084369465202851627036) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 1062972117002059788) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872510601273245884) (lf 882782497342423052) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10268893319) (lf 1116999922857476160) (lf 10268893319) (lf 10268893319)) (node (lf 12953559227) (lf 1080981565829988396) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 882810541734133802) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 8707709960891962720276) (lf 3277077) (lf 3277077))) (node (node (lf 121508719730829) (lf 1008885487811002384) (lf 121508719730829) (lf 121508719730829)) (node (lf 4899528713) (lf 8265042170506912530496) (lf 4899528713) (lf 4899528713)) (node (lf 1135039063399416036) (lf 1098993765584724050) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162439) (lf 120952453529638) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 837759150552727568) (lf 8117477227315245695044) (lf 2483200005)) (node (lf 129204361715851) (lf 9297996766251510611992) (lf 129204361715851) (lf 129204361715851)) (node (lf 16309182611) (lf 12818104328) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710259286072) (lf 1098989367538040840) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13892968591) (lf 131952334995500) (lf 13892968591) (lf 13892968591)) (node (lf 16376103060) (lf 8265042150715703230492) (lf 16376103060) (lf 16376103060)) (node (lf 53332555816989) (lf 105013293285396) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 8117450174931155845132) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210772) (lf 1135020368882270286) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 9150449847353957941294) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 6376063032) (lf 1941733) (lf 1941733)) (node (lf 3195173) (lf 846770192460890148) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 7600959357463881646096) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 9150593972437638709312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 76968229961736) (lf 16040714415) (lf 16040714415)) (node (lf 3211609) (lf 8707709972986590625834) (lf 3211609) (lf 3211609)))) (node (node (node (lf 108861718642823) (lf 89620398571544) (lf 1062970465587003480) (lf 108861718642823)) (node (lf 59927477723149) (lf 7896134288639582126104) (lf 59927477723149) (lf 59927477723149)) (node (lf 134154513055892) (lf 12818513928) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846119099) (lf 76969572335628) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 9298275991627431346204) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 107764957872164) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 8707854071681992327180) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 1117015863829921888) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 8855301946572114755638) (lf 1614019) (lf 1614019)) (node (lf 2040039) (lf 107764958036036) (lf 2040039) (lf 2040039)) (node (lf 3440943) (lf 5906038820) (lf 3440943) (lf 3440943))) (node (node (lf 2214830105) (lf 8265123208911926280208) (lf 2214830105) (lf 2214830105)) (node (lf 761869) (lf 9150566955237920948296) (lf 761869) (lf 761869)) (node (lf 16846332147) (lf 909808493555515400) (lf 16846332147) (lf 16846332147)) (node (lf 3228003) (lf 9002893911361545863218) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13624254603) (lf 1116982327987077144) (lf 13624254603) (lf 13624254603)) (node (lf 1974447) (lf 9298239960631389061144) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 860285394758287372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180221) (lf 765688906225369100) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537312403) (lf 981886984287633466) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 900825483422728236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958095008) (lf 105015306240038) (lf 123709958095008) (lf 123709958095008)) (node (lf 3219847) (lf 9002776801278559600660) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 7895891089861657165840) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 8265042167208377647162) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 1098987168514957382) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 1098986069003108388) (lf 3506491) (lf 3506491))) (node (node (lf 15100813465) (lf 8264843990133075312664) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 801734195516096520) (lf 16712114419) (lf 16712114419)) (node (lf 3252619) (lf 1062957271447273528) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 8707773033276978577468) (lf 1335435)) (node (lf 10846928735012479320070) (lf 9150368770466037219352) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7584096273) (lf 14965792776) (lf 7584096273) (lf 7584096273)) (node (lf 16712130743) (lf 909830483788398600) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 1116999920441557020) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 8264979100320919928860) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 122605478903828) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 1062926485121597452) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 963880284506996808) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 1080987063388209196) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 860290894866645042) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 9002893894868871446548) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939724) (lf 8264925050528321617936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166948361) (lf 7896134310629814681664) (lf 48933166948361) (lf 48933166948361)) (node (lf 138554573168868) (lf 129755190755416) (lf 138554573168868) (lf 138554573168868)) (node (lf 3342663) (lf 103359999082534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 927831143100301328) (lf 990899676335767620) (lf 13221601413)) (node (lf 1053937981793255562) (lf 8043645190834743672856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443482323) (lf 14965735432) (lf 16443482323) (lf 16443482323)) (node (lf 2056315) (lf 1098999263142838280) (lf 2056315) (lf 2056315))) (node (node (lf 9731956877) (lf 819750800632234030) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 8043708243428550230044) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 1062954525352886292) (lf 8389402717) (lf 8389402717)) (node (lf 2023663) (lf 7748524300655548481548) (lf 2023663) (lf 2023663))) (node (node (lf 87971199107220) (lf 1080981569252753494) (lf 87971199107220) (lf 87971199107220)) (node (lf 11806492703664705601592) (lf 9150485876150976970798) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 882810542942093372) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 990885382684229668) (lf 3326245) (lf 3326245))) (node (node (lf 1826977) (lf 9150485859658302554128) (lf 1826977) (lf 1826977)) (node (lf 761931) (lf 9298276011418640646208) (lf 761931) (lf 761931)) (node (lf 16175194349) (lf 882782497342062600) (lf 16175194349) (lf 16175194349)) (node (lf 3391835) (lf 1062942977796276266) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 878301993096364056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 9150512885654113337368) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 122610311200776) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366109) (lf 945832893064970252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 900827140072210486) (lf 14161240211) (lf 14161240211)) (node (lf 67623924883483) (lf 864791188308672556) (lf 67623924883483) (lf 67623924883483)) (node (lf 794719) (lf 111063492804644) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 81367618846740) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 1117024659922944112) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 8265069186607118663734) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 990899676537126980) (lf 2040037) (lf 2040037)) (node (lf 3195187) (lf 882808885621522468) (lf 3195187) (lf 3195187))) (node (node (lf 2214797329) (lf 9150593946049359642640) (lf 2214797329) (lf 2214797329)) (node (lf 7315431437) (lf 9298167929425630068808) (lf 7315431437) (lf 7315431437)) (node (lf 16577880243) (lf 2550431752) (lf 16577880243) (lf 16577880243)) (node (lf 3244397) (lf 9002920932959310135346) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13624500363) (lf 89620667007004) (lf 13624500363) (lf 13624500363)) (node (lf 1974465) (lf 864776894657429532) (lf 1974465) (lf 1974465)) (node (lf 66526963769431) (lf 882782499154460684) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224653533) (lf 7748398199865981878284) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268876933) (lf 1116994973108994106) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 1116998268757737516) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 107764957872166) (lf 843877) (lf 843877)) (node (lf 3408135) (lf 882786895388934164) (lf 3408135) (lf 3408135))) (node (node (lf 85837127663781805736230924) (lf 9150269686876188377104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 8265069188806141919290) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 990902975072010314) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 1062958370958917668) (lf 3375425) (lf 3375425))) (node (node (lf 8265006124671490523280) (lf 819738698689380376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 647185) (lf 8265123247394833252438) (lf 647185) (lf 647185)) (node (lf 16980582645) (lf 891806189405683720) (lf 16980582645) (lf 16980582645)) (node (lf 3449251) (lf 111056580591672) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1062970465587003448) (lf 77978150488493595035746308)) (node (lf 417827) (lf 981868287690637336) (lf 417827) (lf 417827)) (node (lf 6510206993) (lf 9150593984532266614870) (lf 6510206993) (lf 6510206993)) (node (lf 2007269) (lf 97862440861704) (lf 2007269) (lf 2007269))) (node (node (lf 1946296333) (lf 864780749122306076) (lf 1946296333) (lf 1946296333)) (node (lf 63225878470707) (lf 1008892084880769052) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769417) (lf 945832893937762316) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664395965) (lf 801717703244398604) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1220741) (lf 981890282822516800) (lf 1220741) (lf 1220741)) (node (lf 68723570860077) (lf 1008916274136809516) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 120959097602086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 990873288056438804) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 7895909104260166680592) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466154191170060422) (lf 8855446063959214129210) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 115461539430482) (lf 8389533805) (lf 8389533805)) (node (lf 3522881) (lf 801734195516096550) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 878285499884830736) (lf 7453376426261984362564) (lf 1089541)) (node (lf 32438747504683) (lf 8264961083723387158552) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 76972189384712) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 107758045659144) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 102265520603180) (lf 9731956875) (lf 9731956875)) (node (lf 16443138197) (lf 8043645193033766928412) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 846753701665669132) (lf 974943) (lf 974943))) (node (node (lf 1253401) (lf 1117002671837872200) (lf 1253401) (lf 1253401)) (node (lf 1135012671898730652) (lf 1135043453861691436) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 107764957872184) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1098959680724205588) (lf 3522845) (lf 3522845))) (node (node (lf 778273) (lf 7084387473004291375120) (lf 778273) (lf 778273)) (node (lf 6107553867) (lf 8043744292016778559552) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 1062970471157170268) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 6936777505910978658346) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764803079) (lf 1008913528579162128) (lf 8707773038774536716358) (lf 4764803079)) (node (lf 59926403964965) (lf 7600959361861928157208) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443482309) (lf 108858027065352) (lf 16443482309) (lf 16443482309)) (node (lf 16980599019) (lf 6936642381429482881036) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 927837191689322542) (lf 5570207763) (lf 5570207763)) (node (lf 104465887019158) (lf 8265123215508996046876) (lf 104465887019158) (lf 104465887019158)) (node (lf 139103322218715) (lf 14965588004) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105473) (lf 8117477196528920117260) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 1008926174237950042) (lf 3959660571) (lf 3959660571)) (node (lf 17248559293) (lf 9150666020136072118318) (lf 17248559293) (lf 17248559293)) (node (lf 2023655) (lf 909834889686761540) (lf 2023655) (lf 2023655)) (node (lf 3244331) (lf 909824986230177828) (lf 3244331) (lf 3244331))) (node (node (lf 1237135) (lf 8855364976076177129488) (lf 1237135) (lf 1237135)) (node (lf 5033730061) (lf 9150512912042392404040) (lf 5033730061) (lf 5033730061)) (node (lf 1990771) (lf 81366276538376) (lf 1990771) (lf 1990771)) (node (lf 3375457) (lf 891810587452309554) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2885787659) (lf 927848735823216664) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 8265123213309972791320) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 134155384815624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658288700) (lf 765688905285812236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1243008891927830546) (lf 1080971125167358006) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 103916399648939) (lf 1135007169977434156) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 120959097602084) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 81369766330388) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537051025421) (lf 1135043458626453624) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026930679425286276) (lf 9150666024534118629430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040009) (lf 1098986069003329604) (lf 2040009) (lf 2040009)) (node (lf 3506487) (lf 990895278289027108) (lf 3506487) (lf 3506487))) (node (node (lf 6510092321) (lf 702645107706527768) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 8265105228598277226574) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 108856349065224) (lf 2007157) (lf 2007157)) (node (lf 3457393) (lf 990895278289027128) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 7748515319844572790844) (lf 1335429)) (node (lf 1315106069726666786) (lf 1134990677302935576) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 598033) (lf 9150593986731289870426) (lf 598033) (lf 598033)) (node (lf 8121147447) (lf 111055640920072) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720901) (lf 963877533110681628) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920815357025861650) (lf 6715398554930970476572) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12691900407449987498056) (lf 1004423672578670604) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445872513900345000124) (lf 8707664920497642422284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838659591) (lf 1080969474624847936) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311901) (lf 1008919572671741996) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 860285396771553322) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 7453331363877431509012) (lf 3490065) (lf 3490065))) (node (node (lf 103914386137229) (lf 864770297587662864) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 7600959383852160712768) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016824881924623630630956) (lf 1062964973599031378) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 97860293378086) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 878297594512916496) (lf 9002902928456405270596) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 7379535382582227583000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14430134419) (lf 122605478772744) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259515480) (lf 1062958370958917640) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 13892706443) (lf 119857706909740) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513428) (lf 9298023790048298139676) (lf 134153036513428) (lf 134153036513428)) (node (lf 1810525) (lf 909832138022010900) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 7453367388276404027404) (lf 2105591) (lf 2105591))) (node (node (lf 48929945329673) (lf 1008919579315667022) (lf 48929945329673) (lf 48929945329673)) (node (lf 516143) (lf 9150404811357684154414) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 115461539381304) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 103358119854116) (lf 3490079) (lf 3490079))) (node (node (lf 778263) (lf 8265006115321614434320) (lf 778263) (lf 778263)) (node (lf 129206509461643) (lf 8265123235300205346880) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 1099008064269221996) (lf 16040943791) (lf 16040943791)) (node (lf 3408215) (lf 7231970447087142141994) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79187223900077411688054791) (lf 1135014318145765392) (lf 1062960569982320714) (lf 79187223900077411688054791)) (node (lf 33538124849165) (lf 8855337958876459368472) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184259268) (lf 115455096930312) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846315707) (lf 76968364376076) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 1080959579020197934) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 9150593952646429409308) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 12818251812) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 990868890010189836) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 1135026965952036954) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 7600923349557583544374) (lf 581699) (lf 581699)) (node (lf 16175128777) (lf 945863686705791044) (lf 16175128777) (lf 16175128777)) (node (lf 3457325) (lf 107756703383588) (lf 3457325) (lf 3457325))) (node (node (lf 1826959) (lf 8855401004873196158992) (lf 1826959) (lf 1826959)) (node (lf 892997) (lf 9150548940839411433544) (lf 892997) (lf 892997)) (node (lf 8255332403) (lf 846758097832804360) (lf 8255332403) (lf 8255332403)) (node (lf 3514795) (lf 7453367409167124955186) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 9150593950447406153752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 105012756004876) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245805) (lf 76971719835660) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268876947) (lf 864793393975787578) (lf 10268876947) (lf 10268876947)) (node (lf 138001394393259) (lf 1080966172666970156) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321753) (lf 134155384815652) (lf 6510321753) (lf 6510321753)) (node (lf 9482761497348356702400) (lf 1098959680723795988) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51131384569877) (lf 7084234350616960499728) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 8855301948771138011194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 108858027212870) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 945863679390810148) (lf 3391803) (lf 3391803))) (node (node (lf 15100813469) (lf 7379400274593406222360) (lf 15100813469) (lf 15100813469)) (node (lf 999912930287337614) (lf 8855419053356566134862) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675407239156768868) (lf 129749620129800) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3277173) (lf 909834881834975288) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 7748524327043827548220) (lf 1335431)) (node (lf 30239724199943) (lf 7895990173451506008088) (lf 30239724199943) (lf 30239724199943)) (node (lf 7584096329) (lf 9298240000213807661152) (lf 7584096329) (lf 7584096329)) (node (lf 16712130803) (lf 134148203675656) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771571798154) (lf 1008913529384468508) (lf 85771571798154) (lf 85771571798154)) (node (lf 12550824083) (lf 9150404801462079504412) (lf 12550824083) (lf 12550824083)) (node (lf 67626072694811) (lf 1098983321835044876) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056891) (lf 909804095509299212) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 1135012670153392192) (lf 12282175639) (lf 12282175639)) (node (lf 106115557187741) (lf 1117010363385823276) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 105014769680426) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 7305793440084505690132) (lf 3293461) (lf 3293461))) (node (node (lf 6936696433977169445004) (lf 1080943082922672144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166964745) (lf 8855337980866691924032) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957302051044) (lf 1099000918718709842) (lf 131957302051044) (lf 131957302051044)) (node (lf 3211591) (lf 129749620293670) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 8707773037675025088580) (lf 4630683653)) (node (lf 129205167022219) (lf 7379562404179991855128) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361377491) (lf 105015306240008) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130805) (lf 115454627168264) (lf 16712130805) (lf 16712130805))) (node (node (lf 1187857) (lf 136350381572140) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8855337961075482624028) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 122605479329812) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 8707745985290935238668) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 981902379597906006) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564847) (lf 9298023799943902789678) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 14965997624) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 882798990016725028) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 8043681215233716191248) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 9298167925027583557696) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 765688905285599240) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277145) (lf 882798991359115306) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40133852274697) (lf 783715955561054232) (lf 1099008059235991640) (lf 40133852274697)) (node (lf 11068316684945203691532) (lf 8043708241229526974488) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1098999269451923604) (lf 6376062984) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9298289549712696230074) (lf 846753699786424332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262908952) (lf 864786790262095916) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16980353181) (lf 107758515421220) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 9003074034455920082956) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 1117015865977405536) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 1892553) (lf 107758515585092) (lf 1892553) (lf 1892553)) (node (lf 3457327) (lf 120952453529636) (lf 3457327) (lf 3457327))) (node (node (lf 2214830097) (lf 8855419019271705673744) (lf 2214830097) (lf 2214830097)) (node (lf 892941) (lf 9298140907827865796680) (lf 892941) (lf 892941)) (node (lf 16443662547) (lf 81369766199304) (lf 16443662547) (lf 16443662547)) (node (lf 3260771) (lf 7453376416366379712562) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11476787339) (lf 1116999920173121560) (lf 11476787339) (lf 11476787339)) (node (lf 12953444497) (lf 9298275989428408090648) (lf 12953444497) (lf 12953444497)) (node (lf 1108007568553853078) (lf 105012756152332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067049149) (lf 6936741460621285212172) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1220755) (lf 1008908582051905594) (lf 1220755) (lf 1220755)) (node (lf 9224227824150620029082) (lf 981890277923356716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 12818251814) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 801722101290909716) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 8043465042451602014224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 8855337977568157040698) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 1004418179181199434) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 909835981346619428) (lf 3522875) (lf 3522875))) (node (node (lf 12953329809) (lf 8855139800492854706200) (lf 12953329809) (lf 12953329809)) (node (lf 647241) (lf 9150593980134220103758) (lf 647241) (lf 647241)) (node (lf 16980549875) (lf 93462246801416) (lf 16980549875) (lf 16980549875)) (node (lf 3375481) (lf 1098986069003108408) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 990895278289256508) (lf 1597579)) (node (lf 10847144912193109418018) (lf 7379517368183718068248) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12396716473472877395984) (lf 12818571320) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16577880279) (lf 103359999082504) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 1134996726765027356) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 8855274910680699322396) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 105013292875796) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 7231970430594467725324) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 1008916278633300040) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 1117015860944044076) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 882810542271004722) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 9002902902068126203924) (lf 3490073) (lf 3490073))) (node (node (lf 8117414155484147122316) (lf 8855220860888101011472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973286921) (lf 8043708263219759530048) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 129749620613208) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 1062952873400696870) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 963859940119330832) (lf 1062957271447437380) (lf 13221666949)) (node (lf 1053944578863022218) (lf 8265006119719660945432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832787605) (lf 105015977410568) (lf 14832787605) (lf 14832787605)) (node (lf 8389615707) (lf 1099008059235991560) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 837765199141748782) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 8265069172313467502620) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 1062972117538930708) (lf 6510321693) (lf 6510321693)) (node (lf 2023647) (lf 891789697939456012) (lf 2023647) (lf 2023647))) (node (node (lf 10268885140) (lf 1080981571400237142) (lf 10268885140) (lf 10268885140)) (node (lf 96718788228421268288241696) (lf 8265105211006091182126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 882808887433527356) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 1062942977795899428) (lf 3162407) (lf 3162407))) (node (node (lf 1269911) (lf 9298059812248247402512) (lf 1269911) (lf 1269911)) (node (lf 893003) (lf 7896134315027861192776) (lf 893003) (lf 893003)) (node (lf 1974511) (lf 891789696731021320) (lf 1974511) (lf 1974511)) (node (lf 3440987) (lf 8707854088174666743850) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143286557491204) (lf 837759151089598488) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142112669538808283150) (lf 8265105198911463276568) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106587159) (lf 129755190755336) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329366077) (lf 76971719819276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 981884785264377910) (lf 14161436819) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 900819985864507436) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 115461539381284) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 846758097832935444) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111115) (lf 1117024662070427760) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 9150512902146787754038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876169) (lf 1004423676336767044) (lf 1876169) (lf 1876169)) (node (lf 3309875) (lf 891816085010481188) (lf 3309875) (lf 3309875))) (node (node (lf 4362346521) (lf 9298167898639304491024) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 9150666034429723279432) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 93461307228168) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 882808885621522488) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974417) (lf 900805692213264412) (lf 1974417) (lf 1974417)) (node (lf 53332287348761) (lf 891817738975625228) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224653501) (lf 765688908372852748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268876933) (lf 1116999922454822970) (lf 10268876933) (lf 10268876933)) (node (lf 35738222026797) (lf 1135012667535654956) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 122608700391462) (lf 942181) (lf 942181)) (node (lf 3457287) (lf 891794094777892884) (lf 3457287) (lf 3457287))) (node (node (lf 86322065875085) (lf 9297843639466133225488) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 8265105217603160948794) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 1004423676739420234) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 945866977925742628) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 837753097467297816) (lf 1335331) (lf 1335331)) (node (lf 6510207049) (lf 8855419057754612645974) (lf 6510207049) (lf 6510207049)) (node (lf 16712114405) (lf 93464394285064) (lf 16712114405) (lf 16712114405)) (node (lf 3473785) (lf 1062960569982206008) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p26399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfe3c486fe8f0f1e243c347778f121dda3b4c7890ed106ce3e781b28e4b1f3c392477b8f9e1f02387c7cf0e1d001e3bd80068e7b1dec39e47098ef61c223b0c77b0ec11be63e286f88f531f143d446fb8fd21bea3f3c7e90fcd1d5e3f487568e9f1fa43a747b18ffa1ec23f7c80d10151ef640687bc8edf20343b7474d901a1d323eac8190fa91bf640c86fc8f7720643dd47ad90321eb23b6c8190ed91d8e40c87628fbf1f7c3f747b78fbe1eda3bcc7df0ef11dae3ef876a8f6b201c3da47a1900e1e82398c8050e611bc640286f08f4720143d146ab903e1aaa3edc81b0d551f6641086aa8faf207435547d5902e1aaa283c7d70a0d1f4e3ea85068e631f4c283472f8fb6141a396c7d90a0d06ce39781b28e531cb40d946ff8e6206ca37ec7290365013e37e804e8df71bfc02740078df6001a37cc6f9000d1bc6378800685bf0cac16f42e386560b8a172c32b05c9126626f849888cb1384232446789c2119a214c353085113c626e84f0a1ff079c88250f1866643fa838c4e720e113ee27284faa1db0cc487650e189d24382877c20921e1436e19990eea13f1b6484f456f8ade436a85ac359216942de1ac90b6a173178c85c50a986b242a210ac52d0429426e0f7909aa13b0cac84e50ad86b242b284ac34f212942661aa9098a0eb0d5483a50a789ce429a835c4cf20d509be19b826e87eb13ac1fa4239841208e211ec209047908ee104823a86cf0d541b344a589ce12921dac35907690ece1ac83b287df13ac1f743ed89d60fb21f9c4eb07e50b2619a82c8859b0cd416642fb86660bea17ac33305e90bce19982f2847f082411f443986b610e21c3c357070d11e6274847888ef13a423b447589d211d2163c335058d0b2e19a82ca8543082c1504241841209021c4c35707110e161ab838487030d5c1c0438386ae0e0a1dbc359076d0ee61ac83b888e313a4238447389d211ca1a5c331069512b627384ac8953139c25444a789ce129a255c4e7095513d627284f489e7139427944f989ca13e2874c20921d141f6274907ca1070cd4841510f851a4314075510d8f961c763fe871c8e571cac0d9510b818e43e23b2c7fd0ec944262f5835f0f221fc2883c0c521f102c605880ad00490d7e1a6835ea20b137436c84f089ef134427b510383b20c04880c14702ed1c9e3c48726a1e7079c87950ff8c960bd287ec335022e0b1a87dc7cb0ff71ff43fd50f9869a00dc07490d306bd43de1ad835508a92bc65788aad15420bfc54550f589d2188c1bc847697032eac1808b80a1e7137436c84f121420d02878c3590b021492578d0f115fa0c04578506f807641ba17bc33305ed0a36103828ca1e30c141858b70a1df192c17b50ed8dc20d2a383c7c50e0d0be619982f8a1d70ccc32582f8a1d3160403e823e8b6716cc2d78524845f0814033822e89f71ba427d50e7891a2f2a872c48508fe120c5ed50e3a1c604cc0978e44a1c73a640968e48a06b0f541e883c12069438608c8474a1bf06d486ec1bf0275436e102806d045d1e463e28790a1b306d40df8140a1af031c01a907f21ab41e407447178f8a1c5a869c7930e331dec38c50d18a26145432b50cf86621bb40fd834aa19b1bb427c50cb8b460cbc04f82628fc7202c40687e2a1931b3c19f50c78a5a15b41028067042a08b43a28732a18b1d6c38850c3a15e1b6c36250bd8dda42f2860c133025e3bf23adc8050eb542fe2c58587164142f627281fb09f507c60f890bb815603020a1c1430a6214b482241439ee614a47ba413f827e06dc0a150b981be10e2160c32d05811e36381878ca13f0ca484f50b780ea0ed285ac15702a60ed2859c4e90b3a00940a881d08ea320643a850b1837607340604723901a1c8a857c6470c8a149204dc5790b6d025e04b800b013542b603a83b6a157052424d43f189d602d41f850a980ea0ee2853c64d086212a2852c57d0a49428e29a85750b2d42863c287cd8f9e1f3284fc1e706854276321814f05c516a619986530b521b1284dc4e509a613da84cc03f06cd06862fe868e833f067c0da81a0a12f031407550958a8601341b850938422424602e908f8e6a1c0e4038702a11b0f3c802508b87a6400a109c201042542261eb9004a10f19742f64215840200cc12982148feb080412182148fbb1fd43ee50858cbe17b237bc6f70fde17b2841c62702460b2a840c0c701d541fe2988214a0fb189c0918474a0f703ac83cc7390e2b1f7c38a50778c6e18e43625075807a0d9a839c6350e3f1c7c3e78800a0e31924254506f80e60242836c4e509f503461ac858100fa0eda067c0d1019e07421f8c5b507e11a561258f3c8d271a4c35686948f4f014c012479f89d60fc23cdc7430f2f1f143cd4795900a1e7a379c6f30f291d1640287448ebb1bdc3d346f58dea1e5a3a0c741100e1d7239fc8050e7d1d1e3fa87468e1b1fa4386459d823a048401245998b3a142c2cc4115823e046c0124113822a044c012506b8c92055c25441b1836206ac32082e50cd241a63b6881910110d061948340a0cf021405d5065836e06fc0ce5063a0c63ffc1ee8feea0c70f2c1e38ff48423080410850618d6a1ab40aa82f6a0bf2f6420989baa0bb102c20783f71389416e206841107f62f0a014d05b20ba00a40168e40a0bb416c6e380331b65416e0158031006a36d282cc1e7067d) (q (ReplayFast.packedGroup 6 0x1a1c193522d86122ba2915c335066e0cc4594cb2905a6284a905ccc524424534905522582c60ccc198816f064e33ea682c0e919ee04c46824cf58b9a489467a4d03818e03146818cf524530ccc19a80df81be178c15052278aea164a912c333066a171c2e582a101be340a911c2130dee1ce290fccc504a2090c90f4b5597720b4c5aa522186660cdc90d4ae595fa0b3c572521f9a1233c48a6c333066e453290ec39d06bd486e0398238a43300d407490790425485e2a48386a42b17440668426a42704c407452118d6a1b0431d520f842217ac906c7df0e71482e684825318dd48262e685eaa40f040409e51e1890a4782902c32b0c821f52901d203240a2f0c20489b8a40b107420289b4a40726ec5e2840717b117762f085dca403190433451ff806a08328fec08703ae05e28fdc53f20e947de357847696d72dac54c860523ed47e60df84aca3ef2dcc1888ae896d7135c5b984cd16d618fc2698b6d095e47d45168ae903c21b342f3858d0cc6204c30087cd16e2122c27851f5889604fa8f9c02d0a6247c602f908f04251e9e0e880d90f4d47be0b08655095147b636d91eb8bfa18ea8f4c6e50c75479e05380a90049431e26986e5218d444e88983428ffb051c32082e283f707ec3fe42c38dca41b2088c61502220b0a8f2c311044e45428f1c4c102f14786086860d08c9477e14291dd8bce0aca8c3c53306bd1da63b487d0a17f183c1698630980f301c85f8b1ca1cf076c8c350e585a6042c30782c2980f42fc2c68c1694bf301c5378a4d0902297a603d0e521ce301a8e9cb1f160e12345044bcfa3a62f3a8edc489090e27e28ecc16f02e239228e9c48923a5475e0918478a3ab12cc4fd4bcfa3aa2f3c2458a48a3ab11f423f8a50a3a7121c23d8a6281bb183431940d981ba03640e851d188fa27c28e7c58b0b0e2c9a565c4bd097e12c456551cd885611c28e5c0f7004947260828196a35b055418d8196a35746ac8d689dca357104c8d551c78d9e18fc25b9146a38b0ccc0aa81d0a387132427c5165816616ac8b251c182aa0be28b0c05722c146fe0f690eca2ef08f42d69176a37b0fec5fb51bb982a0fe45fd51b9a37230544f0840717f546e68dc841d08122fda8dcc9dd080a27228dbc5b5016a0fca8c8c111232146d617f8227226146ce172915f068146c60f39111844e0bfc321814f22220b948afc76f0efd1d3e039857704791d2e2d182ff044e09643a5874f0ea21e0c13181a5222d0c7e18f915ea35f079c88851ad87f22722896c643225946ae1fe8bf6a353089c17f82590e961d3c3a8878304c61a641a051a787f2104c20589b4a34b1df41a15187828e190c25a80ff85ca461c0bc40f181e203fc01251a3885611d28d0c057026d467e2bf823ea33b18fc334519ba30e05da8ccc11b058d465e09184768363089c0d8519588561adc254519386b60d6425351918c2a0b028c7c6ad0d624636255918b83821e7a8c4c72702f1461e3928774a30b07042555183885641f28c0c1eb2175453e0f7914ea2ff07bc27a517d83f213d28bdc30b22c545e638e8781068545de2c0879ea2eb15341c3517383f213ea8b8c6dd09e545be37484f2a2db1dec0a4863f0366117c24c516b82ae13240ce516983f245528b3c27f0b3145961bb83f2a2c70d040bc913d8e4a1e12859d13d06bd054e04790b282a305440a98024a2c3042c09b515f82aa43aa348c6af0d6e1a428aec61f0d8917762ee86c4a2b7169c13151598ca60be28abc4a90d6e11d28aac6df09ed454e0a3830102f144a61879128a26f0c2489b5151828e1904172514f8dd213e28a6c5770475452e374909aa2931b3c8a3c341228b19a48a1c7ef0efd450611382e489ab1b7c26a513f81f604fa89ec73d0f2544ee08a82cca27319542565137828e13040ed87c90e46021c0bc51358076024a14fc64f02b20a7c17d51218b0e1b2c26181490c7e0e9c3349121093544ce391872a8e4f1c9c40a5131829e190c172512f9cfe094c7de512d829e126a895c3750a4944a63678340a24f07040605125829212ec31f849aa24707bc26984f4a2431dec409511f8d0a116284bc7e10ea21db484b82628363190433481b110121d44131511d82c21954255511b86e60fba88cc37307e61af423b51178dae0d0288ac1f920d9444e387878489ab135486351118db20d02884c013047d44160a38178a1af01d404c50cd8d2e0d023f5c7870fd543260fc84f8a18f07bc27c50ab832a13e284bc1ab05c9424e2698198a10f1d743c7507f8c7e1262833c1c7028141663f786688fb306cc3ec48218b560fca40fc52f221120761b98476903718fc3e248198d9a205e26084f0901b00b4849480b8a52421a403c531210920160eb906689ef139427b47fd89ca43323fac32921911fa610090d68f9f094c86347c589be42aa3e0c03520fd0ea629887f4851300dc84b41a18db60682103c20705110836100820c86870ca41a14263865e098a116c20504590dc61a883a8865b0d3c1b842c3865a0b0a111c2030445087e101821e8443080c110421d84060872132c32f04c9097e197825e85c30cac1704261865e0982107c201041d0a3e103828e8517081c14547898652416219fc329067d0cf6194833c86770ca419d442786a6109a1b6c34f06d90dbe1a7836e88470d4c211442586a6109224dc4df0935) (ReplayFast.packedGroup 6 0x3141a68335066e0cc40b78309060232341e28c910d062d5c59b828700cb30d41018333066e086410b872f0de215ac03282409993090c1288c71229a324264dc2432442345216bc2b905ad318e097805e987f090c9108d0e969714ec5a4c5750b352bce3c388028ec30a3c3b0872e8adb1b541a14495861e2bca035c05919aa12546674049840601ac0248006892b332c61a82b918da1aec0e1856d09fe14ac2978ce919d62d2c5a48c3f1936111466f844b019a339c254828d18de1d7c66e87a9092a10a261fc0c5006e03a4862828c969349946648c3505720ccc19a8331024e0b549158b49044e2b725a5d26519920ccc1988b4b05b6334c34283270552058c64d80c5006e443a5a5c333066a18045a5456d999615b464d8c350572318c6758c3f19ea337a61fc5cd186a0ae40668c3e99eb33ac35a81bb066a1b0421f8ce709f2338c31d862d09de2d9261fc28d0eb61fb461f4c6388960f346734c3f8bd618b4671456d9996031491e90f90732338a095c21f0a060a32036c605064d0166199833500b201b466a8c6d025633ac15385d9054a0a84006801b0ada024461a80b7210a30c22b6c56d0a7606ec0e1819b0d06166c2ba8cf48adb0f3c674412b80b248a466f85cb18da33542b6924d19360ccc19a82a1001a030c00d803719ea04ac6748c6f092610a43d58719187d04ae02c922919be172c0368c6d19aa15b49268c9b06660cd4150800d0186006c63185ed0cb20cc42c7880b025533d61dd8cdc98c700dc3f88717187f03ac0b180988adb0f3c674851b0a1a14062e185968257334c67a8ce680db0164036852f19a901b602c922906660cd466a8ceb0bb20a8415380c319be326c01b852b09fe140461a820318da33a46679265199204ac38887a30852124c6378cdd00da1bc40228c30825748f4074405980b214cc298852d18f635946b082a5054e49946938d3d194e345401a8c63048647fc39d871701d204c46aa4059a45215b461f803900b204ac6428c69018e31dc91dc2130e761c5c074812d184904ae91d812aa4df003400d8094a47700e491482130e761c5c04b8163210203b46c9cd2f025a3132390c00d0036024a095c7dd079e32f202ccc3f0ada48ec61a926f016e30fc01c856d04261cec39c87170e0e1f7c02c9271025630d401c80b704261cec38380590e2e1c82631c0c31b251c8601c922906660cd46268c63018e176407582a102c6115e006801b013104ae9148333066a0cc462680c70b96420407485eb0bda04ac16982d508ae0c245a445c98d12166a22bc5e724520a14199833506620b4c16a8b49028e115c25781790e421db417187fd0b9217b2938cc35007202dc109873b0e0e0164612526f987e02dc61a9085187549b61cc8d32a47702dc61a8c2b210b01141cd925a987f15b461f8ca680b301140968058987f00d461a8c41008a084c693873b025a4904383840f00b11f7619b83310e6f170c141458f8b9642122b6d229054e49342e3851b054630fc63d8d4f1aca349c69e923b06a63454121820f0e661cec39c87370e0e1f7c3ee8c41005a163c69e82431aca0cdc19882830b72170c2b68d608b1f30d4022873f06660cd405b80590b1e49b416782d515b60c0c2f4526d986a080c199833506622b74574822b843208ac398458f986a0cdc198821d059e2b5a2b6c65f0ada163a61fc039187e49ae68587f294230b4416a8a10a4770ccc19b923a987f49342e382a7187e00e4109873b0f220d7c2f592698736318a61fc03904261cec3c8862b0546493428685c70a2a0a9c1af838b0736318c61f8569100e170c62f5267808a017a932c333066e15dc91d5263866e0cc4141523798f6091468a4c8198e248dc6405261818e03a292fc13323e5262e167898aa4bb063c04c4b4d969a0b4c5cc4d93818e0ccc19a9229054217646c94d4780ce01a468a92371a8d496e017835f0f1a0172396c7970e59496616982d515b9495e289859aa4ab144c2c952538a12144c2cb5251856a4934156524f805a3102926c333066a492e06982a0a4931c7c09a52478cc217b2922c5752159490e023805ea48300d409691f0a47f00e48598212a47b04b4618523b80e6090291cc79106bd48de19983372463160403e8240a44b00b40158c9aa34b1d8c8d2520b89162ff2196c32d0a06109a8d3c75d0f31423e29882129a13423c02f49dd890a122c4e649d193a225f423f89dc9a0f423c1084d0389c602940d9496d92da0b444b74d018e661cec3788717010603aa67ec6f90e75327e8d3905d17860ff44dc4c6f8aea42a261ac6bb038630d464f8d031a0e482c67e83d307aa0ef46848c6f1a0201d42ba83b9088612a290fc0130125482e68183cd1a0d342e39e82129a07340c67e8c35193e0f441dd8c6f1a02341601d819121ad340e61a8449193d33ee099805e99e342cc1084cc5893a42a261accc5006a340c61a8d0719e21cec38b8d0499e333c466282010f8248c46854cf1998a0ccc198921f241633ec6788247048a34246378cf78d1233d60ca8326986b331401a8c351a1614c41098c351a1633d466285311a0600d439d87390e2e1f7c9124c359a06331401a8c3524621cec38b80e9025a33da918ccc5006a48c48ff8cc50a5a342490f8cfb246b1a14919c5c30b3148c61098cc4a44b03ac2f68659244948be0ca83330662))) (q (q (ReplayFast.packedGroup 6 0x14c404180070b960d9401f800b0222094c1228137043617ac3f8822d8e2e022c840421b8a622e042e5842108a6081439d875f0fe217b432c821b0b360a3c3e982d9047d086e7028e09175a37d2102c7170f5203a42428426826f381c6ff823f05b20a3c3ad87ed0bda19642cd8e388223009c2988b810402172c3e087e90e661cec39c873f0eb61e8c38b87df0852109c84085ed0bd6137c086816902ca18fc364860d090a381c147828d06560b4c09b871b0ec61db43d686fd0faa04448a8846704ba1504065c04d0441020e0278b370a62001c2e5836306ca00fc013800b0012020c10887330f46109c22d8dd708ba485c6e9408384a609146ec8dc90b2e09d411e404f800e2cdc005803f018e03346e580830a62172c013804f0421020e12782451b9e31e46e4404f8a621ce43ef85eb1b9a18b46eb4007966e00fc003804f018e0f046ea404f966e001c2e58363007e009c004804f1b8e3754100853100d2032c39980828197144c2b583530f461cc4378842708b60dac65c4083842a08446ec82450aee3722027cb37040a032c298804f010615ac2e5802706a61eac3f9872f084e17ac10d836b1a02084a10dc3630012144c22d83871c5e15dc6fe82451c5a12143f44205804e032c2988d0a8197144c2e58027021e1eac38c80ca821f0d8c00484270e9237aa041c201040a37bc2bb8dde809f001c0278201079637a2027c5290ad6172c1a98083009e1cc2041c0270e221ccc04180cb81d2043c6f0408384a61f02027c027000e144c2e5836300120d4c3d1842708b60e1c041804f0de1020e0348de901063322027c36b079638aa003c56b0b960d8c01f802700120d4c2ba8581000e0a140658dc71bde377c0638529049a081403387410e8e08bc1168de10436013c398421b807e371c013871101d2043e0988dea809f0d4c3d186f10852109c08780a304360dac84e876f009d032e0038285004e00fc2c085750ad6172c1a982010a6218443e980c701961ccc39c8c2d185237646e487450e621f7c12988070f9e08bc2f685eb0b4a1904364860b0fb61dbc1714007807e001c30880cd018e372a308c5310012009c1b185cb0aea16043e987390fbe17ac2f686c9040215ac1a987330e621e8c2898429084e137c22d863f070e32843088dfd08ba37fa308c6110402019c3e786f1065e169408780a304360dac37d86aa99433804717806706d61bc23e9c2150422141e1228e00800f0024013803f06c616042ba85130ad6172c1a98dc71bde377c0638529049a08140338747045a37ac3a484270f561d740038507043637723a4c45b08ba32823a3c5130ad60d4c3a487470f521be43e9842708b60dac650c3871bcd2cde013803f1bb6031c6f88b371c7e0c4c71d81311c2d2cde1e08e351be2080401f8ddb018e0d94013800f00160d541a984210aea0ee42498b370f4610a427f85c7170214947118ca11c06019c67586f0966f37c401f8ddb018e0d9401387330e2203ac0b68e3d166e0832675c5491be601347184ce78a920e125c0c24f1701337617390e8999341ec10a4cb9870e374a657c24f042132862bb8bad23de08fa63cc2e7047d2eb63448bac98eb05ac8404c3f8c9212925d6c5770b352e0e2bb8596966f091459b85771c052e060b5907b04212dae2ba83b6966f093c2cd86891c451de62c083b88e83163c0b587f10e2e42021ecc64b0d190c4e86a8214843f189c8eb4217806600b46de412b819a0a3c10f821080db087c109406580d601643a080390a6601b4159806518ea31a463c8cc9018a0844399873b0e7a1d6c38b80eb02de085c646828f087a174464240658a6600e403282130e761e441af83991a81019601c853304261cec3c8835f0e2e1ccc39e812b00ca0e6465a4065869a031407580e902de01941cc8d9880cb1814300875b03921b0419b8331087a11d41898d870ba20a3c14682db06120c0468b8065166d0c4e1998331091a120c5c0412b8a6600e40e486c10662328468e8c3f04261cec39c87170f221de41af86010c0a04ac189816f06120c046928bbd087a11d4691848117590c4e65086b50376070c07580ed018e049c690843d0336348c27c91db091a2b3a095cd1d19420ccc35a81bb038604ac0758313018e348421e819b1a4a13e425e8a9c8257072419986c1066205bc692843d16d6348423a8d23061e031c5c1848301d101b63a0806b00b20ac4299803919ba01b49178cb907b20f0c5a58cae80db00e4103873b0e2e4884199833102563464673816300d9339e07681311a45081e2998039042504ae0628533007230d4399873b0eb61c5c3c880eb01d20d7c93682b9051a17440628c350d6a06ec19a812b040e364c21e84f919ce1234244860116c9339e0dd86b509f20cd46cc8d17097e089c5704cdd98ea31a463b80c52475334e199833119ed0f6665c83d919791d060358059186a347c63d8ca70e82326e15c8d268e83031401a84fd1aca35543a08d3d19a6326c1064cd3818a1ccc39d875b0e2e0a3407585d102de353c21e8d5a8e8300d406284fd1aca1d04109873b0e2e03a40988d268e8314b491a8d6089fb14c42e68213051a087e3ad8732825704ac399821309fe13f41468741043d04ae39f875b025531c60ec916296971a145a54241819a0902143c53300720842120c5d10851085e16d8c8118e2) (ReplayFast.packedGroup 6 0x48be307922e8ba30bd42e882f6a5274a4c1655295885a11d2838c1bf20e14a4e0df82faa52315c42ca528f82aa0c6c14882f6a1a71814869528d84160b220d4c1a90269466e3fe8309028e466a945c5450ad14a262b88596a50f0dcc9324cc98b623322942c29905ed4a0e544830f16494a06008801f013149fe2fa91e8a4fb10c46e4471f8e3e33d293dc295059149e623a847102420e1293bcaf5059e2b7a93ac35b06ae11c2572d25915c922e645b88b90a4922ce45888b30a4949ce14a82caa10b0b4484252718b3a11da936c2850bc949962168470a4af07d427d523d811630a291dc0770479439e113808b21cd441625681bf08f11f263e4808b0e46441291ac63f0292199c393c72702ed0b8632082e0a45f4924319522b810e29fa90fc2912105484e58f82d315c11e5e20e84051325032e3cb80caa41706d42545203861640428a9d15317b2123460a4b6785aa0b3c5b34cf783d633da8f8c291021d478e0df82caa3b7042c6ea510583b60c1488244678c1a119a8ebc10b026947562458a00852f0ac414b8326a38712242458b98962f120c58b5063a0c63a7474a83c51d2d46fe09182cc8197150c0655197836e11da8bdc1b720d9449e8938f7a8feb076418787f48f7b1ef43bf5049a09240b41cb903ea0930e441ce904882fb0b9c158417b82f6068c0be41a9835205da605cc1514e611fc605516b85ce0c9a71ece3d1ee60f447314de5a2d60e7c1cc8de4a2d737ac1cd8f7097472ecc1fc8ba2a2c711fc5e6516182c20bea839c48b12f538c630790731c61271e4e383f913b5456e0ef822d845a0cfa869c6b90d62434a8a9c48909162f7a8a8c48b16391f66307810b0fb1451e004921ea253282423e8a04a24f122c2428b129ef7283458f847f162d1e5e3a187972129379e7bd91271bca0e3c6f35127872e0e747b6510f80e2060c04c4f7b9bd63dc41c88f7aa1ff2c2c16a8af4a1cb0b444fe50db8056379286ac487140542860ca80968f1343fc8508788a1a7134434550c581b210e285cc101056942163078634a0f7101c588506b82aa0bda71ec3cf07ae396271dc2f92382057404c4e3583d6065a2e8c079047903361a980cc82571744095431380660c4a117c481045d38ce0ed91e29c6307748b04d1d8a8a3472435c1db10d5274629d89d098eb00c463a4d03865e340a717c11f059938b608b82cc842f00e410b47fd86121ff2715c1ef2385388e19091be9c1307648944e0783de45aa3e0c2010f811e2636c87889c0b02ac4104e0389ce41aa6fec303061e22126fac03d21ad37ce297921c9bdb12741dc4de98c4e465a6eec5450a8e1b126ebc53920e9372e2668dca9bab183c1604dd38992453a6e5c42b1b91100e20192029b93055c2544d938a2e143c2b44d2580a60e0a690cd2107360e548154d219c5a0e347134d19837e06dc0cc44039a323484201841b17e9348668c89c50802276a68ec5710a6a149268cc419082e0ffc4e34d0f80a20742685c40b081e10344ed4d019742100c5ca4cf789d602ac0e84cf583be04d2435c4b509e121a6434886b0a4933ae0ec81e303be25a24a0c94108fe2552267c58100fa133c1dc4cc98b5a149265cc6b90f3d32860ed86d922f5314e039823e985b07b41a54c2983b2454a537c2d1059e29ba5d6c36507ae36aa5c0c7a3084d2cde22e92148d47126435186fc94e3175c21c49f3806a41ec10949dd8e1201724e8c6850b291fc619280968faf00d410947d3818e484a3e7c01301311f0e039823c8f7f00b402291f08f5b14f483a47a9877632c23bbc4e709d642da3b0c07301311d7e0828096819b03342e887608e9309fc2ca47478b9617aa3a0c04510191cc61f0828c8e5f058c32c84d88dff079c36c8343214243fa1a6c5770b290a3e31787fb0fad0a36026854306dd0a262458bea8223078436984f121f618d2024c5cd0e3214bc1a68289018a17b42f581d502920444147828d09761264184810b0f7e1f0c3b287770dfe439402491508e37139427484e7090a482a37bc6f70f1d1bee284925687cb146c21c43e387ca0f8c3ec46ab94b218462088a5a8c1713a4273836a8b9f1814347404f809e173c53384c114d5173e25a84bb14e11726052915a81cb434c07245a589ca13a427585a5139a0fe44e045a58826139427484eb07fa2f9a2a0c3fb17cd0f2636b833c86d70d6c85c436589ce13ac12ec575076508be30686d505aa0d0c116c7810ff618d210dc30f061228b20b4c6cf0c7e451a088c5cf0c820a3a087c31d21b5013e4f991d513e9012e0da9126800f012c59b8007009e0f5c6f7404f807e371c06385cb06ca009c005804f1bd20ee424984290f561c64840816d1bda132c2cd408393ba2742027c03f1b8e031c2e58027079237b46f5804f1bc631d438887a3084e043c22e85491bcd013e1b285c88097001c59b804f0106012c29885cb004e002c10a87330e761ce43d187df085217ac249820507720f2c719404b804e013c59b853101062e0410085cb06a604443e087e90e661cec39c87a30e2e1f7c2148427210217b42f584df021a05a40b2816d0d9218fc102860d0cd2203c40987b10ef6119c24d80690df2012c62981b282230444013804f166e14c40418b81000e172c1b2800b045a14c439d87f10bda19642cd87d318f2388209bc1f905850446013804f166e)) (q (ReplayFast.packedGroup 6 0x3b2675b83bb1d914c1e12a824b04a2394297bcf351cae091c73b4f3584a63cd2906c48517ed17be90685ee946310342058a30a5df1ae435e847925d706fc2544cf1807233c28eac399073e38325d8cbb123a94b7e0fc90baa57f4c1c5da52b7852243c28f5cf591d3a09147d64f35849a095479a4bf5a3d62fd25d8cbb11e76093472f51eb849a094c6ef51d59f7a3b441228f80a36b0f5c1df8ec4952701149614a1b9526286a117c1df045d44be54f8afaa2233a9c7b282451f6136de1218db69ec33d741e38f60a1cf07dc19190eca1cb09246ef50b38a7a4a22143c2870a6600e485945cf8646173a848c02f103d416e2e5881e8bdb17342f64f1b8b9617b2773cdf7123e10444914df7881610344a84c298b5a42a49634bc587f22f125facdb7048e36d2510c2d11441141e6e185071bdd2ee60228b649763091c8974b8b808a14b45b24b6d9dce04b47aa4b65805a42441094b4f87ce026a5a3cf1b025a3fc2599cf731f72090c809411382260502580c24320412bc601a8dd095cb14b4109468785561a1c1584a9b8a56050a50dca1b15512a5e6fb82471bc1284e5098aa515ea0c145b44a6fa5be4ada534cae5140103fe35886bd23d603fa519d05b17b228c61fb8bf4945b0fec5804a1b96da0c1457c4a1394260c2c1808aea942729fc17f8a9a81ff4a5c07f49e985a62d3a3e4cae521ca28323e2ce9d07823ffa24dc31d05f106a64f48a9681ff4bbc5b2860501fd05962088ac881ff0c9418e82fd04fe09cc13d92eb0d721ac434584af02ca132c19292b7063a0bf407f81a90936475457e449b8936122c59a8bb1155a439c5b8449b942628f451690e713d906a617e831d064a4adc07f8bb908221f2207fcbaf16da2aa45998af90292190c045822701fd059635886b925d61a2c257827304fe09ec26586bd14de1e0c3f387850ef61c943be92df0b3e05940d48411168e122c5058a331436444453441a98eda28c45c586d70f8a16ea0b2c6bd14de1df43b687850ef61c9496f8af121e628c40d48c2902ca022c58c8aed0782190c24d4c29985205e40a48b848f8b162c58c8aed0c8630a41e587c4971730345c38b1d236a2d0a5b2d2eb16c92d1e6098b23171630548888b46a5771dcc3ab85c8a56f4afc95b47c997664aec96287c8a5c73aa47da82451ed12bc62cf86bd25c62bc43c190f30fce2c7c60a858b25ed4bbe3589114953f4bbc54482ff153d27a616a89e8a61b003c00e8098a61710445ef5299844e17225b2c6b90d624a62537d2df25c61b541a04a2794de2d9416a8a26a1ff43fc501491583be07644f7486390c62452984c6d706854c1e5d48485147d4b5623b8a5e90c74b5416a8862a60b2d8c1678a6ca6070c94980c10505691f2657d8aab26021f245b75301897e2aaa5dccbb908222ed297fc48b091a2e5297ed2fd081a10445ca52fd972e102c5d952fb85aa0b4442d4a9d8fce16ea549ca93153a0bfc54352f9825e3bea97bcc1525eb1b5c2dd52f3941a122458552f18dae16ec3f59116a5df0c2c1808aee95270c2c1808aec94632a745638a87236a2a4a0d4c6d514620b540d452ed836e071c06052eb84fe4ba62b892e78a6a165a971d2df25c64b9c9518af1235e445c60a52e7952e2d948d7830b15ca2832971c33b06861b5c9714a318f9a1c942788a31220627d2972c08b04b143568e9848b21a94b8e569830b16454b861ab835507454b7e95f81df03b227d25c4cb8906060c3c54e4b8997120c0456852dd8c7e052425d84988e4f1c9c3344a97952e0b3c4fc52db83be07644fc4b6594de2d92964c15b25912e3620891ba922b245443b4aa1971a0c0c1878aa0971b2b541808b8c8447101c5c7404d809a088a40bc6c90916205a8cbc3fd17e9260e0ef81d5130526c689e92d0934b0a448f182f69343465c836422d8c1e0b44116496d934a25b416a82d3134126964d8897d059e2692683cd0700bd340668089aea50f1af49438cc8968311fc5a04b3f8916121459f4083824e020a06ac0d5089d4b661bb8054a5af06dc16652afa55e0fe4205891aa20b1ae435e910493d327b416889e8a5ab218c168885c922b245416788eaa5a7122c246891ea5a31b5419f4bb795522db41848bb6a59b0c0c54d4c0b98164b3c9668a6ca59f122c2428c04a59b11f453052cb8a960e22964c43309594b1e05583eea58b1b4c36a8bb296cf0fec55f422d8daa08b2054c0a900a928a651482d114812d565b38b54a2b71b548ad52c3805a424410652c1972e2f7c16a8a4e959312fc2588ac8a57f079c0ed81e113d941268248e38a57b14dc94552bb9766078452052b98a960e025edc0a9023e01525e7ca4d05aa2f6a52fcbcf14bd49c693a9270a56f28fc0ea8aa8a56b4ad4959d2b3256e11f448e52b5a56a255a95bc48725654ad64a1847b124d4ace49d848112412e8e5d1841107f62e82958c53525154abe49783f7124110d635c86bd0a42179421a8024a55b01c403781d0a55700f404852a98af608f2953c07903a14a960bf8098a5470a448f1810ea5430d6c1aa844e8f9f00243e7529f921a0fe4482529d8532458294dc6c9091612f427847c98f9213c293ec57b047549269248634a0d70c6c14c906a91b7133493e486390c60b4c46d52998c0a1a3294bc101027d16de28a851b0b6d06a60ea833f0f021e1438e87250351) (ReplayFast.packedGroup 6 0xc3c4d887230efe38224d8c1ad23f9018e4eb933f00c60dcc27184df13622fcc5e4c6df263d26c627189d7267e018c1b984df22462af485e8b9f061e26c40fc89c3035a1a6c04384c318e126c6271837309be448c55e90bd173e1a840d384f509f645542578bef17e6161c654406380c613d421d83a280c7448c85e84e309be06b40d381b7037207e40fa847700c61abc35e84f3263e0fcc2578bf3173e2fc452b8abd13860c3c16a89b123f92f061ba85b107e5275e99f9345083e138c26f84e113ae1ac437286e917ae2f245e083f3214b0df42b44bd7883e138c26f85690a920fcc2068bee93af4cfc9a290bd083e137c2799115213641b498f84af13ae06ec55993430b561e7c1f9840f09b6177c1ad84df09c2210c4e5846906fa42943624ab389be06b434d8b9317ae2acc4db830f010e31c29a1c4e309be103c4e149d793ae4d0c5e949d7881e10344eb5345837241b4374934189c6137c9a0840d178202ac9a1c415136d4d0627184df17de2f4c055840f13ad4cfe26f84dd267e36165e8840d081e36146064b6b87322daa4eac0ab081e275299fc4dd09be251c2718bed09c22ff41ad841f0f824a1c1f980ab13aa10542b28c0ca67b0fb41f786bd038e11e28c2c3ed07de1ae48c2518b894a129c35c918aa273058489c533b895a07041f74d7d9a920f346be533987760ef46ae5105a20a0fb2326c64d0ca2149299bc5ab0f3d198629886611e354cd64e684151809492635381a7035e1a6c924516581560fca843c04718de469c1b64df789c6138426e8be7179610342078c051c0a27326d8d28b0ad236b62a483f29b471af41f384789b3f37dc48f4d958a8e187c2924b6581722d926c2c27f13a9354601e80750125335e059802497d7138c27084dd17d64c645f34ca9861e4522630c5750a491f0627184df09c213745fe837317d91e860ca8df4883f14e420f458f899a0ee220fc50b084a138c26e8c6518c2361429a8d6307ae0efc63e8d49198a354463787ab0f4a1e8c39e87a10fda163c66b8d95083e162c3e08ca90076435a6cac0b70a1633146a8858f012d36461e98d629b0b318429a8d6307a635726b3c163016e025a69fc03b266d33b603a803b0129330603a809499330f3c6d44c61884a319429a8c60851717341454c6199320f3c6304c99879e149c0178cc1079a0f441dd8c9899830d7c8438c6e9933142c29a8da9192636046628d908b1f06542c78d3e98df172c26f84e1084531966328c439aae0e7c6214c6587360e6462b4b6b879e367a212cc6f16d6330426f84e118ca359c01b83d1079a0f3c1dd8c991b5a36c46c28575198a365406384250eba1e3c1af853319d935d613f809498cb2dac6608c651aea326499a91649aeb319429c84e309c2137483a8da3074204bc6ba8491008e1ecc379836ca2cb36546d184e109ba04bc24891650f461eca99ac3d5087636b2037c06f00ea1e7a8b2c4df09c2031c2124c6fa66a31925b5cc6f16d63612682c105013131be6828d67077a45925b5d339193234146b3803f06aa138426e807518de4cf46d683d31b621eb45b5837306ee026407a912326754cf668284491acd4ce66828d6707aa45962248dac98df34146b3803f06aa138426e8075267206440bf8dad07a636c429e8c6f0aea1eb45b580f50886380c25491230b261adc8b28471267724e401253399a0a359c01f8098a66f063c86b4d05877636141e883cd193234146d65335873e368a999c33905054cc693e92310f3d4cbe19a861d0d8938c62468e308ef301f43bc532d83ea13d2995c00f003a0252915c0892455467e311847685df0bbc8cf520f8a62483a834c4c3096e2b022efc5df0bb61b12172d06905c94ca62ea85d30d894c9e0eb8311010a05e2992c30d068134de0f182ff068134ce69b8d3303a14c8e29a85688c33186430b8524a6431b9c84f46358c1a121431a531f89a213ca40ec373103a46860e383f288cf0434242846694e30a0c05a85b514e20fc284fc3211859156e0ee91a08aa7154c2ad90ae8b4f0b5484f44978b4e0cbc26f87810f0a1df43d88d030faa125c232531d803a0ee298dc46b00a60e1a031c61b08ed0186031800100c14c6637284f2a62f153436253159bba15a2538d0e904dd0e0e22c8a7108a101460288382a627078c1a048ad8a3214442b448ab915622b401252558c82069290ec50924a946ce1c380510f3d33f623b80828ea715cc2ca41a585fe089c36b85a30ea6098c0d281ab23651d4e3a987510ede1df417281a3222d03b60fa82c281cf03b400180e6840308040228cfd04192ede06380c51fa12e265c48bb6953700ac90e458f8a52163a325c5851535126e325849a930707744c152958c3e4a52962c6d125894ac62de92b0a4e71884939527b8c4249ea8edc2d323b54a76327929ca4cb187c93244f783ea13da6f9c02f1be5236e32688daa0d7193c83552f78c4e46fa3d3c3570f4d45b626f916c840b031c102512985561a1415851278c0a0ac274bc3d7077e3a5a7bdcf7b224e44a2764cec9079e4bda988d311079e0f5c74a53119fea0f4474e530f84a63cca983c6d309e13fbe1df8fee92834c1c4a08874a60f4c1c437848512714c1e245847d10d14b8e81b92e2a5ef0efc1eb8eae9cf339e4129824d1e6d39e673c82471cb140de98392f69d933b241e083d1206d)))) (q (q (ReplayFast.packedGroup 6 0x137c5fe84cb099a198c2fc8ac31812111c25789390bce1a840d681a70d36199c409872523fa05e44e683d107ae0f047028d631a9215243da46639566138426e84df17fa133456184cb1812018c25785e70d421a6c6028587082a198c4e688150f0e138426e827b1c122ea2559c4f3156613145e4865c9567309c05b84f3095e41b485e909b036e06e46219119098a2f245594c43881e309e279806309be10f422384c513ae44541b98c65136d30862ea85d71b91300e0f9834a97ff20543c3834096ff0f4464949d38686261e5798630894726e420a8bd888f31adc234833e86fb02ac0e681c709b61b1423c835706fa0fa41b984dd130e107c326447988f2128c1f64987923e103c422493da60a2eca40ec81d1279170626d881d0b821b1424f893d993235722e0cc21079e308a0adc79f0b82107c2d5929102b520761e68d908f6f16c41be83f28f6b0d6429d8c60891f4ca42eb85d3039211d220fc0630a7614fc1d8c5c102b736041dd8d6280c7018c0ad83b1083e056c03186af091d17061df83cf1a91123e26291a3086f06dc27a44358d621abc40e44318a2a14641be8b6a884b131427a441f82b6018c27184e1083e131427984f50dd207e45f484151381107e212815b00c6107c2628bc9254213cc8bf84f5231e1ba40da81b903f20eac91390a707e61384218840f082a2f3449e912a886313844e989cf130e161c2618da8884b056c03186b107631314279415b82b60ec42e08063083e138426e842508620d5c1b9837706ea24e4326844f08aa0cfc25784cb099a038c6048ac3086a0eb408391ca886b138426e8939034e44e43cf8b7f0d7a3324936919a886317040ad83a2884b056c2e083a306b60ec42e08063083e138426e837306ea24e42188cc90a4a0eac3cf80ab086e10542b28c0482b70ec42e08063083e138426e835502b610941b98377127210cc2188363004a33241d680af0f3d10961aa84e109ba10ac49c843308620d8c21d8cc9230a0fcc1d68cd682b717041c5842509c613841d0815b18ae36248438d6e82b7138426e83b10b82018c21283a106c60e2c271815b0f4a31bc6278d6d008e0db43cc87b7092204bc65984492316362c1d683d51a0a321a0adc4e109ba0ec42e0841f00c610941d089d707161bd43da848f092218ac316815b0b62151c2a783f3180a071c055841519f9056e27084dd12720e841aa864d26760d8c27084dd12720e841aa838b09c60eac1d6852502b6010c1b68d2a82b7138426e893906aa00940ad90a708920a6c21a91a101c12fbe35883ec886f138426e8845139a0dcc21b8b6a87630ec427184dd125e24b42708be70b82018c20f8363074227625ebc15b00490ec627084dd09c62f9c2e08063083e0e8c2a4837b07612e9e2b38bf687631374271892d125e19342708be70856113c22a83b1095a4b240af810700490ec627184dd09962fe425783b1020e138c26e892f125a472a1d8c4dd09c624b4497864d09c22f9c6e58abf01c610ac0d383b10a4a36542f282850532466c5be49d9885649948e684730d6e188c0df859d0a4a0ec425645c189c613742e08bc313b22bde57b8393073e311a57bcd6f072a315a4ecc54909ba138c2e08bc3083e27641c245c180c617042158af696d733241f683f30756071c8cf852495ef138426e8af68b83138426e85c115ef2f2c6fb8549083e0e1c4ecc00906ce31923e0c1bf038e32e425645c180c6275c2e086bd0d720f9c8fc84748b83275c1be835700c6107c3e081c70f3e170424f864d001e0d9c22745c193ae1f0423784db03921b1403181c70f3e0eb41d58119023a0dfc1be8357083e276401285c115ee041c22a4af789ba0464526909920ea372c9768ab51372021c6458c6b025e309a2e0c41f0232136c0e486c50b8241d497685c51a1517064ec841f09b6170486186e30b262bda2e0c41f0ad2170457bcb6b1885276620f84dd001e247c6cf886f06ce1b8c2e0895516d64b4c6ab47c193ae0df41ab8063083e137423a86b70c3e0cfc3cf83ab0a4a247c4eb837d083e11d403183ab0c360d5c26e85691b2a103c13f8844867f07041f484ac80c7137419f84df00c613845fe84e317da275c3e08d8493af11cc23881c70d7a0fca4e5c4df09ba138c5f685ab251526c61698e30867f2f2419f865d89c2137c60189b1217a2e9c891906913950cfe5e490bd00c61a8427184df034e1a6c32e847521c206dc27a82c320da12bc37484d313ae2e7c55e8a5717e22fcc5f782d5061e161c8a2833e93af19740318475036e41b437482c308e2107c1b990a48cbb2f2485e86af0d7a186c2799115213641b425781b903ea19743cf8af68cbb018c357906d036e11cc1ab81f509e612bc84d91150c46186c30f8bc9217a107c26f90ef158215d457b83731566275c32e89d895ef138c26f81ad034e1a6c5cf8abd1386295c5f88bf305aa0c3c8fe913d067d2b0698e85248cbb123404b865d18ae04b469a49d9881e25da32ec4df091a19745d88af693af103c4ec465d85aa1234924406389be138499f80630cba2f24601465da67e42f427084df00c62e9c21286a9034e26c43748bff22462b0418789d70cba4bc24ebc4e100c6137c99f89b1217a2e9c4e5c4e109be448c560830f0dd22ffc35081a70b0e45224d8d0bd09c2137c5d384f3222a426c25789cb1582) (q (ReplayFast.packedGroup 6 0xe8c1b189d887570b4c5d3433f87ae0f3c63e422d82b6138c26f84dd17da1334116841f09c613740ad892f125a13845f384df17da0cfc83a803d1b9627641bc864c867f018c116844d09c613740ad84df17da055c20f892f125a13845f381991a3207ac64f90f50c9a372a116c06302b6138c26f84dd17da30840ab841f125e24b42708be7067e207411685130756067483281eb21ea327a1d5c6850b350df65ff8664867f018c0ad84e309be13745f68c2102ae107c27184dd02b624bc49684df17da018c40e9339045a144c8568d7c845b19343da84aa835f4624333415b883e056c357848f24ea10d421b81af06fa1ac426e8431045a367c29283ab0f3e02ac68584a2845b14fc0ad86af091e49d40d78431086a10dc1be86b10d5a069c26e86e30dd610ac6e5918323460cfc87081bf075643bc292820b12aa242c43792d311c20bec6fe822c8a7f056c357848f24ea06bc218843706fa1ac435684dd0a7e1b744ac842b0a4a0eac19f453f82b61abc2479275035e10c421a843706fa1ac403184dd1b3e14941d5918f0f3e19ec0558d0b17b9123e27084dd086e107c49c893b035e0df40ad853f231e0eac2928c47180a1b740ad843709c2137429f841f06fa24e449d81af231e0eac2928c47180a1ab4031848f1886055c6e481050882066c5a5881c891f107c1be806302b610dc27084dd0a7e24e449d81af231e0eac2928c47180a123c8f784410b36207229fc41f09c210dc26e8939127606bc1be815b0d621ab40318447087a0cfc1d585250a7e31945e5453f886e056c35884e109ba0dd41f980ab0a9e4cd2247c4dd086e056c3758b8909c22b0c6138c0888f30b542e04437835e056c36f86e90d5a018c262918f09ea0eac0da8c4f0952110440e43e7861e0f9a0d7c15b0d5e018c26f8479035e14fc36f865d091e10dc632448f8dda1abc247843514960b545c9453f89ba137c0ad8479035e13845fe86af00c614fc53390e1088a04fa29fc4dd09be13845fe86af05a646fc5b041af8a7e11e40ad84df09ba06bc60886e10b822eba0d7c5f708f2180c40187870fee1d8c29f815b0d5a137c0d381af09ba181c5d785d325a1181e0ad84df09ba1bac6068589163117de23c86030ffe1f9c29f815b00c6179c35486a109be06bc34d84dd0bee16ec60645f78dba1bac60885f7175d180e03185e70d4e1a6c31845f78d5a1fdc3fc87630fde19942e9c2fd061e0c0c5638b8520c24a3c1428dd516c114fe29f815b0dbe197221bc441088e10dc23a453f80c614dc29f45c180c6179c35381a70d36274a29fc15b08f218ac21a86e926821edc2b4448f823207d4996813d087e438223cc15b08f2137c27084dd17fa1b94600447988f2056c35a86b10d5a018c26f84db09ba41dc607447982b6137c37286e9182610d42068bd487d70fac16a82d114490fae51e82d316a10f9e333914325a10df62fc8062867f0fb419f879e82b7018c559815b06fa175c2e983e7267a0dcc1f587c108e90fae031850d09b617cc4e5848e87cf018c1be85d702b6136c24783e713ad0df6031860702b60fac29f837d1566018c26d84dd08f210ac22389d706e617da29fc35b06b20d5c8824479999210c45b5864d0a4a0eac3cf81cd08f21b121f5c37d02b62acc03184df09ba10f422389d706e631945e8437d82b62acc26f84dd06fa0fac1b98d8487d7056c03183eb0bae275a1f5c4df156613741be8949128e056c20f8cc907e6071c1f5806313ae467c22087b51039107e29b806287d72acc26e84df06fa251c4a4815b00c6107c1f5933d07da175c66443eb80c617e4559837d083e137426f89471292332426e837d1566137c0ad83730f3e27545e8437d82b60df4215918a86fb056c559853f03820fac8ca837c8a7f0eac0ad80630f6e180c35b86b90baa19241f983730a7e003c28883670b36170229fc35900c614943da853f0b81180e0ad860306e60fcc21592ee8c07136c031815b0cc61edc1d583590df6149429f86028df7003c28883670c05198e2eb84a9037e070c6d193288c07056c03184db085612a40df81c31b464ca4301853b1039180e0ad83f306e61edc1d583591566137429285f798ca247a0adcab300c6137c27084dd17fa24ec49c866302b630242fb86490c0633248c683ab0a4a36b426e84e1156624ec49c806302b6302430185f709be2ff43318649199246341d5852509b607346ee415b9566138426e86fb180a196433184df17fa018c20a89cd0156308c8c5844102b5308e55984dd09c2198c37d8c57180a161c6238659127224ec26f8bfd00c6136c1d583e7189e2074611853f2652149262bc4dd09c2301420a89cd0156161c32c84df17fa018c96383f307561ae4627881d1b5211042618dc91585313e29d8592988f137427085b1081a10545e589cd06ea459237dc6590cc62acc26e84e1127224ec26f8bfd00c614dc37d8ac311b6055c5d481051886066428980630a6e198c2cd881d0a9e41d2621c5ab09ba13840dc81eb07e627341ba840f17952ea63268525075612aa37dc663156613742708ba90df6309e61384c31a89309e0b1865904fa0c9a37dc4dd09c2018c55984df17fa19642fc85370cc624e449d91ef223a11041d585250df62072331cab309ba138426f8bfd099613346048ac30cc62ea61888b128cc7018c55984dd09c2) (ReplayFast.packedGroup 6 0x1ce43548ce287b736840338d232452361c095806d089232d42e5865919c60d4629880352445019e0338ce285b7111c15942018256111c036406786660cdc0338d17229a48c49108d9d1af20f2c644406780ce350409e8c3503920ccc0e681bb03860cd416d8adb057234ca09ec251048615bc6ce4067839207340dd81c319c6019c1548d330402367409e8253048e32249108d168403338c0dd81c3039207340338d3305523684298813d229a345c095806d186a0914644818f0f5a025c1c580b71772315209ec6c10d6a18ec19a8331020211e2033c12b00da04f464483db1b3a14f403383511af215d42cd868907aa3662033c13d1912338c1ed8d9d229a345c1228067196a031401a8c35040231521edc13d07ae322209ec3db050a07240e681bb03860cd41988d33027a0ac4300847887b7488468b8cb5018a338c1238d9d19a636641ed8b4b077a35e21edcce3196a3684298812b00da488468b82471b3a1eb41c58c3518aa27cc6b38bb8875304b462a412b86ba0ea409583db055201921edc3cf1b3a04ac1d483c70d0a14ec5a48d7882570ea467187c91a4600e429983cf1b3a35043a283db0ade093c16d812b087a361a3a2cce30f92348c6a083cf1b3a0ea401c853306ba0cdc64480650e9e345c16d82430f810f6e1ed8d98875336841e883a88adf453468b43a999c60f3c6ce835d191201941d48d4119a634fc6cc83c31af10ea61e78d9d066e1d3c68b87c91a46173401c853304860ea416d87330e7204ac3a287df1b0e15bc6bc8575198a491c6cc47c986ba0f4402c47c1888a04ac6c3438d9d7e0e3475947b789d245723dac5dd05411dde28685928e3f022c63846fb828e0b7a375c4591bda1152371c46f07111aae17482a08d5314c465746a783d6066a350cb5514e51a6e3088a6d07f62962308c3f90c2119ee0df82f68cc71b3c0a484bb18e1197632792848c0f08e403b92a68be717cc76b83cf1d71180e0ef91788bff136c76445f787aa0f4c75b45f387a20f5c82245e98aea0ee22e9c5550aba14922e0c51f0a22166a2a7ce6304863a0a21bc3cf086d14fe12a8e5488f311e453444fd87ae0f3c75944e3a36a3b441e0904e89bb473c591858d1835136e28e850f0b25131e289850b0ad1128e104826e891f1874165435385260b1a145c6d5021a1c7c31a422b9cf23ee47b982451d6d01b6115806d19aa1aec35a81bb03860cd419b84a3051634f463d8065031e48842638d15048e089c6b08a8f091e334c6ad84ab09f22cac25a8b2c845708ac6208d27039206ec19a8d55028204cc4fe422b8456347c64d8c34845701b466a8c3504060ccc19a83370662037c02c8d4f00660d4c26d8ca7054649341538d271a7a171c28d8d65047614c41068d150e661ce43ef84dd09c608ac56b44e386060b442f444dd866a0cc456e8301060629ec2f480f924b227f226dc3350666037c6a7835319aa01640198d47186a031c1008c4080db01b419984c706622ba40e481bb1a4e0b3c90389fe898f30d414580591936347a036c333066a2b6c145805900ca01b468f428b99aa02041299237229a3582036c06d066a0ccc56d84a31a7a33541548d65249e13f2036c33506662b6c2518d3d051601b468f428b86660cd406f82a31a9e031c653406d99aa000c0628ca705523594298806d0515128e66a8251048635848a68d14891f31ec69f806488f30ce43e4443787a20f3476a443188222c3a1f3c3e718b9109627484eb074203c21f3c3e7084a36ac3bb83bf1afd10962128d5f07ce10c43bb8d7f039613940de84eb0f5a0e846b98d9b07c210dc22e8d8d088632ec09d812f0d5510de27284e909d62f9c2088be888630f9c3bb8d7f0b860efc6d5442587ce139c27590b7077635fa1f5c409161d0f9e6478bad078235fa1d8c53124d63c6a1bcc073067f00ec92e422d8a6a170c2ca41af807200dc76d41ad8cca1a7c2dd41a782ae07bc264819a82b717fc2f9852481e315241c0406381e2018c0ad81a7035a13d40da8441045906b607884c5034f018c0ad84470849056e07890bd02b6018c2f386a109c6137c0d681a70d3613841bc8be5173e109419f8bf3035e41b416186af17e212bc85e8b9f0bce448c21e907d157a43841f583e6867f056c0318683076242dc19f41af83de2af40fc89c3095e0c3c04381ae884b138c0ad84df01e242f45cf932d09e6295c372847917e10de6078842506f207d421580f1217a056c27184e1173a2954262847917d5107e264917e87571b7c26384f286f310940da84c5045b12a435684f281e3056c03184e309c213745f3841f045a2afc218843706f60de41d084e309be13745f6892f125a19342708be701e229642fc83aa81e310ac497892d01e247d425440f182be03c486f43ab89ba138c496892f0a4a13845f384df17da10ac83e8b5d0c9a179c350869b0756128c5fb90bf0fee1fe43b187ef23b60a1426d8161091e2df4302810717f2114418484af0ccd136e497892d0c9a12b425490ef095e132c17d8bf916fa0c2433344a38856136c30d91a3183e06fc83b857909590cfe19f8b7f1ac5123e0af8bd6886f1374271815b1786319426e815b09c62f0c20f84e117ce137c5f680630856111c82e907525da012c8ab443189c613740ad843115ee2f0a218c4dd02b6138c20f892f125a13845f384df17da))) (q (q (ReplayFast.packedGroup 6 0x180485c48478f0a3822419c49302c60b0400184d907f224ec41983e121ce0ff44234833874e1d8c3b3c5210a1e147428b88628ec70d5c1ac835b202a117480d42c18582274c1ab835b08e6071c1ac92750d7a0fd449981b70d5e0fe483689568583000c1ab835b043e274c08c92750d5e11cc0db87c9037e237424582c12392214a160c11909160d5c1ad8473038e0d6493a86bd07ea219c0df86b7095a21b4304810910660b043b1877d0ece076c0a48d0310ba216246ec003110649d4304835706b6087c4e981190d5e11cc0db87c9021220cc16087630efa1d9c0e383590d7a0fd40df86b7095a21c44a4892f2392225c0ea814910ba340c4664883a4ea1abc1ab835b22f611ca42ec56d04ed20ce1ab835b08e606dc93a86af0232274c10f885d11d6122c47184fb222a239c20a883290c70c2c459472790ce0fe443847118c3a18ea0bbc35906b6440c0bb88f3227224da0bbc1d9029205da2f5c63f0d9e199a1c7c59b1d9106be85e83e080070d541ac81af0e220a8c0018fdd1d220f1c7ea4003835e1c440c988dd071e0bf4071851d0a2e0404287852110d2223c39382a306aa0d6c0018f431d163f4401985cb241e094c7e986890459000e1ab88f10a5e24442e585eb103e1fb40018b808e4f0754257835506b2122c49d84c509a224dc4a281490c7e1b2439392350b0a18b4831438f8e2206bc0c984af02020a8c071835506ae0d641ad821f13a60e3c431889d10a6220c16988ff1f89218e4e9835706b6087c1ac890510c623fe74383c71f91218e4318315064623fc31687c11e9524164e9835706b6087c1aa8fc51faa218c3168315064623fe43b896711fe07548cd438f87260e3c1ab835512090e3e1aa835706b23f3c1c78fd691bb0a8c46e4909a0520d5c1ad8ebd121a3de2351c7bb09c2117423186a291bb242446e8357122211747a28fc71fb600e4316905a92230d6c3e08f48921b0214143490991ba0d5c478c359071e23c47eb48dd86aa0d5c1ad8fd108ba3f32388c1af21ed13fe8af87fc835f112c152835506b62374484845d035e3d0c7458ef91f8a00cc5db87d30e221c543d18739084e13fc3eb41af91ba24240d7838f121a1f0476d490d88ba0d64063890d1ca60f1c7a3490d871e14cc1af90f90f1604c437990951f1d24261aa835706b23f5c482cfcd11e30f1c74648dd86aa0d5c1ad8fd11e923f641c787c0918b094c7b248ab8c3a0b22449c10108a922260aa82f28f930d2c431467b8f9240cc1e08eb28a0342347f840f984ee08f200cc35506ae348400c402385220b2416386b70cf5006600c850f0a3a14041e783590776413a00cc3551fe20d5497080230032007c28e801101f209dc1f088c504fa09ec455823d124a20ec7db822711e20c54867841d124103e61aa8f7125c2008c00c801f002222ac07c82cf05aa2374444892681f30d5471383572056011c970886523e604fc82080f90552480c4464889803e008c00c80111156143c28e83550c3a47b42b189290b2a24942c4903e90731adc356863a809b150c02644c98d6e1a321f0c4c907c2136e1ab8359258d0f8694f83e1123245a4264c277050620e445083fd12090f86264891107c2295a264c3e1121a13241ab8359080a224a264c41d10710f864a7888909a6253c44484c9121212dc0f7865906ae0d6427c914f0d62244426d83ed0b0e412c48283e120a1253e5338659129e136c45089551209299e32c894f09b6295e1ab835913864a7a4aac3fd07f620e48b98910929f058c1aa835925023b22450c35706b2270a449d2c7120909e6449894f114109de4aa8277139a241413c83fb122128962c4920093ff06d41a549fd86aa0d6c082845093e716248f5495584e225524a7c94f12b5276e1aa835b0c02113a4a7c4b5129d27666dd8db71b6927564a488f9061248d2449c893097613044a44893912e12cc44949d38c3649d24aac27510722734482840912211326264895482330d5c1ad811908e513de36f84f6939b16d41ab8359016a0fd24e5c1bf036e066a34ac69520463ecc1238f668d2b272c34a8f829397090c1288fbe938716ac1f6495582ae464a247c291091d24e60f68321033524b60be82b4923f19f433986c491c30c0c90045718ae215cc36245fb932e41ec58e43af815e0eba2f8c5f10bf6149240ed15114151e2624587888fff047423a43d98dc20f623f9c3fd17411f8e83989da8f930eec1e88ec4875f0ebc3cf47c18a6648fa3a7c995217a263a3a2c40714b51cf605593368cc31f8c2dd456f8266490a24fc04519f50f6e9158990875315f424f83b886a301f42c0823c840314542868568827b172c90740e7810e039a095c147061205e2075c6e71805019e11c80af266100c60338d232452361c0188d99025635040758cb5054e338c6d086610a621fcc39e813d041d03ae67180671a4648a46c380311b3204ac6a0816f018e00d407587150e7204f48ff412b80ce348c9148031054a0a8c229403180ce348c9148d87039207340dd81c3040236840188d410546338c65a8d330a62031c1d49218806308046d080671a4648a46c3812b00da00c46ce865f089232d467185cb06a100c6100803107b604ac036853d00ce348c19983350b36166428d82a104fe49ba018c2011b42019c69192291b0e04ac0368c89089232d40188c750e2a) (ReplayFast.packedGroup 6 0x21c44e98957089e114415380e30bce0d6435b84a5037e196436489fd04f2225c15481d505ee2752008c01106b6000c1aa810108a1004600189fd00060044049893b03f60f8428e85170a1e1484434835506b20d6c447844f08a2276c4a1860505520b544a2830f1fbe3f841e18fe68127000c4ed8093090a120c9708926812721dc24092e110c9007e00189fc8023024c00f80eb0ace0042075c0030a42143c28e851710d2122c4ed894281271484287851d0a2e11ec2448868803f247423f88648007007c00192e111424aba00fc16725c203ac00f847b124a107441d835706b21014963891a803f000c4a9800325c21034490401188fa11fc43b4003800605dc8b9801f0022024a0bbc17725c2364a049c4d3012505de2698003003e004409b809282eb0c3c331416786ae0d6c23981b724ea1abc1aa906d074601a408c89d302ce2192075c177127603ac1f0835706b205d405b8281258e1014495417582ea000c00f8011012105de07581ae82eb134c001818d0322065407583e10a42143c28e8517127604f44a1848b027e21a209ec6e7069503ae07581752502000a075c51d0a2e143c290929710d2250c245893b09a2134c4a285210a1e147428b8869111e065c4a14003800603ac287851d0b2e000c2e180eb86aa0d5c1ad80eb02ee04f41e582771d6103ae1ab835b03d203ac1e38ecd08ba3b0213bc45d1d5904f61aa835706b20d6c09e417787ba0f140bb41e986aa0d5c1ad903908ba40b20bbc35706b20d6c75d845d1d85059e490848b124d000e1ab800324ea1af41ac835b08e6071c1fa811913a6059c0bb872703d2255c208895e83d3122c49783fb12a505de441800282cf0d541ac80fb8b863b22034c9d300d21224246895680d304644e98871090e21da001c00300d2143c28e835506b20e3a034c35506b21a24764400380d20f8407d894300060a14290850f0a3a145c07c8869091642f449d40f982020aaa034c0f9111e03ec4a18167128a065c00184af02ee24dc262806882ef0c3c0ec86d5050a05dc3fa862d246a038c155417782920c3c0ec835506b21e143bf87250fde05dc0bc919d018a0c4c7b04197861e076436a84af09160b5449d87f5098a1e143bf89370e4a1dec3f7814902f2206c1e5919c82cf03ec26892e1256903ee0018285006718041564003858200cc001888f01f3134c034c93b09b60fe44954003800600cc07c806902ce065c23f81e901f621da0f4c03301f205d4034419792ae05d6082860121ed059e242847d10e203ee07d81e921ba065a034c89708fa11fc44e806910a503ae1ab835906b603aa07cc4d309a205d44298485090622742b3888c81d7413422e904680d30d541ad8601112500ce019816701d500ce07c803301d612042428069010e13440ba887b104e0c3c88a86ed07c105d61aa835924ae17fa07cc03301d6120423e800301f201a4290850f0a3a145c04588b281d700cc16080eb25c24aca075c0eb09a22512075c35506b21964075884122e617fa075c27711420ff449540338582000c1ac803302ea250c37284d1098a251449b80eb06e224ac1d391211d4624fc043917310810dc688a88a1108209de20a893e81d70c3c075417582ce00cc00184d101d60c3c42c896709061b940349115010e213a0b3c00301f31d8c0ba872281d7433c1f04033858212bc1ac835b01d600cc49d893703b644e426588f3128a19043fe86cd0612466c3b680e3101243dc2f38666806703ac001845f08f600cc3918069803e14741aa835b00d2117472e8eb1050e0c2c1218277047a39f2034c01f0a3a0d541ab8ead1cb60a1c121830b01f239ea019c47b06aa0d5c1ac835b0d4600cc034872b027b40c422e902680d30d5c1ac835b1eee11747bf403382d611ec1aa835700d21174019844b1dc61cac78b403388ba0d541ab83c71eda40bc1278033027901a623d835506ae0d6c3b3844b00d23de4395902880d3059c0ed84e108c2118c2f786cd06220f1c034835506b63dbc6a6903b0066196c354920f0e6614143ca83e306e117be1aa835b078e3dbc81d80330a6217bc354476782d60d541ad8f191dca1cae12782868d471d8c0bac3c706aa0d5c1ad817488bf0d541ab835906b6252489c84cb11f2256c18487630e460f1c0bad00f08ba402a075c2c1000612bc1ab8359029220cc0ba8957127624bc4e688cd065e1a8c07583e103b21d9c45089530dae0d0422f809d07dd1a8e43884830ace24820bac833058205d449584db86ae0d6426d92c71081136e20e88a1127d05d600182c11066217423d884b02ea136c970891a89b7273426d882f083a2284468417588fe0d541ad81750d4621642fe84550e56211c0558101104d211e1ab835907dd1cae08088668d4711ec257835506ae0d64351809d07de0e8c48d472386ae0d6c750845d1d491a8e36c832903b605241a0845f89be0d5c1ad87850efa06cc351845f202d05d60ed84af013e211c0ba8935083a22844b1417588f60ca40ed814909be12bc1aa835b0bfa115407188630e561c8c043817490c70d541ab835b08be118c484484b9266136c209884a908f0ca48b6884690bb0d5c1ac83e110ba11fc23d886310ee24cc0f98bef0695218e075856710c921761f085210a1e147428b894301d621a4244856712390a0649f828110812166187896710f6)) (q (ReplayFast.packedGroup 6 0xcc008832f003a003c48388d9110e137c25d8229106e02441ab808503d239ac15f8e8884530864105820905e60554986421983e2042c288851f04121d2497141f1819a042c019820b04120c3418881f11112221a066c10b0066082c1048917019a0bfc18589011112227a066c20b0022042c330822704520ab4300820b055a0aac480844500d223b40198917002207fc4b282d1089a3f0c7a68f911fc63f7c10c8533019919860198917041608247c58fa71f520ae447683dd21fa259416a88788cb7235c1ee88fc8bff46bc98988448a0b1b3c9898e091051129616782d110e9042e019820b115222ec085850510fa38243c2877f0e4a1fbc15582ad01c6179c25288af02c2229c26191028a0b082c282410b9152082c104810b061e0bcc0aa887c88bf082c0bd845f01c647721eec20b1155042e2ff88a881f31b2c33040698416082417a82f30d6e478a019c27b0022082c288851f04121c9c1ee803304fa239407c806911ae16544528589060e089c7da40f987ba00cc393827d1102144400e851f0412003c2ca8091114a0c44971403387ba082c13e90cf006603e415582ad01c6179c32d884910e625744a881dd02160b4c24586c9245d196e10582ab0066041407c90cf04fa0f74288801d0a3e082400785950122196c9718311176219b435143dd909a1c9c476827d12c203e41ee472784160b2416387238d5e19ae0db834a87bb21e40ee803312ca004404f866b12020f7445d466b8da200442d1832f041608240b082f505e6253431e814509be1f621eec8790066259416981dd0da2004411390cb0eaa0f74867866b12b11986330919c8e3f221404288348d53170497146a384160824188830711ee01a444a40f9841603e2019c20b006519b6428848b113519ae43c848b12c9143e47081690a1d199e47b8161128d196e415841d11610f2697a87eb079117fe18188a68bd717ac44c89610cc6252a2f5c6d70bd6227c4a6814918e117ae2c4887d0cc622ba28bc1e3261107c64548917060e23ba008c01104ea07c2251c1c704dd07c613981f10945143e42181611069141e18193128947128c1fd84151079128e42483fd126107c605a85b509450046008930d0a0e145a008c01103e20a0c28388cb119e0fec96f88c68a0f07c420888ce83e3143c0f885071196104c2f545078a0e1704344917083e3000c45185230a22147c28c8209001e07c4465856506ce3b241158ac1098a10da0f8c8a30412104c20583f9105a230c4638e0503e20dcc42b88c908fe2ec22f5c27f1059141e2f5850700221cda2f7c27f0b2d17ae13f85070a22147c2cb4553848a37e2290d30d25c5147613f80908a0f1474283820911464cac971451d8a3a09fc467451d8a0e228c10492e3261a104428bd1231195143e13f932a8a0f228c00888c105fe0c3445f847b11a9141608282aa894b12ec2f540118022228a1acc4cd0335004628288bd252e215c008850f11a6183c16985170646235436483590ff218c21acc517064623541ac88bf0c82129400887ef0a0d145e28288bd252e215c28788d305a6129410585110a3e0824156827d1e9a3ea430282470b2a3fa2287c505117a1294105801d001e1b9c13d882d0a1e30b443f8091010a39ac74982b91d11143e13d882d04fa233c28288bd0416144400e851f001e143c191932111aa165443f80910b12021473882b91d1d143e13e88cf04f6144400e851f0412003c191932111aa165404889f28a0b082c84188c911560b2416386090d5e1af40db81c70696141419188d48a0b234c252801106b222fc32086c904fa233c28785051145143e94b885709c20d6445f832b101e20243d887d508ce16841b483f3118d141e28385058d96162433244a585fa0d6445f820b055a0aac30288d506121292008c01105fa179c1ac88bf04160acc4518305094b041443f4011802221fc2f3820b0642041415940118bce082c00888d506460ab2008c359117e129442b81d50a0a038c45184c300221c9440984db0a0f09f446745058bce13c610582b0894b179c25244db8d962892252c20b02020ac21acc20b04120c5417982f5036a1ab41a5416182c20d6223dc20b04120c7487844638b5e09ba230c1ef2125117e33686970cd50f8e11385a3212e16ea17bc6b70d5e0c544ff82f687c3000c025808f02a10f76307810b0e3a1d943fd813523b618cc1e3c0e323bd0f16299839b17710e9e0018552871f0bdc179857f0f850dc603a913481cb00dc072835e86b734841cc839f072638921acc20b0412195417d435783b2075c41b4355898219a218bc41507f625ca189c52f06bd0b967aa9005048e3eaa160ca971c290a0611e8bb0813b02741fa427997ea141a13bc61d0599087e36684f083d3027c8999326835f1adc34741a3829212e4185871e832f068c17241778da226c20b3c1df2611046636f90c881d71b4c4354093a21a4c1a034c3171111007e80983bb203900660f0929a80230c24880400380320d541ab835906b6000c008821f24ea11cc4e981190d5e1adc0db84f9094a01a42278451003e1814154827901261f247f38ff306963d5c29983e1061a33c2049c093002204644e9887b0916259a049c35706b6004423981b7000649d435784f906aa113c049860512b5024e001835b06aa004408c835708e606dc93a86af09f2) (ReplayFast.packedGroup 6 0x3361048cf30572344a064c069006606c44268325105211ec41a8147064620ac287883703b20044197820b21060b1c41f810909c206ca034c1b1002200cc17e801d001e01a4191847b064a024406680c910fa221411380ed26261df43a890cb1132103c2b2888a81db00cc19286d70daa22642b1889a819306c40198069064611ec192801d001e0244066814b0022027c17e85230a22147c28c80c9114e051c07687590eea1e14989833b0d2e1a6436a82e304ca22e415c83dd114903b623d88a7028e00cc19183250296004412d82830a46144428f851901da104c45940ed8dba021c38787250022027c01982fd065e05e40b980bb00c612bc0d984f9025207d442a40c9836200cc034832308f60c9400e800f012203340a580c901da1e140a6814911ea104c1d588f681db00cc17e9313235e0cec36a88f711fa196c07682cf10bd05360428011013e00cc17e832f0e4a1c3c0b9880501c6018c0d98129027e217a064c085036200cc034832308f60c9400e800f012203340a58011013e0bf4197820b0412089c0a391a91ca239cc639850f0a5a1c9438781b302e620140648129243103360a58011013e0cbc105820903ce033444388ef010a089c2878c731ce6399c0d982bf02120b1c46c414b83c6075c4434069836200cc03481e303ae245c190889e80d306c4008825b006601a4480816106360c54141894d113e052445d8085122e00cc17e814d0f0a1c940a5414d80660bf498986d50ac625920a5c4b902f101a60d888bb0022027c019822705be051c0a6814f0296227c4a68321122e01a412b870b0e1a1d443c182630d3234da12bc0330642245c0088227104a027c17e81ff1ba625648d7877d0efe1d443a6825f011246a405d8257005a011437c42df8022089c04f850f00c60044197820b0366042416f82c711d90b7e10482df05770aec15f8f888a1f0044113803305fa1d643ba82630d3e450216fc03305fa0044197820b04120b7c7c38775057b06cc15e8fa483cf00cc29088a88363164c0f388491056162436580110b4600cc17e825b05060c5419088351052130c0d841e78cb209f40f3932b0b81079e13e88370d9e00cc17e88450bfe12f40f3877f0fde143c2c6882a8b27196499585930cce01a42e0c5c10066144400e851f001e15941b38ec9077205846e983268ccf19642e0803305fa004410484131162204c485858d1d06078c8e382270ccd164e13e8659082a144428f85930022096c01988b526560a0c18a87c88df31be439d8ae49027022445848098c3618ea3fcc24d1f091fd60ab83828e9312ec3a447eb837241b23ecc227257647923e4c011041223ec4b0858d0112089c74147958a6a16523b3c0531a1d173e37085ce8ec702cc01247558856468c26590708e93052483f87bd0fe91cf629c803d07420d9a396c1570e59194685690b70ca201d401e8df5012a42d4396c4cd0d4e110c6e445ef80ea00f404a853d0aea17ba000c001000a03a2103c0391a12081a1b7c72d06dd10a606384288e6f38e41cd903e8e5701c49524727898a13e40db91a28e3f00ac63145f18a964c5a001c0030be1174e00185d282b7000c0ad46e380062ea2326c0030c991aae0018d9482a7000c0a941518006054230cc0030c31044e00181128d53000c94346a3800644ea336c003199119a60018d1c8cc7000c8f345b3800616ca330c0032185185e00190ae822b000c08a459d80061672012c0030049149600185248bd7148c288851f0a322502290c32311751476357906c8a0f12d46504505837e1adc17d44df8c56435226dc1e3068512ce3678506894b1534371435381b61aaa08dc11b06a5117e18e92b6875f16b41d740b18006096c00880b08093137c0244357985245920d4c33903510d5616a915a85b7075440b422981664b6210cc61724fd07c636a908483d309fc45a419781561e7a085d2fb094a23a2066c8ef028e221a034c01104b60a0a019c20b006618141564033806607c40858209261a1aa2019c011021600cc11381f1041217040cb8fb4806700cc03480cd096e12f447a841f11ed00ce066810b0b1a042c01981f1041608242e092e31ed23e7c8118191265602dc71083c505b6404a0cbc10b0b1a0332019c06903e20334085803300220074104800f03d2221c44282270c82069444c81970a3a40da0cbc6410d9e23840cb914883d301a40f880cd021600cc008822911de089c0a391e50eea1dcc3b687250eae202499384db106e243c10c81e88453042c1048229261a40da114c10b00220334704877d0efe1db48f287ef0f0a1c9403481f104521c7c22f422983e2042c288851f041209fc2ca8520843307c40858209001e1cf486b86a883d31724481406983e20334085820b04120584179806902aa07a410c88df1102076425d86631e6a05a210cc3550416082417a86ad05e605540b080cd043212bc8648357098208a210cc20b04120bcc0aa821901020d540f480cd0d9e051417a863d02c207c463884b304fe17aa259c6cf229219a40f381df102a2254428878701da0cf4168889a843308641aac10b03d20334367820b04120bcc0da82f50d5a18f40aa816103e2007400780910a0a40dc3bf87ef0cd212bc27c835506af2244259889486ab19a41aa82298976251a0f4c20b04120bcc0a2815500d205840f880cd0216))))) (q (q (q (ReplayFast.packedGroup 6 0x7442ca470f826604b4792470d9b9e04c470f470b825a3c4237cce0b25f23f921ffcd0107fe26b2378c1c10372066a359c6f10d662a92378c30d06162aea072c18d030a06f2002c12f153603943c980050e121c7a376c5f90569074630c81d08d8b19e41af46bf807a0252359c31117351a865988a1505aa2cf234cc389012919ae05f80bd0379199e22084728cc345ac158410b8216244c43082d311b1196e06b81248c172d5451486a08c0f2e941678b5e8bff09dc16685470ad117c635d84aa8bdb14c43eb45df8bbe3c0c21d8f068bbf112422190008bbb1674239415b82b605e22d2c5a50bba3b041228fba8bbb091c1298e7a8447088c4d545cd8c9a12aa2e0c2510b53093c76845a59cb63df41268f388b273cf4730824d1f0515c60ae8159004914ae23791748a4713d427981b723ed03f633180c081df03bc07e80b081930a4418a80c88a4302c41374511880a25e2218c3fb0861143e37691148a1b01e40de44eb89d62c242c38b0c89d7162c2c68be089d30edc1da857d0951139e27384e9026604bc76e44e99bc204c46e344e796da37aa024c0490ecd139602485f089c301242b8447b8092247a212c0490c0d0f9e02487b48767012498a438980924ab21c2c0490bbd0d7e024932885bf012499742bf80923772132c0490bb9097e02487a683cf01248e240d9809203620e8c0490cc1073e0249076839701242d440cf8092033a0e2c0490d8906f602481d0836301242ef90c482f3186431d410980921d9c1c240e9814646f2024c10907ce03a402481cb188901260748c5902f204241f3835d0362319c31681c5087e01220d8c1bd007203a40bc8c59036204241f3843d18a2461c3c987190fa60e220e5c44701d231640e58c66838b03a463381b118a2172c0e741b181d2071462c40e982f2079c0de810907ce06c4099839f0f82097c6b4844901d1097e0de87c102120f9c29891f30f7e0014023921919fe10942248cac8363079c0bc81bd005a04241f38da504be14c43e082131ab21cec2248717036232dc00091f283cf079c08483e704be111c0de87c11ab2079e08483e7087a05e40de802d073e0b7c22387c11aa6079c65587050e2a1f4a0f3c49f19fd06f608483e7037a327422581bd193a30cc672839f02f204241f38cef03ce18b4224909119b106f66198ce5073e04241f380e304ca0afc21e860b037a33ba15fcc3302f233941328cd90056038c1cf8ce106be331a132cc33005633941cf81790a1a33843e987130e06127c663425f8716097c1328d70839f30cc622803908f5012661985e7038a072c6228039230e1e3c3ef878b0eb61e4c60e8c2f08aa10841d985cd09c211ec024871a839730cc298810907ce112421d8c2f18a200d42e580c70396109c22e84251891072e08483e709ca139c3d587a30e321fb4840872f1e3507161c5825f07263122074c10907ce10ec2238d9719de330c063802d025e03a468687130e060cb20decccd193a336409784e082f3073c0e581bd038a30f40bc838b1a660e5c12f8d2c82f306f40e582bf187a33440e781c509d205e469944e9805a13a469484eb0e0a1c5428692611a611436084843b07cd13ae1968cf889d304241f38533221634c421e860b1a76138468d42bf994a072c0de814102120f9c668844b08920afc694838b0f8113862979106857f073c0e586b309ca13a40de81c50d7e18ec15f41b1826606c21afc4e709d6127c38287090e2a1e4c3e9835f0a5632fc12e87a888f7311440f8c66876713a42738c3906d631421d5c02d230e1e341964389889630ba1b2c39d050d0cb6016926685770e5c15d42e392f225d423e897c85bf042422583e6857f297c69942bd8a920e2215dc45d0436469c90a42898c0218ea0d8c1cf039606f40e281b084cb0e4c1ca8c5884bf13a427580f084af155c292421b88ba42520ffc5310bd9079e2e585cd19c2182c66640ed81da2aea0d8cd3318b204b465b4179825e04c461e4173820a24e20b0c27f193d053613d80968253146c286859682130ef40848161077a042409484e509d213ac2128d6b189635ec277814d1962110c6bb845d17ce0fec602410986ca04220b0c3cd1a9505360e584e5037a13ac071812f02761a6a0a5c53d0b2d04a627584e702960ecc2e1812882970ef40a585750a26146c27484eb07aa0f346418d4b007a05346b58389002635d20a6c27f09d2139c2d2926f087235dc22e8d7a8123011c048414b821204a61e983bd1b05042627384eb216e0f4c1ea8c9481db4b3455240cd843627ac18189ec81930bdc4d282cb0d5a19aa062ced7048a3f02051c4ed1719028605080a30ac2031452e847d14a9031623f828881472efc23f8a4681432f9c5e18a590ac24832048c45d025e031c24887b30de61e8c19640698b464bc2007c03305fa00440d88069109a0c8c23d8325106e20d4414882b03b2051c00787750f0a43348a0400f8022032405080a300d200cc0d8884d064a20a423d8835028e20ac1138323106e076400e800f0122208c17e820b03fe082439280cd1ca239cc0b980e3006a031489486f11d061ccc57240cd80d206c4426803310560c940458828819301a401981b1109a0c94414847b106a051c191882b0a1e0044113883703b20cbc1058209019220c40668f871a220af2066c011065e082406682bb0365) (q (ReplayFast.packedGroup 6 0x8cc058472388e21c8c23948f9838a139431448f785c60b223fcce650ff23d02432c24b04a23cca42ec58914ed20fe4328f588a7f14fc41f885d1eb123d6527858914a523ce0e0826e91e311ac335485985621164265836a8a7f20fc42c853e9057041c41548ef84d24aa2476cf3b04963d92475c66d032d20fe7498f4d04a63fa209ec1f70279121e243883e91d319b41f648df9cc605ac774449d88aa127422c48c587a2404a2fbc8df16e20c245de45c1882212f45f045a98b5223142e04437886e17da473c415232d1fce3f9841307f226b23f9c7f3135d17de2fb904307ae3ad2058c0b108c523962c592e4918b0954462454fa06e153a471ce6109de397a470c5a30b422a42448cb2111222be246fcaa1155923762da92ca91b31de41f848d7947611f452147458816103449e429f8a2210743a2415982b20a7a469c18b030606f219ac33501ae4662412c6bd1049229e1fc8b1081af035c453478d953e1e34897467782ae133433b46eb91a61bac58b8a0c8dd712042468a0487cb115422c86eb093a0f921dcc57d0771224e37088928b6f16dc1af457d8af215f246ac66d22c914464bd851112e5234e5818a03090a2c2a465c8cb06a123460418415181522364468af4919f3b3c0b58f22919b0dac22a48cba36e0342418c2b510620ac2464c30f16d1231e33683f28eef146c3bb481d88b2115426284389033207459142f585220bd2002c39d000915be1cb856e8f5309fc3d4428b85aa0a2a3f6c6d10fd9076e0ed88188517121414548c387763ff2460ce9907823ff245fc89515f913f627e903f07a23b4245cc3cf07763ffa454c8b9115122f62fc88bb8562037c22a4829a07e0f4c81e465b8cb620a245cc3cd07a63fd245bd28d0d4512b6256843b0b99228e5f18a5305aa2e6a43fc87f11460f5474a48b5870a11d2459cf55050e3fc23daca270f6922c65ac8a4d059e2e52457cfe9079e3f7a454d007079e3fca453c0db037922960198662914721fc7f948a1a27a05ea44fc51b0afe212c0e2489d8b3a11d2441c30116f5121e8e18487146d20a644190351051215642a88b705aa22a244dca09163e0b5457c46238c46071244cc2b1063a0a8244bc08d011e0092447c88f14010d0e0ec8342912b2a2c1878b26892b0c0424a48938c920712448c30315d9223e507830f13cd2236586830f14fd0cf636a833c905b1adc416488b879e0f5c74f487190e20e7c1ca901891130a8c16344df89be4bcc8e9439987320e4c7f64887830619aa442cb0d15ea29fc0ba8b04910740d475a488183f203022f8c1c30be10f8601983e103350e3e148838e85e70a44179415f82be057432b4249a222092473f82431cbd0926124824f1e7520f602586768cb70f541de83cd1d5d0d4e1a9865a85f7189c091928d24e61492165c32705960bea08ec11d107921fe1e683d11d3521de43b8dee9037063c40d484990923cc2433c867048e09447c5487790ee380206ccfa91e9a091c7f440cf819e036422a487b864e0bee14882fa90f321e46ef824b1bc521e612382511bf1206e151881a8a9f4b8c2a78249049e3cfa2e0ce5f0b823a9a43bc2431c4121ce439839b073e3eda439cdfb073237fa438ce1b0726387a436cb011f7921ae01e8098894301d425083b490d30dec012411189160442252c0bf0cd6012425248679e56092c79748659f5a090c7f448499f1a090c7cf4305860a212454c8307155d218e02380451f3516a681085a91f011f1674b87c490bf36e46f082531c2921761278e9c90b309441298e9290af094c7fa48539bd6094c6e0484fa3d6213c126930e909f39541238e74909b08ec11c850b1065212e2a3862890930bfc1868aa2908f03344fd430586160c441828b72908b21145cd830716d1211618682ff16f5210e4208a51143e0b4451b45e18bc20ab2420cb4d059e0b545ad483f947e4bfc5da468194a628dc4f781751495121e2438a428c431a04310483d885e11ca41dca19167e2d123f6c6d30d92305a325c52f0a66192c7c2464f85f6193c3f6483786be0e1422a472b80761caa41ac233064d20ce00583668eb71c3c3ad483185220c9a417c6bd0d6218ea09cc1391c2920162a4919e83970ccc0e281cb100920b62c186aa905703dc01247378e6e0e7c1cc8e28904b1adc412482987763b1a413c4e10b29054e0468152904b160c1714823a2a629cc527848714d9195632a916088db0e2404c4125802604920d8c46d0361207e004809490370bec19343e98a560fa40de481780920e1a33bc1eb033118960978e1485d719dc31242cb8d6e0bac165481581fe0c9a16fc6db05bd03860708024902715cc402c64f0a49188e3db86230a491c4e3898bbc8f6b2d4c3da8bb4853f0a7c17d87ed8ca61492387c70f1bb204c471c4681a1c636cc0988dc08c4b1a040e24621a1c636e2171c6250c421492041c08305c51f5e3078a228fa710443e9457d8afa07123e9c413138d1f2631481c4824b006c09246758cea19fc0e2465b8cb606f23dac2d3147d1ece1888a4482730e6c7fa40ef8372071c07781388e1b1c34385c1330e151ea607f92908a57014c29547a79c163f7c1ce8fe48f1b2aac1828b6e8eeb2cbc1678a1c8b37166c32285248ecf022c04489848eb73c2470a812f20091d664d3830713651c6e0688ec88e272d5c1698a4483a3) (ReplayFast.packedGroup 6 0x9cc3e141438c96050a17cc03305f1251612a8de292870a94327494196ce2b3249fcab708222ad249ed21706b51bde13788ed257114be29786f692773da48098e2107563e7a489d0bb04fe120244ac895061a0c2c56a48a78a6220323a9c59924a6244a24dc59902522e0c24d46758cea1d4a218c431114e2c723a9d291243a1d4a25cc4b9181924e660a8bb3163a303456692c503451f2625c83fb17d91936215864d0f9124de1a8854e926b091c74248c5848e3eba3ebc60d0fad222e44588c51d5124ce00d842f113919d69298129251218a433a492399d627b248bca211471239e0038e3682a3054407044b79a860f661ec8acb15a212dc56340bb83c6444c05d489f93ea47444fc483b857a0e8a1bac375118d20b648b84728eeb2b245664607955212c4553457b8eea181a240ca3109010f6625f883a82b3104c4734021804205621b8c4cd06e108d63679324815b02b411a431986320f62136c57b04d90dbe007827f124507a60f4800e869f0d3c1b747978d7a20b2256c64d09591dde2bd889e87c307ac1f044a58d8212923a9c7770ea61bbc3e4429b91d20fbc14d876289470a5417182cd0b66128a3bac2d513d117ee3ba8b3487d717ec3cb83eb1329245e0df81c7122d05be33d817102de3912498d0e51bc524be25182cc925723bc0e2467b9df63f9c0b68e9281374a5c497859921da06e47118097001e494c15a86e1125642f404d83092236234433d409b9262166449790ed037206dc1388e23012e42f492983510136092488c88d0926324bc0c4d0bd124d026e12e809b031124be2cc8bc921460c241f8828288df11bc0de48d991b223b2495c53d0892244a494ce950f823952136c26d2475249e49384110826265a493c995082a2c72409c4b114d5126e24d82a08453047c11441f383e63d3217cc81305f124964b68087035120ee261883a91e723cc8ac45b18f3e0fbc2d883868e9310843a4492192421214492841507fa2fea492c9e107f62722490c921082a0ff45f44921939e0fec4e0491f923e10ec291491f88e211cc48dc6af22f52466685891a91272464208841313c510e63b183f281ab113c06a8438830f3c340978e1881eb061c07a483b8972304233cc83b0cf2224c50e467990762cfc5a043b38cde19e41d940d581aa116248dd05f082a10444dc489388fa122c50b41898662224c265818891933d941439010910706e416147d3805e00dc6e34481946610445e243098fa6246a16cc48d090227c2076c0ed1106232416c830901d924765cb8be1061e2ada288c51114b21024536491b91ce27141fd89c69233277c20a8c168ec702bc3b145e987e602bc2f441af81ae0f9a0c4c6af035d06060c481810379245e03f859c9227185c3474911937e10545f0488391062e6a311c6af0d6e1af4311479b8f36013217ac65305e9243e1e783bf201922f630b868c8a1b01dc28648b581de09ba446c40b081e265207dd29701f51ece32a83512271195e3d9865713d91ece18587b285d30ba416346b3908a2bd4575830316190f6e359888c87331d9c1ed40fb8b8603ea1c8c29511ed02ce0788387002602cc2f4879e81f7158c07d422b9c2e0e747fb4109873238441c88ff081f709d42b288bd0ab24c4408480fb09fa38f41a886eb045620a43e0410982121ba483681bb036e16fc13e827f001e4bdc45a8479108620a42c080fa917b042413f914b012d22ee4f382cf14f521e643c896a86fb1b3c1be48999132282232bc30d13f50bc6178865691332be41678ae090f3262c4c74877a4ee280a432c87910ed04262b181088bc3178445c439187223fe2420cbcf172920fe4de82d512e106a60d48a9513da0b4c55643818d6201ba084c1090b860e0427e482984560e6c13c43818b8616fc41f8565021209fc13a827d0aa221041c0835b10ca428440fc829079a0f3c82a422384462e521c0d2f707020e1c037881e90cb210487f886d0046486a420c96d0f6a1064421483f8b86042428047ff86220c2c3894759931e266416a896a890f29f4043898e85ff1d6418689b305fe26a2219c96d08261ed207ac0f502fe01240124371886637220e5c02f0072378206cc83f10ca0362084c5c302110636344911e821309f413f85630aca297c24392f702121ed44b684191082287c1688a50821309fc1b885630aca297c084811d04fe137c2a885590b8a16fc13a818d03950fa644c82b4839709fc00781cb08e222ec21e88a8831b1adc360818d11524284988418d855614fc1f380970bee0d448e0410984fe0dc413f856304fa159452f85510ab217142df800f0212072c45e88bb0ffe181415583271152065498841098d8211a422893110bee025c0c2818d07d204223ffc2a101be1ffa45ac8050a4a1aac45a490da62242dc2fb48b9855a492c15a437186e24c440c888a886e317dc1b89310908f46cc07845f791723fbc7fa430186d60b1a066cb89019a122c2fb40cd819a211c5228301146917de55085f692171a0c2cc49098dbe166232bc57f0cad07ce1438fde822707cc089438d871a094c82449078372419a482c549102d08d611a826e920744dc0ed4901857e149247fc18f012d23f617182cc87034bdc1c08d250a9a0b32476c5b511f914ae164852b058d21b6476886d04a2091c7d848ed91da3e0247ec0b504dd23ee13f875e8163))) (q (q (ReplayFast.packedGroup 6 0xc447d83010d761b0c0e681c30d82110c23a84a914be17ac2ab83a107e642dc06685e507661492066c3010d760ccc35a83310546041434780cd096d0ece35d86c32442498c2c1834f823a459a192c0fb24c50c0601881c90d6a06ec3608081088a112c226847509f201b4035860102021f041c58a5e85e314ec26d83b285774a5c13f88f514050abe157899507f2264a157c3fd08262c3a136c3ed04da0fba0d8c46f038905964a38f90823b047433f86b50d5a1abc29a824904fe04a48518b8302ca06c41d08459089e1cac25588f101a906c62c2811d0d5e1ab436d86e10cfe1b7c13f81290a6a2e0c01982af02ca02041d183631c7609cc0d88de9117106c613f84311746028c15a8105119e0dac7f240a384fe4a5c34d8c0b0cf2028c1fd874b16f9059602592ed21d60b3445c411d8a6a092413f911502524b9c8518b830a3e15cc3a981650ace42c4270804b25da09ec25581b107420d8c08e882d08a6222433a411da5da09fc0948443023a0c0433a411da5ee04741f441b18746113c23480d482cb159c13f8165025214d4973851f055e09243a990a3222a16142f88325066e0cc417e929704fe29bc0d8820389720aec47092f10c0d06c6198836b1a71059613d827f0ace129488a929702ca06363da84110c15059613f9115025214d4973851f055e09243a982fd214613842b3818d24a64a2425284ad02ca0aec2b5838b1f2a40247098203008a0bc423d8f57074206c41fd85311ff640042a185cb069d0bc694b827f0c2224e215dc2f10971059629a827f21464b9c28f84e10ace09240c69115252e494c0949289094a12b422b8753055e06a423d83a106c606c488784530936038c15d816512810aee7ca90031f96177c7fd82bb1c2512b63268c3e894b14d413f90a325ce147c270856704920634139875305fa44542c292970c4e09ec53784a5181619e42d192f108224afa252c249222a14d413f812925ce147c157875305fa159c270827b0c1212920c6c27f04921d4c9449253031e06340d88452894b4a5c13f869b17460d54074447b8746063439584a4836302fc05e8363221e12b40d8866a86d74a5c13f833b8d362e8c16a80e8855f09fc4b0424984921a2415a84490745092626884d7055e041c13f81290d1219f4019867304fe14d485188eb170603fc2b3871124a20dac15e88f90f9e008c94b827f08621a6c2a98249014604cc50d833a86d700cc1bd92f70ae222e2157c68909960e8422a853504fe4a24157836b245211a423d471183ee0d2a051c48b01451b7636e825304a239aa36ecf9f049e39c20a5c575029515c62b890ea87c7422c80243078b121b44183864107c51b1615182c88b6b16d411882910d7a1ae4949466f8a4a16cc0564623824a14322f4c6e70e21097605985e904b916f631184708b3715cc2cd45b58036002c11885208b570e54920449f873a127a2c8c0330db615542ae88bc8aff49c4499886889931abc264455b8daa18c228bc7e313c105b60cf816d02cd136e36e85370cde16442de86c5120110d64d0843482cf059c94b89e682cf059c2da44978c8a191c2e942dd85ba432a0b3c49702ce260224bc7eb150609fc0fc81370a1e2a248aa8a8b14fa2a342cc848505aa161c802416782ce29e43f58a83021a077428b916f09f642f45e484c5037229f45468a850d9e158c54584850c1a0b5426d8781092e1ec4540846706d2208228bc4151511059e3f58a8304e229f42bf85170daa09d454481670f021fec31a45178ab6145a2bfc51704e229f416a855b8ace2a2a28bc27114fa0cdc09385ab10fa145c16a88bb15161874372927b038a24bc2bf85d28a2f1fac5418a7f090609cc4c0827114fa04342ad871d0f02145c13a8a888fd71fac54486e9222a26044d38a7f0b5610d41fe8a808fd716ac4d38a7f086a0fec540443586e610d43f583f2934f1034544827f081e26022d5c5b50b562a04358911507fa26022dac9a7150d16ae35885ab222a26022d5c5ab0b6a02dc99989a893430dcc4d049a9a17a29f24d0c6b10d7a26824d3c41108262a2413f8980826b2f6437f8b968127122c0f08093026924ae94b91151ef5215e7a788571d290bbe177892a934b0a4411f498b86a2213a4bece431c96091c72044ff89fe38224bac5310a663fda4b9d21314111c9e262842b0e4e13e435b920a92cf00b46834837906e2072498c4831589154e4ec8931049e154a0bbc17715cd253e2c6894e92cb0d8c020419d807e258a0c0c1eb033a03cc081818092b7254c4ad48cf8f1a104450d416d82da4764467416d9e223a9c0b6901e92c714e41b349618b2e15d4475495f80e645da4aecb9506162ad24adcb0912b3104458347c986f61f2244ac895177a0c445564957887611d22a5c54b169d1e265cb8ab717a605d45f0433ba52e29bc257827f0d362e8c3c4833b0f0a1c944a0923d16fa0fec5c3495597620d4427149538816103458e495186e63dea308c6110f13028c3c48ba2929f162c5dd494d9cde37045dc8e5e914b2ae4558848513dd1dd69418afa89731dd456484b88f9316740544629a52e09fc527841114990bc625f87c884cb099417881c48bb748b457f419388d215342ed86288303064c45281808d3b1a74318494b8d5e44524a4c6df0d1913962728386928f011470540e981d246ea325c27f098e) (ReplayFast.packedGroup 6 0x16f2177c00705dd0606003818089b7001c27244b9800e20da132c00704c906be00381ae81cb001c07244ad800e1a6224ac00712090ee600383b8819f001c06740d7800e035a0a9c00702a5120600388d288ef001c2be446f800e16da236c0070eed0d4e00383528863001c44342eb800e0baa212c007102d0ffe003846c83a3001c0e843e7800e19aa024c00700910e260038424870b001c1f34365800e1eda1afc00707110cde00383848667001c1af42bf800e0afa12fc00704bd073e00381ce838b001c0e241bd800e06f20a4c1490a0d0cc68d1842b25d5088e19883ff04450cc611184191a0103d600380f483ef07e40fb86ee864b3f7c7f28f4d06ca382a182c30502ce12542ed416182c21202174c1d523ad0ae64298e3884db3da41439012847b186c8d142058db617f440441cd888e1594226856322de08140e68205088e110422685650ac645bc09f8a5f20fa09d413e85c304fe10cc10dc98b0f89081629c8447089a170c102827512a90816003816d05fa45bc13f800f0aca15442b185c304fa16fc2e2813f06be149410286090afa138a102c88d16162bd41aa8a02839b04fc26f41c982de025a001c0070a6a18e431b855509c2000c41341999412282c20e896a8277250c19340f1a36e0d44136408381063c5407883d71c8d03c60cc8f0f02763c3407881bb807a33020ccc083077e3c5209dc083079e3c52078c0831e2a0f5c1df83cf07a6391c7878f0d1e2619446fa873d099a0d5a041c5c301e2020c78640f181e20e846e785c30a7a00cc77d813f025216645e4814b0e1623a434d40f181e2111c78987ad07aa391a078cedf00ba14c46e78eed008a1eb47238b651b9e0e7c78840838776428c787406580ca020c7b582532049020e12782551f0901967328ed704a23aaa02cc007047901362188664806306fc17440298c0633d2003c059216201640148c250376019429c804d06ce111c21d8007189900a60dd8059010604ec0148065043614b40cc8c6901e20e9421d8c81190a091c22380310422081464b40f1833206ec02c8065009a072436181cd0d821e7c15c8c7f12ae03c215cc19900b204ec6348083043614b461a80450b5631da0ccc083043614b461a804504a60664018421b81061f740dd813b00ca32f4223843b006236bc6c7853108dd06ee02c804d0d6a06ec27c89190b86086c6d383d51921086e1eb83d3191904ee0328539009a4262041c0830fba33a2041c05907ae31b202cc0651bae013604184ad00b20e2c0328c35074200c42738c3119b60114912805f0e021bcc39f821b009a337c91482b8814715ec48b8a5c81431ed4219841104fe182a041c1bb00ca12b402c81c9027600c436083a108ee073436183f3064a0e2c051827f0ac202841fe80828147019405184ad00b230ac0dd81c9027600c40e686c307420fcc192869b026230ea051c065037612b402c81c902760c9401886c1074211dc61a84b90ace15946058045039a1b0c1f9808107160ccc19b8331061210545d180a3258512e601884ad00b20e2c61a84b7026604bc65144b78a5a1efa256c0650742073436183f30aca42c4192830887670ecc4c18922864b1ad40dd906c857330d466582b9199d019603290b106490196040805900c90d0e36b83428497092c59944ab8ec60fba252c6ab1139128e23e9306893f07642b643138a5e0c4a125c24b04a22312125cf3704963d7224dca03142a291c52989ef0fb228ba23dcdb5128a37ba0bfc08d02fe045433542df892e0b7a218c6970d3905967058f4d02ca229c7f542af886209fc157446f8bda081639c87df0e7600d42e582050e8d116600e866e84931a0c1244397805e127a048c397012102b62d780ac82df09fc0b744458416128a059c54901650a6e105829a81eb00ec07a415383d6054a221c549108d10fe32b888e851b1e6c146423d8a1a08f212bc55f04ad0ece0ea81d703b225ba1d5c84312da106c305416f8aee4b9a0b5c16f0cf63a6c0b58f06865b04a48518669032d090630584170f69070e85e828280bb3bac0e18f2700ba3c746ed8eef1e1604cc1d541c39e4e017478e839d1bb501766ed805d07423c7c7938f0b1dd600b42b787030e6a070c5728f288387070c02e4215823a166202ecddb00ba0e7c7934203a14e1b8a02ecddb00ba0114777405d9bb6375c72680b90a723bac014805d0e061cd410a8f292586080c1228240860316748b1424197063bd2101c2031e3a170c1e78f288407080c72685651bad080e2e183d71e5107fe099896683873c9c6ed8f0b0716170c0998eeb1dde0cb438086f303863c741dd90a31e41070e1c5814b07423c843988f1e833302e41cf880c832307040dc819880a323b402886f6828329c418440cd85fe266a036c11f058d01ae25e881280b3016447d86b5222a498a02cc081019a01ac066806d0602016493487c080b30204066805900da05043e0839b186d0506066806d0a6600e40a08191211e1ccc39c87a30fbe07fc904865909b200c421f84930c5a0904697414191f6498c47d80cd00da02040358c350d761b0c0e18337066202dc94b81410b0a0ecc17e818f1a7e29bc0cb84ab04060f1462d43b386021aec35a868f22cd050605b8081019a01ac0368c3502820f1462f4141819a0f3c03640cd8602484429c8449039206ec0a086b520da)) (q (ReplayFast.packedGroup 6 0x3e4c2118ffd08661cf40dd80b711960b943a044339fe205648464423884605661c58f55005a170c1c78f93008a428c7fe842d07423fe4974873107da1e740ac89dc885b3fc42e190a31185052e0068e9907a23fc4460814b2111108e1df9004853f0a7c28843df91660174273812f050e3832161c2c307bd00de01c87d2806b00dc01a90da87bf13d421e906d0d5e438483e90bd08460f7c27d8331086a0e3c48683c38786182a211c4fb07be13d421e91150d5e11d4198843525da42dc83e850f252e0e3c2fb83e98c160f8e1fd80a287bf111c27a43c3882a25b2198c4c506610f06289850b01a10ef686882be87730afc06843b18daa1b3c60d424d849a25f477482451de50b6616c853311490ea6207840d13c50e9e0a590b307d90e6625484a70d7201d48b284e8831710c40c584ac8727225445f439188c60a0a1c7c38f09e60e3c88a85c30ace0d4a1c7c5c312110d4e2cc821592161a2404d40d1801a15a2038c071020a034415a41c9825e1a6a068c071020a085404680bd007a12040ca831b08a60ac4105811501bd01c610a80bd017e375c94b827f03920e841c5803d0a721d8403880d104f6443c43583ff1bea4c343e785670aae0d4c30b80ff0b06095c932839102490d4e94b8539064e193c14c829106a61e5c238843b123e02dc88e83d906d60d92038c21504fe01c42bd859880e308541c7917d00e10e3e22482b480e3375c4358071007a072432887610a721a4c01985570b9a0f6434a82ae86cb3e548038f571716384a18bc921053508563af821505690a6e18b8a5b07fa25ea121c8250591085604b800d007a0c848508dd7031e14e42ab82b108a6178c3034203801a0a0a0e4cdd7074200f48db81c9001e080c0dd89c309560a0c19087208407072429c8dd7074200f415a82ad19da0a6a0e4cdd707424b1c8b286b906ae07243968df48393375c1d091650a8a14e4963835700ea00f43d0833f221e0ac4105820281f7182c4218401014503462cc857b0fe1030e3eb8a2b0c2a298a02ec0fb1dfa072472282151e02017478383d30bde3c2202ec0d107be072472280fb1dfa0854780873d1dfe375c6e680471e0a0e2c01e84af088e177c02e845d0b960db43cc875d166e108c2138ef70926030c10590a90af210e2068c1c91c8a03ec77e82151e0201d41da80d1099a37d2068c0fb1dfa072472282151e0201d41da80d11de249147848edd048e0abc8be841f1aa1085607d8efd0392391401e83bf077a258c7848f070b86111c10a859904fa025a0e4c1c907ae3c220e4c5c301f63bf41e0814b1e0103ee1ae836504863bc41e88e4506ba03ec1dd83cd0392166478084cf1e0d090e1ae8edd0726090c1c78efa872737341cd82871db90d961b28f08871f3bf41c783cf1e110e3e0068efd0b32428c3448f0107863c1a1b2c3cf1df90d5626188a11c1108de85e830882bb0c140ae865d0a4a08dc8ac433783c607745004289830a023c046811507cd09f6302930284eb17ec5088b28823b1b6c2fe83a7023a1a2a0d6d1ad06360e3a026c6cb035a1fec026863110221a9454e41ad8d961f9440781ac84231ac435e828881ab113c19b80d4839b0e7c1c98dbe810f370c6da82511b75009e224844d0d1500362ac8565001a426407d400d8422021c01385630aca170c2a8827f01f609f42df85c50c4e04fc4b184df14be002c00692f7039a0ad41f486390cc210ca0e6c42d06ca187c94a927908a6071c1d440878ab215940e6916f0dd2009c2ac85630aca170c13f80fb04fa09d484c84470876426c92b8bc9098a021c1aa839f04f224b442643558ece188434040878dd641f423c856b073e0e644424027804e45bc01386e90ab2158c2b285c304fe426c26284d1042203ec13e82750c4e258c84c843b24ae138c4aa800b077218940b3860911ce121c04385ab061e0d544b542118ab215940e640278ab2159401381cda0ea03ea013c5590ac615942e1827f01f609f413a8963213207344aa813f004e0f8c44690fe804f009c21d86250bda19ac10883d71f01084629882110e661e8c1d883d71e4919ae1eb90528bdb0f5c82b43b18bda41e41d846259da6397c76586210fd23922214c1310c490ec62e5842907624204249872e8c9b00b4578463985620c6c1c244338866213a1aac355133118de433884882db16a40b64627839a03ea133c2670471188e1ad88428c230e8c48c4153817a054a303c28308b202522a9d1650aa516ce12d80110b65180e134927c851f4afc46b847f09162eaa031c063051d17c603192048bcb018c39441b380c606ca2edc0630df916f603187da8b6f018c3ea44c78b86131c973417382ae05ca2d7d29714110cce29b83330a4916ae586899b00ae283a000c7190e12000438f45738cd214dc99185730a490cc639386af066116164e8851f0006131a198c6ad066115ce2b981ce8afb1b94404457b823a1eb22b8c0ab02a646022b7c4cd1b9115ae70a83d71b71158672a83d71eb1154e8db828287531ae41d4879e8a87108496e453d8092339a29dc6dd1c9d127e36a8987093d0bc6342803305e10b6616c88a482d714fc0b58166849b25f412682531db114be296852e8a6724c44fc452f8a523d6a0bfc92f0505001e003817e8a1b001c67b41b1800e06c2283c0070c450bc600382f089cb001c28644e1800e) (ReplayFast.packedGroup 6 0x2d43cf420790c612dc103901287f3156c579856c87eb183424f426d90da1f0c2d4418784da0f3c0c38e191eba12dc7cc43c792fe277c24589e4806b00d477043c586ae42da1d2c01f216e222a1cbc1891c2a0f4c1e78e13088e38321b4ce150e823e5a1a7c7fb05e31b3c31a412986e604a212eca3709fe28ba03ec5390742097203bc07700fa0fd20c4c00d0311000e006800305e2487412485f50ae50bc625880328007003417886850066000a195c27306a209ec94b827f214645f441e832b14de0d3c2a78bb1025a091417e84ef14320f4c5368069147d0d3e2b3929704fe0064157834f08ea18847bd814b07ae1c3a1a7c41114110cae13f917d12b609e45d8812d073e18a2179c797104a212a174d311072e21fa167c66105690ace4b6860b0812028a117c22f0832106c536422f92f6105c4bc421f8b52314c43641f18ff2094c49a41e98e1a1be20f0c2f3060906263028598829f459c302834e82473e748088f65078a387a08ec549049103ae2a38248813b2f7c16a8b9681274a5c13f882280334a5c5058093013a006459182d503122bea00cc0930032058c94b8a0b01d62bec1678ae30c0218748f48b1d097e08ba075c09d132e104c091409d8032027458e84bf02c609ec117409d8126027409b8b22813b4a5c50582d503e1024e0498b2301d62c5494b8a0b090a052a049d297141603ac58a85671612120c0a5401982ce0064591809326422bea049c0191646059c13e8b25012612f404e4093a52e059c049827d164a1b3c50581df00322c8c1678ae301ba2bbc18183410f0a1f340758b15218e2c7423f821e81bb0c6c011409380322c8c0b380dd01262c9206ec0191646059c0f484d5163a12242578371023a249a049c093013b431c58e4093897a122200cc1670032448c58e4019803209f459240198da64a5c50581e101d62c540868019097a1f443c385a715f60c8404e8ae305a6128c04983c701b9027694b8a0b00321f443c385a715f603ac58a87cb0f62119c1b487c70f7612f40f0810d0192427c57786b106560acc58d83f9225a053c58883a5013a176a159c0eb162a4a5c50580190f961f443c385a715f6427c35687b123c210842b7422f95f603ac58a9297141611fc879822f0911048e85e8b1c81d713a4091892701d607c613d8afa81d70acc5918123024e206458e85a70f021fec17481f115c603ac0f48437055d0ba6091895a8567048c2b3895a8247448c075c16703aa03ac59282b315f61dd40918ae3059e126458e82e9090d1266260848885d338243c2877b02ea12ec0b483cb2249048e0758b2502ce0acc57d8e090f0a1dec0918499164608f4174449981d62c940b382b315f638243c287cd05b60b5458e833120fa1d2458d448786622c6a174d07d0a862c6a159d0bd01d62c9458e8167090e2c8c16d87c70eda1f2c3fd87650e3a049c40c86cd09322b8c17491db0c1e0b4c07182850c66179c159850104f6265a24cc5092105121e30d86010dce18ea075c20501d62f2458e40eb964603ac0b342e985a60ba2075c50b15c603ac3e387d10f761e1c2d38afb0192121c5778b1b028e190c25a8499084241f2075c48b01d6460c58d450b85a6122c0a54509850a0a443fe8aee8a03240c18a8aee89131bfc2768489252e2062244c6ff0ace2c2424484e889f70dcc15744a3a3221da425142d181661a3a117cafb0f1a1dd411784fb23e22b8c1688567164513ee0df84fb21b2282a27dc2d50a0108be57d8b0909f606fc94b8a0b045e14061678b23091e2b8a27dcafb23e22b8c16784e9a52e282a1f6c345050504a61f6800f025219a226fca6114ca162450244d194e62174506401f921e007a0d3c0e305fa069a267ce090f7a44921c9c3db087e12341c9447d80e20e8a06ec47d01ba43ec25142458b26091412382531d0111de28d884b08ed12c62e1858486eb14241ba4073801601ca0e7c519039d0ec636b83b084cf01dc1334039807219320fbc27f03ed11be2378524895b00243e444a985220b220c0c1811c69129e1c5893c86eb14541ba43a987522442249c291058d0dc627684a704fe0dc420584bf127d0dc620584a709da05841b8916504fe03fc2e04371892613b40b084a702ae14340f58049095a192470183712636146425444ad8816129c13f85c08953225c8c044a789da003448c44938816104c20884b1136e09fc5e944878c92132c2e7447b8b12013223ac0ab06e6446c88c83a308e337d49764453898a3b52227c61b0ea910de1148570849b04bc02e412d84f2213c096824c886705848b28918810f021c23d8253049e3882039c01b00e6148211dc5770ba208ea08cc0b3023110be0f181dd148110b61a0911707610f3621b92270cb5091676a82451f7d073e284851311ed05de4cd8a0f161a2c940bb8b2682f31b942ae81cf02f101ee3b1802500f61e7a0dec3cd1c2501ee03d81bc8847187445b44058f6a028c202860a872f02cc2cc42e58daa1b4457d42bf93ae1aa4217843884c737cc3c98709072d09762a480d0802f17943ab8262802b002400b80150f9e03f2124c53501a1085694b827f031902ce2e180b3049202cc10a8567016719f433982bf0a6a034434184d1099620bc40480b304ba0fb40b04159813204941ff414b9c2205640a58dd7085a14020acc14b1eaa0564802852d0716)))) (q (q (q (ReplayFast.packedGroup 6 0x7c08281e8803f01040a68063003e062403d8601252e03b41e0838b02be06a423c87ff0249057e30080ed07820e2c03d8063003e062497b82f5030e0c14092c86d10ca092c09983cf127503b629b92970c0200cc03d8063003e17e40c4800d04ae149494585470a92154c1ad884321fe24bc011826d10ca04cc24d401f808201ec076855700c60e8c0018537001a0d340198601252e17e429290ef024a09cc90d8023035211e43ff801e824b23bc89a8721228e080c1558233082e0a8497b82bc81db010400188ef00c6003430092970a6e0f04068864b0a8e15241ad819880f701040a6807a815325441f5407b872e06240a58063252e22a4457844b00ba04bc21f406380060104435844d0006010435f84471396180403e80a907c10106031844d0c0201f40c48041088e01ec0cf816a80f705b40068601252e01ec23c92f7030d01ee2a7808701e204cc34d917d0535018e0c480410c024a5c031807b25ee4c44764888b08f21ffc2a787791c0e06a203dc06300824a5c0c480ed2622061c2d4808702663b2444587791c0e195a031c063031203b403d85811d9101ee0208601001a1bbc001806301da23bc019807b066503b60c493110a9e048a03dc00d0a9215141d1843280c70104300818925ee018c10a931080c70034308800d0c0214dc2a4812501a101060068601252e179c85e827b031209c403d804126223b2449b80628083003403d80ed0896010429b8601087a09ec85e803300061c8c25283c1024b0dcc18440ed80f6003429b83cc80f70624006827b217a180494b807d08821134391844711a205b2001c12504f6003400183af046d000e092827b01da01ec1d184410006007429b84e103c10496076801d03de049494b8003001a18041d7833a824b01ec94b80ed0746111c001800d0c0242f48be817f078503b6001807b003a18041e08125217a0734076835b088e45f40fd40ed801a18040928bc9224642f403d801b003a002c29b928b087206241e08003252e210c47b817f05220a9422384c501da0e92092c07b0036007400585370c02003494584390c0a0494377827b0611049600686010c0a01ec00d801d001614dc94584390312080406883c100064a5c1dc815f024a073452f840511fa23dc14881b7054a0a9c1de883306b607741ac80ec83bb387c0f48f65040e3e720e6c003252e01ec00e86011bd207b431141258c0214dc06885470782007494b81cd036e0d2c152831511ee0ef48e68124839b1804006827b04e2062429b80d10a8e0f0400e9297100a4b540ee400380f6073494b8397003a006c005800d05a60e8c001828085a7052c223844d09e645f402e86b1025e10e414d41ed8a6e0f0422084e0839b073403d800d0c0214dc0f683a3251610ca0f6c00d072e052c94b844d0393072402e41cd829601ec00e801b0016003430092970a6e10e425583af257a19b403a83a30bae113422384e10656234203dc5370a9201ec00e83af039902be05791150702220203dc07b0c0200342a481890a6e034403e8013252e0af497b81ed05a6101414042d383f20b0a159c60f093d0a062fb8075262107b6300800d00260af497b807b031201f494b82b305d201d42fb407fa3720a7c169848b16c62d7420489a280f7003413d82370c0200342a48271031214dc068807d003a4a5c1d783730a4a176447b812500f6152c03f835f1d9107760ee818680ff1804006854904e20ebc29b80d106e64a5c00e85250bb223dc092807b0a961754057827b036a0d140f685d10c06025c03f407b803a006c009800b06660d2403d42658036002c141852100e61c6a0fdc1c3001614dc1b381ef8bf2095a0f0c189030e003430092970a6e42f413888d103bb09b415283ed11ee141c092835f1761070e29b81c3039b17e429241c591a22ec20e1c1c30c0206240c3800d252e151c2ab854523f6111c0e2855303320edc184917f02fe24940e684e2838b42f41388a5f0501070e0068601252e14dc1ad83a301a24a2c2a38199217a10ca0ccc2831086073c4d2892e830f061c0e181c50332080a0e2d2970c02226c006801904e607720e1c18704e206ce0068601252e179c13d8062830f061c85e844b030e048c104800d0c024a5c29b8479036623dc16482ab0d0e1abc88a909b106a0a0a0d9d2970c0211e40c381230522180c13390e903661abc717879f088e129c41d90fe8367048c300929708f20a443018187098a06cc0e2867104c906ce0918601252e11e414890e904ce14dc0c3820905c610dc88a906d03de025c223871a830f180494b81fb08f205fe27984f50d5e4b5a091c00d0c024a5c29b81b3024609cc85e847924f616cc137817f03721472091c1b3001a070c0d98601252e09ec23c88550236048c49586eb0d5e1b7c1c582cd1c5e0b248be81bf25da225c152844b088e07840c3412384f602dc88a917d22d21abc16682c9088e134c0df82a503c2048a0d9d2970c02003400c81b304e609c444d81dd883a1d620d9d2970c0200342f3806303330034300929704f60064064c4111135018e7bd801903320a0c19c8499065e168c2088b1f12e61d3c58986d103ba027c306810d00c618bc06488010fee2bb40d9875105b912664c4841d15b1121e2438278891309e45d884878266213a21bc5ad0f3d09361cb824d0295106e1cf814a882f) (ReplayFast.packedGroup 6 0x57c52482850c1a007c84e82e10be227bc52582250b3e38ac357892e82db04ec0068a4f0b4616dc30692f7149105ae09d829102bf0b1c48d82c882a30b54529813b04fe07e41398a4f0d42168c0a88a2f21fe0aec18692f1122a055408281ac82a30b5413f8a4f04e61a8492a90fe829b4a5c0a28be3029a26f413f827317be1a841fd8bc702a22de492a8b0a82a302ac13f8bdf0b0e04ec1398a5103be487c148806d21fe16c41868351238e19545ea414da52e294420a800d013905160a284f722d220fa0a2c00d09ee10549604141949e1024523413d8986114a09dd297108504960eb81e31549048e2cc8bc9123216645e4830907420e9a08cc27b172d03ee2b38963007e04fa07cc37121e503b629e835a81cb217c1cd885681c309fc06fc40d0031035e1b48f5881a308c417740c384fe2ecc94b827f182a0b5453640c187ba0b7a054c22504b101fe36b82e515f901ee13f81190b3101ae001814280ab187400191e880a7014c1eb83d5200d014e74e83d31d35013e1c782490b862f2490e4001825e124400087b8809b0ad4158831501bd0106006813d219e159c48c40218b02118a00fc25d14a5000e3028041003e1804152929700aa0134001820902164a341638505064d000e03d86010a6e007c1528055009a014c94b800d0bf2095c154804f0aae062402082fd00060c9c091806b0caa00840a281b5038200c423183910182182c0d48275010221ac2d18383095e01fc3638c710e26253c38780f9147901fe88a8477086e101203dc6010a6e007c02a8053001a17e412b804f0aae010400190ef064e08cc14188eb00f611b408d8493023e0094976803d107501ee37781f722fa111c031c0151075013e300801f054a015402680530082000c006929725ee042c15485f904ae0c9c027865305da23bc119807b050621ac05f80bd07460b0c37781b0809f180494b800d25ee042c2fc825700d606d40e082c3042a0e42026c01f009e0154020832705da014c2ab85e7252e180429b804d25ee052c1cb82a900ba04bc0318189054a000c2fc807b21de21ac2fb404f8bce4a5c300804100aa013497b814b072e007c154805d025e018c029818900fe06fc2fc80a92346013a054c1b5058606fc0e091190a6e180497b818905e602a42208193074502a6300800d037e052c1cb805d025e4a5c239807d08a21284025829e80ff179c94b86010082015402692f702960e5c00f82a900ba04bc031806b00a501ee4b2859d0afe01ec1bd846901c101ee33383a280d714dc2ab813a80c7214443088750566216a027c14b00ba04bc1c581b50586013c26c8f95200e12dc7ab404d872e052c02a80530716010400f8601054a0bf400692970bce0aa402e812f009a29cc4fb8a6107ea2902026c5e7029604bc035802b00c6074c1d984f520da02dc21e86c70d5e018416487050e06030c38a873500f618c4401878700fe013419e8a4480ff2b949308f5280f74b6c521406380f6018c1e4807f1485018e0318a010b12291203fc3c9009a291203dc6a50d3e01ec1fc8a0108f6291203dca77148613441be406b94de0a3c605889f07620d0c3bf87ef00c60f24352869f093e199453b406389a2137c30683f880ab014c0c48041003e18041528003001a4a5c85e827b068e155c138805500c6052c054806b00f601fc17782f700cd01fe04b884e80f7003c29b8601001a0af4237914700da11b4427406ba52e1804006801f00aa09ec85e806302960e5c29b814d05520174097829e80c709ec0208097003e000c13886010a6e4a5c006827b00c64bdc0c48055029a0c5411c90bd07d601fc5d840638c02007c13890bd03120104001800d252e06cc13d90bd062a08e404b81c480ab09ec00790bd00a606240208003001a180494b83a30882015403192ab217a007c001800d0c024a5c1388315030e08e40e2405586c61772029c01f0006003430092970a6e22b41e080d10a8e152402990bd04f60d1c18a83bd239a297c0e1814a80a7007c0068601055214dc0688549115a0a941e088f725160bf494b85e70aa603ec0a5824d072e0e7c5278a5114a611ec5014041803e180429b82a5001a4a5c02088ad0782034494588f70a8e1524891832106361bbc2a983bd239a297c202814a8083180400f82a500060104029807d08820d8c223844d1a32064441e8055001e0542031c8d10295014e020844d088e0d8c3008537088201f489181890716007c00192970306062c35f83990aae02dc13d835700a6147c03182fb0216052c1cb805d06ca04bc035886e80c7180400692970bd60cec0a540538c02003413d8003252e0454202800d252e052c0e4839680830104891801f001a0c8418d81408083062400180412302041433b83b51d9101060f583a32246062400f80030c024a5c2188195031e060c05e808f08a211ac12f85eb103d007e00180330082018c00f912300f602f405f80ed074603d402980d70555014e07a8897095a014c02480e50fe903b605e800d0c0214dc6d8816080f7018c00f8189008200cc001800d0c0214dc076812500f6057c1e080d1040236c42a488e9020a163c378415fa24600cc1d180f509ce249c128875a824b007c8919297024a057c20a897882bf1044092414d8a920dcc0684125803e448c006929714da104c4bd40ed803e448c006830880f7)) (q (ReplayFast.packedGroup 6 0x2e5c04e8be122d201ba04ec9bb252e293c03581eb02ae1334082819b05fa107c048c1eb252e293c1b78bd902c2244c07c850d011e0234180406f97b2132c324806f04f62e5c04882fd034205341b88134812309ec5cb806f01f22f62037d297149e2f64049847f089e2f32035c1df0d9e196419c891d06821e1439287cd156e01bc3c4806b17b20b6c0ed84c11c662f7c23f817b025606ac5e680e3026204bc5bb8601047a10ac22a80bb227211c44dd406b80de0ce432c878903be1b3c48e83410f021fec19884c5179a4c64035406f956e022c00c406b97be02741784049a5da012c024816f029e09fc29a80030bfe1ea4035853504020f0445c90eb0b2901ae29a80330aaa074417c851b11710126024806180060ad2024c04900c201ac29f808725da012c0c092970006112413d85a90d2604cc32b406b810e01ac048839b014a01bc7b940a584a2093c75b4091810e02dc71e8bb90db901be12a83cf1cb1018602492ed00960604070806f00c2000c15a8091013f027c6e183d11c51027e1e783d71b790246001827f00324a5c224827b22fa1a4c04883da80c301bc07080b7013e00b410692c30e760114383806102663e8c1eb8e6e813f0124976804b0302059c04f88df1cc605c47c184491c79027e03780e1016e0f5c00182b51cca0f3c2948e59089245f44a688e3026616ba037c0e1016e01bc2b5856107ae2a4c7cb406f9b7239547348b8b1d390126976929704fe02dc024801904f6000c15a82ad01a601bc2068165012221dc13b80168123159c064406f806607e407e803f111501262a7827300060d4415a80490aba159c84c8ec88093153c13d92ed00920e2403381f900dd01262a7835104f614fc02592ed252e09fc019865d09260124305855f11d60f8a037c36b0a7e0aba02dc09900de058202cc167140e28040ba8a0e80934a5c13f860b0276016c20092df0145001e01d8007022a0ffa023c3c5216e0dcc854851b0a3e0a2422b80990076000c40e4009871602441e084c7013e07e413980e100124bb402c882880130e2c048827f013e07e445680bd00064bdc19a800917b6225c0234009a42e0124004872b221e0ad204fc27f071602442638953146202ac139809f12be0d44764409f90e61cdc1238de48123187471792f7094d020e20580c280b74a5c13f8241002d011e3e784a68057378c7b2802b1ed2170c7a68133073e048c94b814f04f628dc0a681370c5100ae0158dd7013d00ae1c58f651bc60e847af804707a63d9c22484470876020c7b58f63005604bc04885cb018e117421387ab0f4a1c2437a805b080e0db204fc3d71cad01de2e18122805f052c4278f7a80470414837401f8672053200bd297002204ec35090ff0062168c03b80ad114609f400f8023029a0adc51b8aa503aa2da41138147002e0a1437d87710ee61ec43ab82610b920a3497b84671721005e113908300da2e44086802f171e005c04f89ab01fe45941c3854d0591005e1978016805f0cbc05292990eae179200fc0ad114600bc008813b0522117c087831d254608ec0df8691003e1a1a056c031002243fc03b86d10d42168c197802f027619641838589029a28dc5b4921f05224a3c5c88aa507b61834242810d015a2e4c31f84bb20b216f2056d0ff00ee18343d986550842089423287af0e9a4b92017c01102761adc94b84a9005d01de0a68b9880630034960402f8d420cbc87f863d001a04ec01780230062027416a85a30da22da41138307114619245c991310ede16f430692f7172100c65cc8bdf167a06945bc402f946e293c0d28a2e8047284c13e8844803f007c011872b07cd008e94b801f001a22b408380f70cc622040a292fc803f080c008c3c10276096c018801f00ee21040088023015a00bc35e86c4802304ec1e0801f00ee096c018884100220a44036882b005d02b612d803102760f0400f8077108208fc011826f005e071c4444077822e38b407784930d7a08fc137401f84b600c400f92971081008e09d825b003e004406e90ff25ee0f04001823f055a0ad402884450a4e14d429c854f004600ec35b86a2805f04ec12d801f00ee00ba03cc14112e101de12d8011078214e447b89a5088900be09d8003023649ec97b881c803f04ec00880dd24f64bdc009801f0d7a1ac435c88dd0b660b341648527037e06dc13492b1000614e401182a321a621ec8558460804743fc09d82b70c6e092c4a48865005e008c431821d24721d0a00fc13b04e602b4009800b02364bdc0068521003e06dc16688fd0d5e1adc26d80770a7203ac132401f827603742da800b0236148403980ad25ee13940a8813b0592007c03c8003056a057c230883082bf1b7c17584f8803f0a1403c82a3239243fc00691550f2a087c04382d90266007a0a8c2c505c614dc15882ad020a455419340dd8236045c71681f50d7a037400584e50a41037671686bd022e124c45a83c1047d00c60a8813b09da0034139929700620374538840280470bf40118844806313b409d827303fa4bdc0af8291004600c40e782c9084a1af400681450aa6088a0afc4ed001a0514538822282a32cc40a6d297028b0514420815105aa053413f930a82a30514314814510820536209883e828b0ca409d8145252e053416a86d514a605444b8816b145e0c0c32084b30efa1db40b68a1525ee) (ReplayFast.packedGroup 6 0x1d7a066c00101990376003859a81b3001c47b40d78002249a04dc0010135034e0008918819f000444940c980020ea2063c0071055031600087588187000443c40c180020c2205fc0010fe502f600382e2816f001c0ad40af80020bfa056c0070ba502ae0038618814f000453840a3800225b204cc0011a15025e00091aa812b000404a40938002025a047c00105050236000897a810700044b540818002263a03ec001131901ee003852480eb00044ce40698002264a031c00112fd016e00089aa80b300044c84053800226d2025c0011371012600089bc808f00044bc403d800225a2019c001130900be00089e0804b00044cf401d800225ba007c00113bd00260008976800f003c000d29704fe000413d800702c2256c97e8ee7015600240f59181011e0234139808122ee0074208840d0b162ce43a58b7503ce0c7c08a923317ba22c4186831b1fd10076000800704f600a400e80250106052a012c01d000e00a4000816100124604046808f04fe09ec94b84230e8a052a00ec27f252e00040038029081629b40b08009230202340478ee70126120c60281530c360dfc938400984fe000413d800725fa256c94b801d005200242058093159a29b4185808b090630141029233180e305c2148354803b4a5c13d800114de09fc00392fd12b61044206858b12ba09cc0348b38801309fc000827b000e4a5c014801d004a052c3a28dd700110096976814b04fe4a5c00080070052102c13d80c3091e1d1200ec27f0002001c4ad802908162b34045827b25fa0c2c0b09297170e007497682731686019c1138e751cee030c02c8744803b001c000827f1dce0584196827f000209ec00392fd12b600a42058acd06164a5c00e881500b600f40048745009d0076003827b00024a5c13f8dd700121d144574007804a00740178033000e0d5c8b292c701e2157c33683ad013200ec13d86ed253a2052003c03306e60e842af8003006602ac012827312be02fc0178567003a053c13d8001008e0854024800700ea23ac14a82428093115442c8830808f00943e78457003a053c14085f710560f92019c025005e1f3c2b3801d029e09ec000836b00660e8414085f7105642dc001849c806709fc13d80010ace0dac94b869b004a053c1d1814b008e11f2017c567004a007413d800104fe0234017803301d20dac0a58049095a054a024c001252e09fc34d848b090a15049674033804a157c00e835711b62352017c02503d602f400e83a1000600bc1bb80cf112d00be1398567004a053c13d8001055e0dac45485f7032a0d4406c40258ace007401292ed029e014c1d7802f262200cc12b402f803a0094053814f00a60dd41d7800b04e64bb4000929706c202b429280330f8a0d44017403384f600049398214804b0124139814f0ace014c05591772302012c976827b00024a5c23a802f042a0b2c01991270066159c0a78053230209cc0559177000209ec94b801d08ea00bc10a822905262594012405384e609ec000836b04360aba019c2a300660074036882a8067053c13d8001252e09fc2b3818d00a500760a7827b252e007410580330ace018c19f92ed058e042c029d3110892014a031c00309e1016613d848f064e2054060404fa3aa052a023c44d088e0174097842907a6384a00ac5a5072a09e2000c137000209ec0018015008e4bb44a582cc808f4bdc13d800303f2011c0388009002e448c0314047808e00f489180af0131011e0048017222a45f405786b1098a011c0cb4015a52e09fc30583fb081a028c09d92df086a01c406340018002000c17e803304f604dc8b481f9252e052c8918393002a157c2ab82b502ba20aa000c04f0002000c97b827b22d245f488a9123098a1abc1648059007a00ec4664059a22a1abc16681bf03f20054356800300f64bdc05b88b70ec202bc43d82bd01b221c40b24001809e04dc0fc9297000200f403e9123123e0562000c27b000601ec0a1804f010204dc8b484ed252e09fc064845b0662052c88a912304e61ab406b8001018a016426e848d07be034c0f940d786a217da000c2c101b20e7c000805d01a71cac40d40c98006013c063c1f9252e45f489184c502b200ec46682b0818b02dc09c80d6809f220405392df026e45f402784c5076a1f1205dc0030af902b61b982be813b003c289851b070e231a014c00d005102460568e21013a0242056c09d1c32170c1dd90a31c39027604e80ad1c42012403b40ad813a0f5c6dd409d800601c2048c3cf1c3101ae3fc81f1018900c60f2812522462e52014c0c7015a00a40188b9700d62adc5ec86d901762f4a035c03117b200a45e98161161201ac0aa8b7711b246c459d406b806207ac1b78913011a00a40b0835701ea01ac35382fd012101ae018809d17c202b494b8a4f018e2e5c03581eb12260614048830d1611031e13d80ad8062246204ec09d1376135c55b803117b200a45e98b090116052408c409d813a00c605680308177068c00c40ada17a2e5c8918ab700522f4c037c4bb03b205d4267830f079605a2014c0ad005200c65e48be080534a5c0568331179a131403780bb218e00a40b98b968053293c5ef84850d92043419c82d50062069c01440bba52e293c05d806b172d02ee85e80ac80632f7c3648a4f172e00c4989834f0f0102b6037809d88262f62037c9bb04f6))) (q (q (ReplayFast.packedGroup 6 0x16a429d80870a7e001c131808280530c8c001809b0dc2034c34686470c8a03aa013d2970039009607c8025217a01d420a810b004b104c2088024800f00bc0608029006604fc01f8907006200bc06a83a101e2051c1f983ef01c2001c35886b9075a009c22480d707b20912019c03101260074014802f074203540194031800600c401c8321056900e6014802f0742038489f80d5003a00ce06b80c101e21222018c029074203e48db80c1005f448c0178029074242f407c91b70ace000c5e480d5012600c4224813f056a19840404031a17a148c996817f01fa053c0a5402f805e105400c402f80520e8485e80f9236e01a41fd80188053034c001819d056a0ac485e802f001b0084006802919ba051a017d0bd00420552000c5670aba4bdc13b88ab00aa071c08f8295000202b2014c38b004203e41f880a680470514010c00b01f1007e32f810c803704ec00e401381f2002c05f80210141002e0118015008e000c005801180d6213c3168bb08017000c00a8023003e0044023800b0546004c00d80290c5a02cc1ce8eb9208a094c7ba402980160404008802304e2007c00a862b07820a8c009801b008e0ae401480310146015c00e4029808e01b200dc04701c9004e00a862b078209c400885390202036407f807a8017007c00a862b0782000c0a0801105620b9c11f800b0026006c15092f712c6129a011c01f002a18ac1e0800300460de40be8c528047375c4768011004609bc0e081b901d9008e476801f002209ac1ad8ce70072014200fc015008e000c00f85a90a7e18b4032401f8022008c023886d073e2192008c271002210540144011803e005431580110052016c017804b17920324186833d0efe1e0c3a687e701ee168402988ed224608944728032805f13b4069401f81d22f240694015809a00bc05d80410aba000c3728bc901f200ec00f8047218e0c9c039805106b601c400a407381a208cc055406d871a379a026c099003d003e2c6800e808301b4026804101c2007c023882880db000c01786e7101220bc026801f04e20d4407a404d833a010601d8345005e1b9c020800305620b9c13386030bd206ba020c041005e007c001807101f642f4023812d022d0106001802f00760d141588041009a4bdc13b8295092a071c01790bd003e04d41f985ad015901360268454808300ec158802f062a1b9c0df80db04ee20bc1c24001800204d201dc06d005e000c02082b5105e03e401d8073012901b600f8047010e0e7c2d44049808e029404182551ee500c697b8051242e004c63c806c8057011c0158e9f04a6404a017c01f0062103c0174031881a007e06990bd01a62f24074802901120bf403c8049173200c40a684090efe2f1c00f807701721d34054814680f3022c37280bb000603e45e48047218e4a5c04e821109720b3c03888ed025a01e2045c55d0aaa1b9400180f91792431c04e8107016e02c419340898006034c5e480e9008e0ad40448f691fd202447cf9025008a497c810408981f2034c5e480c907b60c343598b9920d6040c07980b10159020e05a8e9e8103122400e406f8642024a031c13f0039011e047809a807b162409140238046018200ec009003a00f42098120807b007400c8bc9010216340048089217a03e40a480cd046a0c343bf874d07fa0964094822511d9007620a8009811a011c5e48063217a020c004815b007a01bc00e4083810605645e4815300c6056c01e80932466022c09e415b811a448c0234159811a011e208804682af178434641558052105402c414791da03e209dc14705aa04ea0a9c0630b120232074c0c90b1200a205fc0e9017d054612d80f880f7106c03b400d801a01ea074c00d01d10086006802080f3003403c4123801a048a08bc00d022d053e00683e88033003400c414d801a10b20a4c00d085d0436006810c828f003426e40ff801a03fa07ec00d01f9033e00680ce828b00344ad4141801a080206bc00d01ad034e00680d281930034064413b801a253a060c00d018104e600687ec826f00342754099801a026209ac00d146104be0068c0682570034377408d801a0232094c00d14b504960068acc82430034536402f801a00ba012c00d0049042e0068b4281bf003460a40cd801a2902057c00d15a502060068a748073048401c407d819a02bc03e8303010102d60528e588167371471f82531be1029e20783f700d101ee00c80df145901de03d8e0d00ee38541df856b0216383a03dc07b1c2a06f4059923280f70d741e78e0c804302d41f88bc1014e00842af807b053a036208cc39d09f9044e2fe86db0b220464168408f8006023a03fc5b900fd00c60f18030821f0c8498040f78da216ea07ac44306b5023e2e1838f217a023c2638839105e043c2bb888308c5037685e809a81ab0e3c04dd2330a6a170c92980770312165c94480dd0aea034c0608567013603d4089918d0cfe0352074c0e905aa1a6a04ec0f7052d00ae0158f5c807312043e740379136104c0624035806e00e401a40018002027203bc00100ed008e000802280f3000403c41238002145a08dc001078d044e0008128800f001c0894119800e125a08bc001045d045600088fe821f001c0bc410d800205da085c001037503fe00083aa81fb000418b40f98002080a07ac00106a503be00085aa81d7001c12b40e18002) (ReplayFast.packedGroup 5 0xac005800d006a098c00440138032004c01b80198ace005e0118bc90082008400c801700ee03bc1e0822d0b0e00b200bc04102a2005c07f800707820d6c97b852b242e009414891088083008c5e48041000e013c0478137005901060118021000e01540208876808700ec1e7802c804b014401240018002139a020c0011bc900fe0008f50807700047a740398002395201ac0011ee500ce0008f70805b00047ac402b80023cc2014c0011e59007e0008f5a801b00046f7400b80023e02004cf850003000c0048001055a04541584009808e001c04f804700060034070802d000e050c109873b0f22002c0038009005a050c10987390ed600047fa8fd31f4240fc00f90448013000c00487c1001a00041568115000e00b457287390ed600aa004c007005a2b9439c876b0e761e4400680090006094c070800b005100261c5800d0032161c080800880570f5c014c0011d7239b474a8e8b1d66007e316813305ad003600080030561002e2f98df309f900260698bc901dd0006003800300020024006800b07160ad408287c1012600aa000c009000642e4000800d04e2000c0048285007211e44ba820f0e721f7c00f803501aa157c019829901d616cc0144033801222e42e38325050e00ca00fc479029601dc1c587a7045604241ce8145023a3fd45e4801e80730004006827100060024089882f0ace00ec01c88770d660c9201dc299005202b201cc0030012044c000800d04e222e410c803900fa1064448403980321e9c061841d11310006004800321724bdc1488295001a09c40048003056a038c0008039007603542ab855f0286116401f8105020e0c1426488b6807f0ad404880c7119207cc02181fe80772c2c57a8a0305162c0a01cc38b07820d6c90b910900a1000600c80010ace01544ac4035803201fc02c8adf15ea2c2c5018337234a476a006c00d054e002407c80e101ba085c0a182130e761e4401a85a900ca021c6f9802b809200aa01ad0cf01ad00ce7fa88071fed007687684c925ad0036030800985460a9400480630f8200cc03b8e2702623742004c00900de0e2c0064009808e002404f81190f81002609f800900660072004c0350286084c39d8717027e01dc6de8dd11c4e04c40738008806743045a3402f803210540624029846623ca008c09b02c6021406980290126004413880270912033c060831100ce0c5401940118136001c001855f0ace0e2c07c802f0256004419380d1046602f44949297014100ce753809102663a4a018c271004900460a38010805300c401480f9018223b41f8831d21d1004604d8011012d00c600180850136058c049802f80ca)) (q (ReplayFast.packedGroup 3 0x1f8409785ba802b001404d800d01be2b3c60c83210b12002429f40138c56159c00a400b8136001c01983cf0015003600283230dc2007418c8156800b4a5c00b838b01aa001403b814b000e000c0a1803b0052007c6f980450f26496c384871f00ba02e40708038800b003400b800501aa2f2400c80070006006c004400d802e03540038043003200ba002c017002601dc04d838b02a200b400680030052052c003801f0a5e011401d81cb1be6496c3c587930f1e004439f87090fbe001410e822100be0174281861321220c4c40581110b120414092400d8026006400b838b02a200a40a58f7b08b6032c27d803e8013) (ReplayFast.packedGroup 2 0x290bd000a026c01880070006003406b800b002600240008027024e004401e811a8003026c004800d0002003a004c0090059004600280110916107408780ae800300140088001252e043c4fa4001800a004404d800d000203842438225002a04e400b810f0249005e2d190cb0ea2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26399 : (runProg 6 (evenMask 217) (s26399,get4 s26399 0) p26399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R Z7674 u92 92),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4941 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z2036 40),Z5855,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6791 u68 68),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z247,Z4138,Z247,Z247⟩,⟨(R u88 Z1228 88),(R Z5080 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2250,Z6070,Z2250,Z2250⟩,⟨Z3219,Z6942,Z3219,Z3219⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4510,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1503,(R Z5374 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2512 49),(R Z6262 u83 83),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3351,(R Z7110 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z704,(R Z4752 u86 86),Z704,Z704⟩,⟨Z1812,Z5696,Z1812,Z1812⟩,⟨(R u113 Z2745 113),Z6623,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,(R (R Z7285 u82 82) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7725 u108 108),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z4983,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,Z5915,Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z6837 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4188,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1287,Z5136,Z1287,Z1287⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,⟨(R u63 Z3239 63),Z6983,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4576,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1538 90),(R Z5414 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2537 113),Z6426,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7151,Z3451,Z3451⟩⟩,⟨⟨Z723,Z4827,Z723,Z723⟩,⟨(R u116 Z1847 116),Z5728,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2814 63),(R Z6686 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3690,(R Z7360 u83 83),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4028,(R Z7762 u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨Z1075,Z5009,Z1075,Z1075⟩,⟨(R u106 Z2170 106),(R Z5990 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),(R Z6884 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4326,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1364,Z5178,Z1364,Z1364⟩,⟨Z2364,Z6167,Z2364,Z2364⟩,⟨(R u127 Z3259 127),Z7007,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4686,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R Z1630 u24 24),Z5497,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),(R Z6514 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3500,(R Z7201 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z748 79),Z4877,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5763,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u116 Z2896 116),(R (R Z6726 u68 68) u108 108),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3739,Z7488,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4078,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1151 u24 24),Z5044,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2197,(R Z6023 u68 68),Z2197,Z2197⟩,⟨Z3196,(R Z6913 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z455,Z4454,Z455,Z455⟩,⟨Z1469,(R Z5348 u86 86),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7043 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4726,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1752 106),Z5643,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2690 116),Z6562,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3561,(R Z7240 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z765 15),Z4901,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z1978 40),Z5787,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2956 113),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3826,(R Z7635 u92 92),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R Z7684 u92 92),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4948 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2040 40),Z5859,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3018,(R Z6816 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u38 Z263 38),Z4148,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1256 u26 26),(R Z5085 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2260,(R Z6082 u108 108),Z2260,Z2260⟩,⟨Z3223,Z6960,Z3223,Z3223⟩⟩,⟨⟨Z512,Z4536,Z512,Z512⟩,⟨Z1510,(R Z5379 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z6286 u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R Z7116 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z710,(R Z4784 u86 86),Z710,Z710⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨Z2768,(R Z6655 u108 108),Z2768,Z2768⟩,⟨Z3620,(R (R Z7295 u83 83) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3978,Z7735,(R u1 Z36 1)⟩,⟨Z1027,Z4988,Z1027,Z1027⟩,⟨(R Z2108 u42 42),(R Z5957 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,(R Z6846 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),(R Z4270 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1333 90),Z5144,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2344,Z6131,Z2344,Z2344⟩,⟨(R u63 Z3244 63),Z6990,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z567,Z4588,Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5432,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6456 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z7172,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),Z4848,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z5739,Z1897,Z1897⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3704,(R Z7423 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4038,(R Z7789 u108 108),(R u1 Z100 1)⟩,⟨Z1084,Z5015,Z1084,Z1084⟩,⟨(R u106 Z2180 106),(R Z5996 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3153 127),(R Z6896 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4346,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5184,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2378,(R Z6174 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3265 63),Z7014,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4696,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1652 88),Z5587,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6539,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3524,(R Z7221 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z752 79),Z4881,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1933 38),Z5774,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2917 49),(R Z6733 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3759,(R Z7570 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4098,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z5048,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2229,Z6030,Z2229,Z2229⟩,⟨Z3201,(R (R Z6920 u83 83) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4462,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1479,(R Z5352 u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6226 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7051 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z682,Z4733,Z682,Z682⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z6568,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3579,(R Z7246 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z785 79),Z4908,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2016,Z5825,Z2016,Z2016⟩,⟨(R Z2987 u26 26),(R (R Z6756 u68 68) u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3830,(R Z7641 u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R Z7692 u108 108),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z4953,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5865,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z3035 63),(R (R (R Z6824 u68 68) u92 92) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4170,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1262 90),Z5094,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2264 u42 42),Z6094,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3227,Z6970,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z531 15),Z4544,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1520,(R Z5394 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2529 113),Z6299,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R Z7123 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z4789 u86 86),Z715,Z715⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨Z2781,Z6667,Z2781,Z2781⟩,⟨Z3639,(R (R Z7332 u83 83) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,Z7742,(R u1 Z40 1)⟩,⟨Z1063,Z4998,Z1063,Z1063⟩,⟨(R u106 Z2115 106),(R (R Z5962 u68 68) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3093 u52 52),(R Z6855 u68 68),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4298 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5151,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u38 Z2350 38),Z6140,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3250 127),Z6995,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z581,Z4638,Z581,Z581⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5454,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6472 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R (R Z7186 u82 82) u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z738 15),Z4857,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1917,Z5745,Z1917,Z1917⟩,⟨(R u127 Z2849 127),Z6711,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7439 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,Z7813,(R u65 Z127 65)⟩,⟨Z1094,Z5019,Z1094,Z1094⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6008 u68 68),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3164 127),(R Z6902 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,Z5189,Z1401,Z1401⟩,⟨(R u106 Z2386 106),(R (R Z6188 u82 82) u92 92),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3269 63),(R Z7029 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4710,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5603,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6547,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3536,(R (R Z7229 u82 82) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z757 79),Z4892,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5779,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u49 Z2932 49),(R Z6738 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,Z7591,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4108,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5053,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2236 u108 108),Z6042,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,(R Z6930 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u106 Z489 106),Z4476,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1491,(R Z5361 u86 86),Z1491,Z1491⟩,⟨Z2477,(R Z6234 u83 83),Z2477,Z2477⟩,⟨Z3317,(R Z7070 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z691,Z4741,Z691,Z691⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨(R u113 Z2727 113),(R Z6584 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R (R Z7252 u82 82) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z789 79),Z4915,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2027 u104 104),Z5830,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,(R (R Z6763 u68 68) u82 82),Z2992,Z2992⟩,⟨Z3848,(R (R Z7647 u92 92) u108 108),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7700 u108 108),(R u65 Z27 65)⟩,⟨Z935,Z4962,Z935,Z935⟩,⟨(R u40 Z2048 40),Z5871,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3049 127),(R Z6829 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4178,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),Z5127,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6099,Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R (R Z6977 u92 92) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4552,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1530,(R Z5408 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2533 113),(R Z6402 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7131,Z3420,Z3420⟩⟩,⟨⟨Z719,(R Z4797 u86 86),Z719,Z719⟩,⟨(R u40 Z1829 40),Z5715,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6674 u108 108),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3647,(R Z7343 u83 83),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,Z7757,(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),Z5004,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,(R Z5980 u68 68),Z2135,Z2135⟩,⟨(R u116 Z3108 116),(R (R Z6876 u68 68) u108 108),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4308 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1343,Z5155,Z1343,Z1343⟩,⟨(R u38 Z2357 38),Z6154,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3254 127),Z7000,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4678,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6478 u92 92),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3493,(R Z7193 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),Z4864,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5750,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R (R Z6719 u68 68) u92 92),Z2859,Z2859⟩,⟨Z3732,Z7451,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4064,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1100 u24 24),Z5032,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6012 u68 68) u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3177,(R Z6907 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z5323 u86 86),Z1447,Z1447⟩,⟨(R Z2398 u102 102),(R Z6196 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),(R Z7038 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4718,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5613,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6552 u108 108),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3542,(R (R Z7236 u82 82) u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z761 15),Z4896,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1941 38),Z5783,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2947 113),(R Z6746 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3773,Z7599,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4118,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),(R Z5073 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨Z3214,Z6936,Z3214,Z3214⟩⟩,⟨⟨(R u90 Z497 90),Z4500,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1497,(R Z5369 u86 86),Z1497,Z1497⟩,⟨(R Z2504 u104 104),(R (R Z6248 u83 83) u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,Z7097,Z3325,Z3325⟩⟩,⟨⟨Z695,Z4747,Z695,Z695⟩,⟨Z1799,Z5670,Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R Z6610 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3602,(R Z7259 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z793 79),Z4919,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5834,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6782 u68 68),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,⟨Z3859,(R (R Z7655 u92 92) u108 108),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R (R Z7678 u92 92) u108 108),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4942 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2037 40),Z5856,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3008 106),(R Z6792 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u38 Z256 38),Z4140,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5082 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2251,Z6072,Z2251,Z2251⟩,⟨Z3220,Z6944,Z3220,Z3220⟩⟩,⟨⟨(R u90 Z502 90),Z4522,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1504,(R Z5376 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6270 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z7112 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4757,Z705,Z705⟩,⟨Z1813,Z5697,Z1813,Z1813⟩,⟨Z2750,Z6624,Z2750,Z2750⟩,⟨Z3617,(R Z7288 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3895,Z7728,(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z4985,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2104 u42 42),Z5947,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6838 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4254 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1320 90),Z5137,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2338,(R Z6122 u92 92),Z2338,Z2338⟩,⟨(R u63 Z3240 63),Z6984,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4578,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1539 90),(R Z5415 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2538 113),(R Z6430 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7163 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),Z4834,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5729,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z6687 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R (R Z7390 u83 83) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z7764,Z88⟩,⟨Z1081,Z5010,Z1081,Z1081⟩,⟨(R u106 Z2171 106),(R Z5991 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3140 63),Z6886,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4330,Z406,Z406⟩,⟨Z1366,Z5179,Z1366,Z1366⟩,⟨(R u38 Z2368 38),Z6168,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3261 127),Z7010,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4688,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R Z1631 u24 24),Z5503,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z6518,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7217 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),Z4878,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1929 38),Z5764,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6729 u68 68),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3741,(R Z7567 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4080,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1153 u24 24),Z5045,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2198,(R Z6026 u68 68),Z2198,Z2198⟩,⟨Z3198,(R Z6915 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z459,Z4456,Z459,Z459⟩,⟨Z1470,(R Z5349 u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6214 u82 82) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7044 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z671,Z4728,Z671,Z671⟩,⟨(R u106 Z1753 106),Z5647,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6563,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3572,(R Z7242 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z766 15),Z4902,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,Z5788,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3827,(R Z7637 u92 92),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,Z7688,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4949 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5860,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u63 Z3023 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u38 Z267 38),Z4150,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1257 u26 26),(R Z5086 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2261,(R Z6083 u108 108),Z2261,Z2261⟩,⟨Z3224,Z6961,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z518 15),Z4538,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1514,(R Z5380 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2526 113),(R Z6290 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7117 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z711,(R Z4786 u86 86),Z711,Z711⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨(R u38 Z2769 38),Z6659,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3632,(R Z7296 u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3986 u86 86),(R Z7736 u108 108),(R u1 Z37 1)⟩,⟨Z1038,Z4989,Z1038,Z1038⟩,⟨(R u106 Z2110 106),(R Z5958 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3071,(R Z6848 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z335 79),(R Z4274 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5145,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨(R u63 Z3247 63),Z6991,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z577,Z4628,Z577,Z577⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5438,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6459 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,(R (R Z7173 u82 82) u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z732 15),Z4849,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,Z5741,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6696,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,(R (R Z7429 u92 92) u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4044,Z7792,(R u1 Z101 1)⟩,⟨Z1085,Z5016,Z1085,Z1085⟩,⟨(R u106 Z2181 106),(R Z6000 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3154 127),Z6899,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4354,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1390 u92 92),Z5186,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2380 106),(R Z6182 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3266 63),(R Z7022 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4698,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1655 u92 92),Z5596,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2632 113),Z6540,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,(R Z7226 u82 82),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z753 79),Z4889,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1934 38),Z5775,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2920 49),(R Z6735 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3760,(R Z7574 u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1165 88),Z5050,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2230,Z6031,Z2230,Z2230⟩,⟨Z3202,(R Z6921 u83 83),Z3202,Z3202⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4464,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1480,(R Z5353 u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6230 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7052 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z688,(R Z4735 u86 86),Z688,Z688⟩,⟨Z1785,Z5658,Z1785,Z1785⟩,⟨Z2700,Z6572,Z2700,Z2700⟩,⟨Z3585,(R Z7247 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z786 79),Z4909,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2019,Z5826,Z2019,Z2019⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z6759 u68 68) u82 82) u108 108),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3832,(R Z7642 u92 92),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,Z7695,(R u65 Z24 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4955,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5866,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z3036 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4172,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1264 90),Z5098,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨Z3228,(R Z6971 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z539 79),Z4546,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1525 u26 26),(R Z5404 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2530 113),(R Z6303 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,Z7124,Z3413,Z3413⟩⟩,⟨⟨Z716,(R Z4791 u86 86),Z716,Z716⟩,⟨(R u40 Z1823 40),Z5712,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2800 u102 102),Z6670,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3641,(R (R (R Z7338 u83 83) u92 92) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4000,(R Z7743 u108 108),(R u1 Z41 1)⟩,⟨Z1064,Z4999,Z1064,Z1064⟩,⟨(R u106 Z2116 106),(R (R Z5964 u68 68) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3094,(R (R Z6858 u68 68) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z344 79),(R Z4300 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5152,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2351,Z6147,Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z6996 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z585,Z4644,Z585,Z585⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5460,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6474 u92 92) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R (R Z7190 u82 82) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),Z4858,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5747,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6713 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3725,Z7440,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R Z7835 u108 108),(R u65 Z129 65)⟩,⟨Z1095,Z5020,Z1095,Z1095⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6009 u68 68) u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3165 127),(R Z6904 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5190,Z1404,Z1404⟩,⟨(R u106 Z2387 106),(R Z6190 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3270 63),(R Z7030 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4712,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2681 116),Z6548,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3538,(R (R Z7232 u82 82) u92 92),Z3538,Z3538⟩⟩,⟨⟨Z758,Z4893,Z758,Z758⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5780,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u113 Z2940 113),(R Z6739 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,Z7595,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4110,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5054,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2237 u108 108),Z6043,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,Z6933,Z3211,Z3211⟩⟩,⟨⟨(R u90 Z491 90),Z4492,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1494,(R Z5362 u86 86),Z1494,Z1494⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6235 u83 83),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3318,Z7080,Z3318,Z3318⟩⟩,⟨⟨Z692,Z4743,Z692,Z692⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨(R u113 Z2731 113),Z6588,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3594,(R Z7255 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z790 79),Z4916,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2028 u104 104),Z5831,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2994 106),(R (R Z6778 u68 68) u83 83),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3849,(R Z7648 u92 92),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,Z7706,(R u65 Z28 65)⟩,⟨Z936,Z4963,Z936,Z936⟩,⟨(R u40 Z2049 40),Z5872,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3050 127),(R Z6830 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4182,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1271 90),Z5128,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2319,(R Z6102 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6978 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4560,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1532 90),(R Z5409 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),(R Z6404 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z7132 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z720,(R Z4798 u86 86),Z720,Z720⟩,⟨(R u40 Z1831 40),Z5716,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6676 u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3649,(R Z7344 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,Z7758,(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),Z5006,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2167 106),(R (R Z5982 u68 68) u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6877 u68 68) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4310 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1344,Z5156,Z1344,Z1344⟩,⟨Z2358,Z6156,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z7001,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4680,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1627 u24 24),Z5470,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),(R Z6492 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3495,(R (R Z7197 u82 82) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),Z4865,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5751,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6720 u68 68),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3733,Z7459,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,Z4070,Z163,Z163⟩,⟨Z1129,Z5033,Z1129,Z1129⟩,⟨Z2189,(R Z6014 u68 68),Z2189,Z2189⟩,⟨Z3184,(R Z6908 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z449 65),Z4428,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z5340 u86 86),Z1452,Z1452⟩,⟨Z2401,(R Z6198 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z7040 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4720,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5615,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2687 116),Z6554,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3553,(R (R Z7237 u82 82) u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),Z4898,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1942 38),Z5784,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2952 113),(R Z6747 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3774,Z7604,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5075 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨Z3215,Z6937,Z3215,Z3215⟩⟩,⟨⟨(R u106 Z498 106),Z4502,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1499,(R Z5370 u86 86),Z1499,Z1499⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6250 u83 83),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3327,(R Z7107 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z696,Z4748,Z696,Z696⟩,⟨Z1800,Z5671,Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R Z6612 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R (R Z7260 u82 82) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z794 79),Z4920,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5835,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3002,(R Z6783 u68 68),Z3002,Z3002⟩,⟨Z3860,(R Z7656 u92 92),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R (R Z7680 u92 92) u108 108),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4946 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2038 40),Z5857,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6807 u68 68),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z261,Z4142,Z261,Z261⟩,⟨Z1235,(R Z5083 u86 86),Z1235,Z1235⟩,⟨Z2252,Z6078,Z2252,Z2252⟩,⟨Z3221,Z6945,Z3221,Z3221⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4524,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1508,(R Z5377 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R (R Z6274 u83 83) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,(R (R Z7113 u92 92) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z706,Z4758,Z706,Z706⟩,⟨Z1814,Z5698,Z1814,Z1814⟩,⟨Z2753,Z6627,Z2753,Z2753⟩,⟨Z3618,(R Z7292 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3971,Z7732,(R u65 Z34 65)⟩,⟨Z1023,Z4986,Z1023,Z1023⟩,⟨(R Z2105 u42 42),(R Z5954 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6839 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4262 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1321 90),Z5138,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2342,(R Z6124 u92 92),Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z6986,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z562,Z4580,Z562,Z562⟩,⟨(R u90 Z1545 90),(R Z5416 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2540 113),Z6434,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7165 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),Z4836,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨(R u63 Z2824 63),(R Z6688 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3699,(R Z7411 u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,Z7768,(R u1 Z91 1)⟩,⟨Z1082,Z5011,Z1082,Z1082⟩,⟨(R u106 Z2172 106),(R Z5992 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3151 127),(R Z6889 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4332,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,Z5181,Z1383,Z1383⟩,⟨(R u106 Z2375 106),(R (R Z6170 u82 82) u83 83),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3263 127),(R Z7011 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨(R u88 Z1646 88),Z5504,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6519,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3517,(R Z7218 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),Z4879,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1930 38),Z5765,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6730 u68 68),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3756,(R Z7568 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,Z4084,Z194,Z194⟩,⟨(R Z1154 u24 24),Z5046,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2212,(R Z6027 u68 68),Z2212,Z2212⟩,⟨Z3199,(R Z6916 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z481 u42 42),Z4458,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1471,(R Z5350 u86 86),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6216 u82 82) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7047 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z676,Z4730,Z676,Z676⟩,⟨(R u106 Z1758 106),Z5648,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 (R u84 Z2692 84) 116),Z6566,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3575,(R (R Z7243 u82 82) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z767 15),Z4903,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,Z5823,Z1990,Z1990⟩,⟨Z2961,(R (R Z6754 u68 68) u82 82),Z2961,Z2961⟩,⟨Z3828,(R (R Z7638 u92 92) u108 108),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7689,(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4950 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5863,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u63 Z3024 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z275,Z4152,Z275,Z275⟩,⟨(R Z1259 u26 26),(R Z5087 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2262,Z6086,Z2262,Z2262⟩,⟨Z3225,Z6962,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z519 15),Z4540,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1515,(R Z5381 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2527 113),(R Z6292 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7118,Z3395,Z3395⟩⟩,⟨⟨Z712,(R Z4787 u86 86),Z712,Z712⟩,⟨(R u40 Z1819 40),Z5707,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u38 Z2773 38),Z6660,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3633,(R Z7305 u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3990,Z7739,(R u1 Z38 1)⟩,⟨Z1046,Z4991,Z1046,Z1046⟩,⟨(R u106 Z2112 106),(R Z5959 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3087,(R (R Z6851 u68 68) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z340 79),(R Z4276 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5146,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2347,Z6136,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z6992,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,Z4634,Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5439,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6460 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z734 15),Z4851,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,Z5742,Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6699,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R Z7432 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,Z7806,(R u1 Z104 1)⟩,⟨Z1086,Z5017,Z1086,Z1086⟩,⟨(R u106 Z2182 106),(R Z6006 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3162 127),Z6900,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4356,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5187,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u106 Z2381 106),(R Z6184 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3267 63),Z7025,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4706,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5598,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6545,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R (R Z7227 u82 82) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z754 79),Z4890,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5776,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u49 Z2921 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3762,Z7588,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4104,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,Z5051,Z1171,Z1171⟩,⟨Z2231,(R Z6034 u82 82),Z2231,Z2231⟩,⟨Z3203,(R Z6922 u83 83),Z3203,Z3203⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4466,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1481,(R Z5359 u86 86),Z1481,Z1481⟩,⟨Z2454,(R Z6231 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3300 127),(R Z7057 u83 83),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z689,Z4738,Z689,Z689⟩,⟨Z1787,Z5659,Z1787,Z1787⟩,⟨(R u49 Z2707 49),Z6579,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R Z7248 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z787 79),Z4910,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2024 u104 104),Z5828,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6760 u68 68) u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3842,(R Z7643 u92 92),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,Z7697,(R u65 Z25 65)⟩,⟨(R Z889 u26 26),Z4956,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5869,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u63 Z3037 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4174,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),Z5116,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,Z6096,Z2300,Z2300⟩,⟨Z3229,(R Z6972 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z543 79),Z4548,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1527 90),(R Z5405 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2531 113),Z6310,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7126,Z3417,Z3417⟩⟩,⟨⟨Z717,(R Z4795 u86 86),Z717,Z717⟩,⟨(R u40 Z1825 40),Z5713,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2801 u86 86),Z6671,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3642,(R (R Z7339 u83 83) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,Z7744,(R u1 Z43 1)⟩,⟨Z1065,Z5001,Z1065,Z1065⟩,⟨(R u106 Z2119 106),(R (R Z5966 u68 68) u83 83),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3096 u52 52),(R Z6862 u68 68),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4302 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5153,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2352,(R Z6150 u108 108),Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6997,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z588,Z4648,Z588,Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5462,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6475 u92 92) u108 108),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3489,(R Z7191 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),Z4860,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z5748,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z6714 u68 68) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3726,Z7442,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4058 u86 86),(R Z7844 u108 108),(R (R Z139 u68 68) u83 83)⟩,⟨Z1096,Z5030,Z1096,Z1096⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6010 u68 68) u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨Z2390,(R Z6194 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3271 63),Z7032,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4714,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5605,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6550 u108 108),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3539,(R (R (R Z7233 u82 82) u92 92) u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z759 15),Z4894,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5781,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u113 Z2943 113),(R Z6740 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3769,Z7596,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4114,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5055,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2238 u108 108),Z6050,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3212,(R Z6934 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u106 Z492 106),Z4494,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1495,(R Z5363 u86 86),Z1495,Z1495⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6242 u83 83),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3320,Z7081,Z3320,Z3320⟩⟩,⟨⟨Z693,Z4745,Z693,Z693⟩,⟨Z1797,Z5668,Z1797,Z1797⟩,⟨(R u113 Z2732 113),Z6599,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,(R Z7256 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z791 79),Z4917,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2029,Z5832,Z2029,Z2029⟩,⟨(R u90 Z2995 90),(R Z6780 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3854,(R Z7650 u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,Z7710,(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z4964,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z2050 40),(R Z5874 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3051 127),(R Z6831 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z300,Z4184,Z300,Z300⟩,⟨Z1274,Z5134,Z1274,Z1274⟩,⟨Z2326,(R Z6104 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6980 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4568,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1533 90),(R Z5412 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),Z6406,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,Z7136,Z3434,Z3434⟩⟩,⟨⟨Z721,Z4809,Z721,Z721⟩,⟨Z1833,Z5726,Z1833,Z1833⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6682 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3651,(R (R Z7348 u83 83) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R Z7759 u108 108),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),Z5007,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2168 106),(R (R Z5984 u68 68) u92 92),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3124,(R Z6880 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z382 88),Z4318,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1349,Z5167,Z1349,Z1349⟩,⟨(R u38 Z2362 38),Z6162,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3257 127),Z7003,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4682,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1628 u24 24),Z5471,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),Z6494,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,(R Z7198 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z746 79),Z4866,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5752,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u116 Z2886 116),(R Z6721 u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3735,(R Z7481 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4072,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1141,Z5034,Z1141,Z1141⟩,⟨Z2191,(R Z6016 u68 68),Z2191,Z2191⟩,⟨Z3194,(R Z6911 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z4432,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1467,(R Z5341 u86 86),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4722,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,Z5628,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6555,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3555,(R Z7238 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z763 15),Z4899,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1943 38),Z5785,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2953 113),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3813,Z7611,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4126 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2248,Z6063,Z2248,Z2248⟩,⟨Z3217,Z6940,Z3217,Z3217⟩⟩,⟨⟨(R u90 Z499 90),Z4506,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1500,(R Z5371 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R Z6254 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3342,(R Z7108 u92 92),Z3342,Z3342⟩⟩,⟨⟨Z697,Z4749,Z697,Z697⟩,⟨Z1808,Z5683,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6615,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z7263 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z810,(R Z4939 u86 86),Z810,Z810⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5853,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u106 Z3003 106),(R Z6784 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3861,(R (R Z7662 u92 92) u108 108),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7683 u92 92),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4947 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2039 40),Z5858,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z6813 u68 68) u108 108),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u38 Z262 38),Z4146,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1248,(R Z5084 u86 86),Z1248,Z1248⟩,⟨Z2259,Z6079,Z2259,Z2259⟩,⟨Z3222,(R Z6959 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4534,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1509,(R Z5378 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2524 49),(R Z6278 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z7114 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z708,Z4762,Z708,Z708⟩,⟨Z1815,Z5702,Z1815,Z1815⟩,⟨(R u38 Z2767 38),(R Z6654 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3619,(R Z7294 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3976,Z7733,Z35⟩,⟨Z1025,Z4987,Z1025,Z1025⟩,⟨(R Z2107 u42 42),(R Z5955 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4266 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1324 90),Z5143,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨(R u63 Z3242 63),(R Z6987 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z565,Z4584,Z565,Z565⟩,⟨(R Z1550 u86 86),(R Z5417 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,(R Z6454 u92 92),Z2541,Z2541⟩,⟨Z3458,(R Z7166 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z730 15),Z4838,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1873 38),Z5738,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),Z6694,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,Z7412,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,Z7774,(R u1 Z92 1)⟩,⟨Z1083,Z5013,Z1083,Z1083⟩,⟨(R u106 Z2179 106),(R Z5995 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3152 127),Z6890,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4338,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5183,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2377,(R (R Z6172 u82 82) u83 83),Z2377,Z2377⟩,⟨Z3264,Z7012,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),Z4694,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1647 88),Z5506,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6538,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3521,(R Z7219 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z751 79),Z4880,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1931 38),Z5766,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2912,(R (R Z6731 u68 68) u82 82),Z2912,Z2912⟩,⟨Z3758,(R Z7569 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4092,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z5047,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,(R Z6028 u68 68),Z2214,Z2214⟩,⟨Z3200,(R Z6917 u83 83),Z3200,Z3200⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4460,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1478,(R Z5351 u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R (R Z7048 u82 82) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z679,Z4732,Z679,Z679⟩,⟨(R Z1761 u102 102),Z5650,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 (R u84 Z2693 84) 116),Z6567,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3578,(R Z7244 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z768 15),(R Z4905 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,Z5824,Z2015,Z2015⟩,⟨Z2965,(R (R Z6755 u68 68) u82 82),Z2965,Z2965⟩,⟨Z3829,(R Z7639 u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,Z7691,(R u65 Z22 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4951 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5864,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u63 Z3025 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z284,Z4168,Z284,Z284⟩,⟨(R Z1260 u26 26),Z5089,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2263 u42 42),Z6088,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3226,Z6969,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z530 15),Z4542,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1516,(R Z5393 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6298,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7120,Z3397,Z3397⟩⟩,⟨⟨Z714,(R Z4788 u86 86),Z714,Z714⟩,⟨Z1820,Z5709,Z1820,Z1820⟩,⟨Z2775,Z6666,Z2775,Z2775⟩,⟨Z3637,(R (R Z7320 u83 83) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,Z7740,(R u1 Z39 1)⟩,⟨Z1048,Z4992,Z1048,Z1048⟩,⟨(R u106 Z2113 106),(R Z5960 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3092 u52 52),(R Z6854 u68 68),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4294 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5147,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2348,Z6138,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z6993,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z580,Z4636,Z580,Z580⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5441,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6470 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R (R Z7177 u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z737 15),Z4855,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1913,Z5743,Z1913,Z1913⟩,⟨(R u127 Z2847 127),Z6710,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3718,Z7434,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z113,Z4048,(R Z7810 u108 108),Z113⟩,⟨Z1093,Z5018,Z1093,Z1093⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6007 u68 68),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4358,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5188,Z1400,Z1400⟩,⟨Z2384,(R (R Z6186 u82 82) u92 92),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z7027 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4708,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5600,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2679 116),Z6546,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3531,(R (R Z7228 u82 82) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z755 79),Z4891,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5777,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u49 Z2930 49),(R Z6737 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3763,Z7589,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1181 u83 83),Z5052,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2235,(R Z6038 u83 83),Z2235,Z2235⟩,⟨Z3208,(R (R Z6927 u83 83) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u90 Z488 90),Z4470,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1482,(R Z5360 u86 86),Z1482,Z1482⟩,⟨(R u40 Z2465 40),(R Z6232 u82 82),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3316,(R Z7067 u83 83),Z3316,Z3316⟩⟩,⟨⟨Z690,Z4740,Z690,Z690⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R Z6583 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z7251 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z788 79),Z4911,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2025 u104 104),Z5829,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6762 u68 68) u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3847,(R Z7644 u92 92),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,Z7699,(R u65 Z26 65)⟩,⟨Z934,Z4960,Z934,Z934⟩,⟨(R u40 Z2047 40),Z5870,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3045 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4176,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),Z5125,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2314,Z6098,Z2314,Z2314⟩,⟨(R u63 Z3232 63),(R Z6974 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4550,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1529,(R Z5406 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2532 113),(R Z6330 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z7128,Z3418,Z3418⟩⟩,⟨⟨Z718,(R Z4796 u86 86),Z718,Z718⟩,⟨Z1827,Z5714,Z1827,Z1827⟩,⟨(R (R Z2802 u86 86) u102 102),Z6672,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3644,(R (R Z7341 u83 83) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,Z7746,(R u1 Z44 1)⟩,⟨Z1069,Z5002,Z1069,Z1069⟩,⟨Z2121,(R Z5978 u68 68),Z2121,Z2121⟩,⟨(R u116 Z3099 116),(R (R Z6869 u68 68) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z353,(R Z4306 u86 86),Z353,Z353⟩,⟨Z1341,Z5154,Z1341,Z1341⟩,⟨(R u38 Z2356 38),(R Z6152 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3253 127),Z6999,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z590,Z4676,Z590,Z590⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5463,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6476 u92 92) u108 108),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3491,(R Z7192 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),Z4863,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z5749,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z6716 u68 68),Z2855,Z2855⟩,⟨Z3729,(R Z7448 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z159,Z4062,(R Z7848 u108 108),Z159⟩,⟨(R Z1097 u24 24),Z5031,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u106 Z2187 106),(R (R Z6011 u68 68) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3175,(R Z6906 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5316 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u106 Z2393 106),(R Z6195 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3273 63),Z7036,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4716,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6551 u108 108),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3540,(R (R Z7234 u82 82) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z760 15),Z4895,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5782,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u113 Z2946 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3771,Z7597,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1216 88),Z5056,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2240 u108 108),(R Z6054 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3213,Z6935,Z3213,Z3213⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4498,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1496,(R Z5368 u86 86),Z1496,Z1496⟩,⟨(R Z2503 u108 108),(R (R Z6246 u83 83) u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3324,(R Z7095 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z694,Z4746,Z694,Z694⟩,⟨Z1798,Z5669,Z1798,Z1798⟩,⟨(R u113 Z2733 113),Z6608,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3596,(R Z7257 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z792 79),Z4918,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5833,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u106 Z2997 106),(R (R Z6781 u68 68) u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3858,(R Z7651 u92 92),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R Z7723 u108 108),(R u65 Z30 65)⟩,⟨(R Z939 u20 20),Z4981,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 Z2055 40),(R Z5907 u92 92),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u127 Z3056 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4186,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5135,Z1280,Z1280⟩,⟨Z2329,(R Z6106 u83 83),Z2329,Z2329⟩,⟨(R u63 Z3238 63),Z6982,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4574,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R Z5413 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2536 113),Z6410,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z7144,Z3437,Z3437⟩⟩,⟨⟨Z722,Z4810,Z722,Z722⟩,⟨(R u40 Z1836 40),Z5727,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2806,(R Z6683 u108 108),Z2806,Z2806⟩,⟨Z3661,(R Z7351 u83 83),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R Z7761 u108 108),(R u65 Z70 65)⟩,⟨(R Z1074 u86 86),Z5008,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2169 106),(R Z5986 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3127 63),(R Z6883 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4322,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1355,Z5168,Z1355,Z1355⟩,⟨(R u38 Z2363 38),Z6164,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3258 127),(R Z7004 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4684,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1629,Z5495,Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6495,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R Z7200 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z747 79),Z4867,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5762,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6722 u68 68),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3737,Z7484,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4074,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1150 u24 24),Z5043,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2193,(R Z6022 u68 68),Z2193,Z2193⟩,⟨Z3195,(R (R Z6912 u82 82) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),Z4450,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1468,(R Z5342 u86 86),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7042 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4724,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u42 42),Z5630,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 (R u84 Z2689 84) 116),Z6556,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3560,(R Z7239 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z764 15),Z4900,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3823,(R Z7633 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z244,Z4130,Z244,Z244⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5078 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2249,Z6066,Z2249,Z2249⟩,⟨Z3218,(R Z6941 u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u106 Z500 106),Z4508,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1502,(R Z5372 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2511 49),(R Z6256 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3345,(R Z7109 u92 92),Z3345,Z3345⟩⟩,⟨⟨Z702,Z4750,Z702,Z702⟩,⟨Z1809,Z5694,Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6616,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R Z7266 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z811,(R Z4940 u86 86),Z811,Z811⟩,⟨(R u40 Z2035 40),Z5854,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u106 Z3005 106),(R (R Z6788 u68 68) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3862,(R Z7665 u92 92),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26399 ok26399)
