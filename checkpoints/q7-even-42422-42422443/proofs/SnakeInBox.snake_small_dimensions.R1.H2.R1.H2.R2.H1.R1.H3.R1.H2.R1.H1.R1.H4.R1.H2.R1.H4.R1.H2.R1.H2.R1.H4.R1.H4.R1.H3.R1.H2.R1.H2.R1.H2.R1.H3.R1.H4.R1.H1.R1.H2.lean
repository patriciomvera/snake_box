import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s23387 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 7822284272944942678060) (lf 127005875298439) (lf 127005875298439)) (node (lf 8929206032956583854226) (lf 9127264264) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104933028083)) (node (node (lf 13624254603) (lf 837755296490422296) (lf 13624254603) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 9298023806540972556346) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 991257) (lf 9003001981259928535060) (lf 991257) (lf 991257)) (lf 68727329366109)) (node (node (lf 14161436819) (lf 954876376337989656) (lf 14161436819) (lf 14161436819)) (node (lf 12685107373) (lf 12818907144) (lf 12685107373) (lf 12685107373)) (node (lf 7852630117) (lf 127556905664586) (lf 7852630117) (lf 7852630117)) (lf 17248952513)) (node (node (lf 103914654638221) (lf 981870487116922908) (lf 103914654638221) (lf 103914654638221)) (node (lf 860169) (lf 15570821224) (lf 860169) (lf 860169)) (lf 13429788191944845590572) (lf 3293509))) (node (node (node (lf 1409392645) (lf 116554675683395) (lf 1409392645) (lf 1409392645)) (node (lf 15637749897) (lf 9298276000423524368428) (lf 15637749897) (lf 15637749897)) (node (lf 7852433477) (lf 1044909887320424456) (lf 7852433477) (lf 7852433477)) (lf 9298276040563618513108)) (node (node (lf 11610988683) (lf 963862685005709336) (lf 11610988683) (lf 11610988683)) (node (lf 2007189) (lf 7896161332227578953792) (lf 2007189) (lf 2007189)) (node (lf 68725987057755) (lf 120957688315946) (lf 68725987057755) (lf 68725987057755)) (lf 141304224719037)) (node (node (lf 14295474325) (lf 1117012562409111576) (lf 14295474325) (lf 14295474325)) (node (lf 516143) (lf 882782499154460684) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 1044938474622779448) (lf 16040927463) (lf 16040927463)) (lf 3522833)) (node (node (lf 1319067) (lf 9150368779262130241576) (lf 1319067) (lf 1319067)) (node (lf 1810635) (lf 990895278490615868) (lf 1810635) (lf 1810635)) (lf 7584211051) (lf 3391835))) (node (node (node (lf 10134560903) (lf 1080943082922508304) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064430763) (lf 9150666020136072118318) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 990909030104334484) (lf 103363488743436) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528440393785)) (node (node (lf 5301985295) (lf 864786790262095896) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 981897974907617358) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 129754318340146) (lf 139103053766813) (lf 139103053766813)) (lf 909407)) (node (node (lf 3825410057) (lf 8043555121041219354652) (lf 3825410057) (lf 3825410057)) (node (lf 581699) (lf 945837291984273428) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 8117459208518689669180) (lf 136905372803303) (lf 136905372803303)) (lf 3424553)) (node (node (lf 6509830173) (lf 9298023796645367906344) (lf 6509830173) (lf 6509830173)) (node (lf 1062970471896088716) (lf 1062958370959122502) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13577380161132323242088) (lf 3228003))) (node (node (node (lf 79790579942186610048679940) (lf 9297942718657935556624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12684992653) (lf 8855392018564662329398) (lf 12684992653) (lf 12684992653)) (node (lf 5839167513) (lf 93468420816916) (lf 5839167513) (lf 5839167513)) (lf 8389615707)) (node (node (lf 9731956873) (lf 1135007169977434136) (lf 9731956873) (lf 9731956873)) (node (lf 9224227824150619963546) (lf 9298140915524447191126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 127555966140476) (lf 942187) (lf 942187)) (lf 9445859000902036996286)) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 127007486173319) (lf 945860936517435434) (lf 127007486173319) (lf 127007486173319)) (lf 7181262891) (lf 3359035)) (node (node (lf 1384581) (lf 9150666016837537234984) (lf 1384581) (lf 1384581)) (node (lf 63228026216531) (lf 1062977062656868447) (lf 63228026216531) (lf 63228026216531)) (lf 16577896691) (lf 3178869)))) (node (node (node (node (lf 1106053) (lf 105557411520536) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999046) (lf 927836087681400876) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5704933445) (lf 111059801817096) (lf 5704933445) (lf 5704933445)) (lf 16980549875)) (node (node (lf 13624500363) (lf 963856087935844376) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 963872581281824826) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 108862791794726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658419772)) (node (node (lf 15944596496389) (lf 1135020364117164056) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953559197) (lf 1004411577682149384) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 127557442535506) (lf 16443580645) (lf 16443580645)) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 1080949679992864796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328513094792527882) (lf 16375513183) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980484331) (lf 3244363))) (node (node (node (lf 10000343173) (lf 702640708586242064) (lf 10000343173) (lf 10000343173)) (node (lf 25841543503883) (lf 864786792409727022) (lf 25841543503883) (lf 25841543503883)) (node (lf 51132995510293) (lf 8707709954294892953608) (lf 51132995510293) (lf 51132995510293)) (lf 7986798647)) (node (node (lf 10537279629) (lf 1134999473395925016) (lf 10537279629) (lf 10537279629)) (node (lf 93694038668630720082395158) (lf 9150539929242110165056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 846770192461004842) (lf 68725718605853) (lf 68725718605853)) (lf 139104664527037)) (node (node (lf 3691192343) (lf 138546787385368) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 945832893937762316) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1044942872669356088) (lf 16040911047) (lf 16040911047)) (lf 3277077)) (node (node (lf 1826977) (lf 8855256902879259574312) (lf 1826977) (lf 1826977)) (node (lf 13624713357) (lf 891820484734795844) (lf 13624713357) (lf 13624713357)) (lf 7449731119) (lf 3277149))) (node (node (node (lf 13355835527) (lf 7822122127965194256400) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 9150422830154240180278) (lf 1417261) (lf 1417261)) (node (lf 1098999269653250196) (lf 115458116829196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 66528306077753)) (node (node (lf 11745222795) (lf 95663954444312) (lf 11745222795) (lf 11745222795)) (node (lf 66524279021593) (lf 8043744303011894837332) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763703452) (lf 13288128568) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105583)) (node (node (lf 6107144219) (lf 7822203199355556839452) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 1044957719029415956) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 8707854098070271393852) (lf 132506789388457) (lf 132506789388457)) (lf 3326251)) (node (node (lf 4362346513) (lf 954855486422417448) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339913230) (lf 1044946171204460618) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1657395039200706664) (lf 3178861))) (node (node (node (lf 79174032212100) (lf 864770299735310352) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 981884780768084022) (lf 1433647) (lf 1433647)) (node (lf 991319) (lf 103364025614356) (lf 991319) (lf 991319)) (lf 16980599019)) (node (node (lf 10805715081) (lf 102261024309272) (lf 10805715081) (lf 10805715081)) (node (lf 35738222026781) (lf 1080983764853325914) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 111063828348996) (lf 1990885) (lf 1990885)) (lf 8658067553)) (node (node (lf 51131384569877) (lf 864776896805077020) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035941177349128326) (lf 1564728) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726059) (lf 3522875)) (node (node (lf 125355869667460) (lf 9297942734051098345516) (lf 125355869667460) (lf 125355869667460)) (node (lf 102157552558725185994768402) (lf 76974940848136) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880243) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 13087014936) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 963864884700430380) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045651) (lf 129751499767816) (lf 64327672045651) (lf 64327672045651)) (lf 16980582645)) (node (node (lf 24740957921293) (lf 1116978477548142616) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620322962) (lf 1116994970223116346) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855819) (lf 134151559610406) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792886373586534460)) (node (node (lf 10182981044251920580612) (lf 1080980466318344216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12684992669) (lf 1062924286098661384) (lf 12684992669) (lf 12684992669)) (node (lf 1941733) (lf 129757136912476) (lf 1941733) (lf 1941733)) (lf 3211529)) (node (node (lf 270363) (lf 9298239962830412316700) (lf 270363) (lf 270363)) (node (lf 15772278987) (lf 120952655151160) (lf 15772278987) (lf 15772278987)) (lf 16980517101) (lf 3457359))) (node (node (node (lf 1155205) (lf 819734300642705424) (lf 1155205) (lf 1155205)) (node (lf 96218878664843) (lf 954858784957300782) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206611) (lf 8707908112678497615880) (lf 134705007206611) (lf 134705007206611)) (lf 16712130775)) (node (node (lf 11610988677) (lf 864785690750451736) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974220161174) (lf 1080969471202164800) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718556701) (lf 1098971775351849002) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513899808129212)) (node (node (lf 14429642899) (lf 6715371533333206204444) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 1062926485121916940) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 1062960569982206008) (lf 15503777959) (lf 15503777959)) (lf 3391773)) (node (node (lf 1826971) (lf 7822257249148155150376) (lf 1826971) (lf 1826971)) (node (lf 1941701) (lf 1004418178778546244) (lf 1941701) (lf 1941701)) (lf 16175194287) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 7822176171160722800656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 7896071254737473241142) (lf 59927477723149) (lf 59927477723149)) (node (lf 118211661586583) (lf 134149814779916) (lf 118211661586583) (lf 118211661586583)) (lf 141303956283625)) (node (node (lf 13892968591) (lf 864791188308672536) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 9298140914424935563348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 15570108472) (lf 778327) (lf 778327)) (lf 2056431)) (node (node (lf 10537361547) (lf 7084369465202851627036) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565910645915652) (lf 882796792805621798) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052579048063144) (lf 8707908145663846449220) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359023)) (node (node (lf 12953329821) (lf 963862685677174824) (lf 12953329821) (lf 12953329821)) (node (lf 13893165199) (lf 990907373118521426) (lf 13893165199) (lf 13893165199)) (lf 16175177961) (lf 3342701))) (node (node (node (lf 92368641532036) (lf 9298113855443775946768) (lf 92368641532036) (lf 92368641532036)) (node (lf 96218744414351) (lf 1135007169977778230) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120967253) (lf 115458653700116) (lf 8120967253) (lf 8120967253)) (lf 16846315707)) (node (node (lf 5570453523) (lf 927847081589604376) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 9298276025712291807322) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 129755526299716) (lf 1892547) (lf 1892547)) (lf 8657969249)) (node (node (lf 85837127663781805736280076) (lf 7822347314543632957468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047012421) (lf 14966882372) (lf 7047012421) (lf 7047012421)) (lf 15772246187) (lf 3440961)) (node (node (lf 88859811120682653817520134) (lf 819749696624312364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092925651) (lf 6936642379230459625480) (lf 133605092925651) (lf 133605092925651)) (lf 9224480056519836713138) (lf 3391869)))) (node (node (node (node (lf 873778601320824964) (lf 92365419511843) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1333122668064743432) (lf 1080958476085887020) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 64327135158293) (lf 882780298319167496) (lf 64327135158293) (lf 64327135158293)) (lf 139104664461525)) (node (node (lf 95117487743115) (lf 819747494782369816) (lf 95117487743115) (lf 95117487743115)) (node (lf 2007219) (lf 9298276008120105762874) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029609626) (lf 11408965674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067180221)) (node (node (lf 117108525670547) (lf 1080981565829988376) (lf 117108525670547) (lf 117108525670547)) (node (lf 9298023808194401632412) (lf 12818939916) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 134156257230956) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 778267) (lf 774711501327269928) (lf 778267) (lf 778267)) (node (lf 15772246155) (lf 909830485197799484) (lf 15772246155) (lf 15772246155)) (lf 15906676909) (lf 3227987))) (node (node (node (lf 1105927) (lf 954842291477086224) (lf 1105927) (lf 1105927)) (node (lf 129204227498123) (lf 9150548926545760272430) (lf 129204227498123) (lf 129204227498123)) (node (lf 134705007206597) (lf 93467883945996) (lf 134705007206597) (lf 134705007206597)) (lf 16577781975)) (node (node (lf 1140973579) (lf 1080958476085461016) (lf 1140973579) (lf 1140973579)) (node (lf 35737953558553) (lf 9298239982621621616704) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441811996) (lf 111062620389426) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1056879)) (node (node (lf 963870385950048390) (lf 8855193845887406506012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922748) (lf 846758100181942292) (lf 140750441922748) (lf 140750441922748)) (node (lf 8121098345) (lf 1099008059235991608) (lf 8121098345) (lf 8121098345)) (lf 3490079)) (node (node (lf 1318945) (lf 7822284270745919422504) (lf 1318945) (lf 1318945)) (node (lf 1941645) (lf 1099000917779185732) (lf 1941645) (lf 1941645)) (lf 16040911023) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 7822194185559232315408) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684992683) (lf 9298023804341949300790) (lf 12684992683) (lf 12684992683)) (node (lf 1108007568553853078) (lf 1062926485121597452) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905708437736)) (node (node (lf 1224996691971784716) (lf 981884780365135896) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 102816351084699) (lf 9150666041026793046100) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 108864268189756) (lf 1827023) (lf 1827023)) (lf 2023647)) (node (node (lf 14698111123) (lf 7084387479601361141788) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 11409285162) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449384) (lf 8707908158857985982556) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162419)) (node (node (lf 352291) (lf 8855419032465845207080) (lf 352291) (lf 352291)) (node (lf 1974417) (lf 1099000918718709842) (lf 1974417) (lf 1974417)) (lf 7852679251) (lf 3457393))) (node (node (node (lf 5033517067) (lf 756690501989793816) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 7822284280641524072506) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120868889) (lf 134150351650836) (lf 8120868889) (lf 8120868889)) (lf 9298289549712696230074)) (node (node (lf 12013723795) (lf 105559559241752) (lf 12013723795) (lf 12013723795)) (node (lf 68723570745373) (lf 9298276037806919712880) (lf 68723570745373) (lf 68723570745373)) (node (lf 1089999768121016514) (lf 127556637229126) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 17249050865)) (node (node (lf 103914386186381) (lf 954848889352650780) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047012361) (lf 14094426194) (lf 7047012361) (lf 7047012361)) (lf 68727060930661) (lf 3547567)) (node (node (lf 127005875314855) (lf 837764095133827116) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361377491) (lf 765686707202113544) (lf 133605361377491) (lf 133605361377491)) (lf 13724936103172250681428) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 819750800968704134) (lf 864785692898099244) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8929206034056095482002) (lf 103363220307976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905641320661)) (node (node (lf 11476787339) (lf 864776894657298456) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 927843784262795322) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12691900407449786155032) (lf 97867675353126) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 68727329366077)) (node (node (lf 7748434236364146507923) (lf 963883575726948376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 9127583752) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 129755928952906) (lf 7315693637) (lf 7315693637)) (lf 1157563659344281792)) (node (node (lf 121506572181645) (lf 8855419025868775440412) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 15839256684) (lf 1663051) (lf 1663051)) (lf 139104396091627) (lf 3342661))) (node (node (node (lf 4630618117) (lf 117660831187030) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580040) (lf 7084369475098456277038) (lf 127554691580040) (lf 127554691580040)) (node (lf 5704818709) (lf 7231970428395444469768) (lf 5704818709) (lf 5704818709)) (lf 8121147479)) (node (node (lf 95117487743109) (lf 92365419511832) (lf 95117487743109) (lf 95117487743109)) (node (lf 134153036513428) (lf 8043735284817523802176) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555816989) (lf 127554758180906) (lf 53332555816989) (lf 53332555816989)) (lf 141304224653501)) (node (node (lf 14295408773) (lf 1135026961187029016) (lf 14295408773) (lf 14295408773)) (node (lf 1581247) (lf 891789698409218060) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 1062952873400696888) (lf 16577798375) (lf 16577798375)) (lf 3178773)) (node (node (lf 1319063) (lf 7084369471799921393704) (lf 1319063) (lf 1319063)) (node (lf 1941707) (lf 1044957721713770556) (lf 1941707) (lf 1941707)) (lf 7584211047) (lf 3490139))) (node (node (node (lf 11208302727) (lf 1116971880478343184) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981860438154) (lf 9298239972726016966702) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1098999269653364884) (lf 107761535320076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528440295481)) (node (node (lf 9731956875) (lf 927837185984806936) (lf 9731956875) (lf 9731956875)) (node (lf 35737953443865) (lf 1080977167783559246) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353237) (lf 134152364916786) (lf 16980353237) (lf 16980353237)) (lf 115457138689183988937637950)) (node (node (lf 84626873552489231146975240) (lf 774704904257503260) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 614467) (lf 1004418175557320724) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 8560181066288524214332) (lf 132506789404841) (lf 132506789404841)) (lf 3162411)) (node (node (lf 2214797329) (lf 927833888658145320) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 1062972120894373958) (lf 1695823) (lf 1695823)) (lf 1657386792662171752) (lf 3260771))) (node (node (node (lf 92918464454791) (lf 7084369458605781860368) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349229) (lf 9150539923744552026166) (lf 15906349229) (lf 15906349229)) (node (lf 794711) (lf 765693304271880212) (lf 794711) (lf 794711)) (lf 8389615675)) (node (node (lf 88520417976457) (lf 864793387331960856) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227823600260169882) (lf 1080981565830070358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 129754989428796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105473)) (node (node (lf 33537051025421) (lf 9297996768450533867548) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023044231) (lf 990885382885965866) (lf 127008023044231) (lf 127008023044231)) (lf 16040960235) (lf 3391803)) (node (node (lf 1876137) (lf 9298239969427482083368) (lf 1876137) (lf 1876137)) (node (lf 50033618214931) (lf 1062977070374420584) (lf 50033618214931) (lf 50033618214931)) (lf 16846332147) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 105557613084696) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 8043735273822407524396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7852433491) (lf 115457848393736) (lf 7852433491) (lf 7852433491)) (lf 16443662549)) (node (node (lf 7453250302387237781643) (lf 981870486713761816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 981886979791339578) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 120957419880486) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658288700)) (node (node (lf 46731190542357) (lf 963886874261880856) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980123837) (lf 909801897895477256) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 129756465823826) (lf 15638241477) (lf 15638241477)) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 1116978477548699676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175328519691862294538) (lf 1004406082942500914) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139104127639725) (lf 3260747))) (node (node (node (lf 1122437) (lf 756683904919994384) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 9150449847353957941294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045589) (lf 8707745983091911983112) (lf 64327672045589) (lf 64327672045589)) (lf 7986667575)) (node (node (lf 11611021453) (lf 783720896249823256) (lf 11611021453) (lf 11611021453)) (node (lf 135801968418983) (lf 9298113881832055013440) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 891806189405798442) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345131228)) (node (node (lf 3691175955) (lf 1117024657037197336) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 990868890211549196) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 990900775847247928) (lf 16040911015) (lf 16040911015)) (lf 3293461)) (node (node (lf 1269911) (lf 9150404808059149271080) (lf 1269911) (lf 1269911)) (node (lf 14832722061) (lf 1004411581708681284) (lf 14832722061) (lf 14832722061)) (lf 16175194347) (lf 3293533))) (node (node (node (lf 11208417415) (lf 702640713149677584) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 9297996782744185028662) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 120955675049996) (lf 1761367) (lf 1761367)) (lf 8121131065)) (node (node (lf 13892706443) (lf 1116988373152940056) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 963886874932985940) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 13556596792) (lf 1826911) (lf 1826911)) (lf 2105567)) (node (node (lf 3959644171) (lf 8855220867485170778140) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 1062930883168428052) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 8707908141265799938108) (lf 136904835899561) (lf 136904835899561)) (lf 3375405)) (node (node (lf 6509830161) (lf 8855392010868080934952) (lf 6509830161) (lf 6509830161)) (node (lf 13893198023) (lf 1044957722653294666) (lf 13893198023) (lf 13893198023)) (lf 132507192107241) (lf 3244397))) (node (node (node (lf 756683911430455428) (lf 9150449830861283524624) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142328850567594852390) (lf 9298140897932261146678) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 712729) (lf 107762072190996) (lf 712729) (lf 712729)) (lf 16980599003)) (node (node (lf 720655664502898824) (lf 1080966172666970136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723839311931) (lf 1117012562409160794) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 115461874925636) (lf 1876163) (lf 1876163)) (lf 8658067521)) (node (node (lf 51131384569869) (lf 8855301932278463594524) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575395639430) (lf 12819333180) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943819) (lf 3350935)) (node (node (lf 1368103) (lf 6863008545114027376684) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 7231754255613330292744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315731) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 131948912074776) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 9150548925446248644652) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995624981) (lf 134149546344456) (lf 51132995624981) (lf 51132995624981)) (lf 136905641205973)) (node (node (lf 9887580933094851559428) (lf 1134992876326060056) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1548467) (lf 1135009369001033786) (lf 1548467) (lf 1548467)) (node (lf 9224371956933029675210) (lf 8117414160427787976742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245805)) (node (node (lf 10182981046450943836164) (lf 1117009263874179096) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091053) (lf 666609717040283660) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 134155183489116) (lf 16443547845) (lf 16443547845)) (lf 3178765)) (node (node (lf 270351) (lf 9298275991627431346204) (lf 270351) (lf 270351)) (node (lf 13893197963) (lf 127558314950712) (lf 13893197963) (lf 13893197963)) (lf 16175177901) (lf 3490127))) (node (node (node (lf 1220741) (lf 837748699420622864) (lf 1220741) (lf 1220741)) (node (lf 129204361732267) (lf 9150539919346505515054) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785941) (lf 9003056017858387312648) (lf 121510330785941) (lf 121510330785941)) (lf 16712130743)) (node (node (lf 11611119757) (lf 954857684640038936) (lf 11611119757) (lf 11611119757)) (node (lf 1107989974220062870) (lf 1116998268757999680) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12839492374438441861204) (lf 8560172049193664806954) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9335178535360133824700)) (node (node (lf 12282159239) (lf 6862945485923151052828) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601568) (lf 860280997248581652) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 1062970465587003448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490077)) (node (node (lf 1237135) (lf 837761896110571560) (lf 1237135) (lf 1237135)) (node (lf 1613965) (lf 990899676537126980) (lf 1613965) (lf 1613965)) (lf 16040943823) (lf 3408225))) (node (node (node (lf 22541129293831) (lf 756683908678221840) (lf 22541129293831) (lf 22541129293831)) (node (lf 1351139265865949226) (lf 864791190456238134) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1108007568553951430) (lf 846753699786588172) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284712)) (node (node (lf 1187857) (lf 927841584031383576) (lf 1187857) (lf 1187857)) (node (lf 103916399648939) (lf 1080980466318442580) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 15838576696) (lf 778319) (lf 778319)) (lf 2056415)) (node (node (lf 12550643867) (lf 7822239228152575868956) (lf 12550643867) (lf 12550643867)) (node (lf 15369674949) (lf 1044957720237375526) (lf 15369674949) (lf 15369674949)) (node (lf 1080992019110461608) (lf 9003056050843736145988) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408175)) (node (node (lf 12953329809) (lf 8855401018067335692328) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 1044957723190165586) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17248952553) (lf 3285391))) (node (node (node (lf 1138699) (lf 963849491537641488) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 9150666024534118629430) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510256153) (lf 120956211920916) (lf 6510256153) (lf 6510256153)) (lf 16846250203)) (node (node (lf 10134659219) (lf 954868679756480536) (lf 10134659219) (lf 10134659219)) (node (lf 35738221912093) (lf 1117024657037197408) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 134153572876356) (lf 1990891) (lf 1990891)) (lf 8657969217)) (node (node (lf 86322065875085) (lf 927827291588378652) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294601) (lf 13289119814) (lf 4765294601) (lf 4765294601)) (lf 9224444023324234301610) (lf 3473729)) (node (node (lf 100617059377319) (lf 9150404810258172526636) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211795902611) (lf 8707529810309797806088) (lf 118211795902611) (lf 118211795902611)) (lf 2007157) (lf 3416479)))) (node (node (node (node (lf 872488965) (lf 1080969471201902627) (lf 872488965) (lf 872488965)) (node (lf 11342766217) (lf 1116987273641721900) (lf 11342766217) (lf 11342766217)) (node (lf 6241820741) (lf 891787497708126216) (lf 6241820741) (lf 6241820741)) (lf 16980549861)) (node (node (lf 9731940491) (lf 837761893560287256) (lf 9731940491) (lf 9731940491)) (node (lf 16443138197) (lf 927847082797678656) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 103365502009386) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105067049149)) (node (node (lf 14295408787) (lf 1117010363385823256) (lf 14295408787) (lf 14295408787)) (node (lf 532543) (lf 9396019212) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1062947375842525234) (lf 7047274567) (lf 7047274567)) (lf 3375377)) (node (node (lf 516111) (lf 9150359772062875484200) (lf 516111) (lf 516111)) (node (lf 129207314800843) (lf 1004413780195098684) (lf 129207314800843) (lf 129207314800843)) (lf 16980484269) (lf 3277139))) (node (node (node (lf 2617319431) (lf 963849490866044944) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 1080959575597514798) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330671253) (lf 765688906225369100) (lf 121510330671253) (lf 121510330671253)) (lf 16577781943)) (node (node (lf 1140973575) (lf 1116987273641295896) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023607) (lf 9298276011418640646208) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853205) (lf 115460666966066) (lf 14832853205) (lf 14832853205)) (lf 1056863)) (node (node (lf 31337759285257) (lf 9150341751067296202780) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151776) (lf 882786897200971796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642281) (lf 7305793462074738245692) (lf 66528037642281) (lf 66528037642281)) (lf 3522847)) (node (node (lf 2214830105) (lf 864783493874843688) (lf 2214830105) (lf 2214830105)) (node (lf 15906611397) (lf 1004413780866187334) (lf 15906611397) (lf 15906611397)) (lf 16040714415) (lf 3514795))) (node (node (node (lf 1677860873) (lf 774698307187736592) (lf 1677860873) (lf 1677860873)) (node (lf 11611234445) (lf 927841585239539766) (lf 11611234445) (lf 11611234445)) (node (lf 6510272597) (lf 8117414146134136815628) (lf 6510272597) (lf 6510272597)) (lf 140754200477928)) (node (node (lf 1224996691971784712) (lf 100062001020952) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7010609527555859234970) (lf 9298276022413756923988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 111063291478076) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2023615)) (node (node (lf 12550627467) (lf 7822257242551085383708) (lf 12550627467) (lf 12550627467)) (node (lf 5839118407) (lf 105014769418282) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 9003074085033454960744) (lf 1925227) (lf 1925227)) (lf 3227955)) (node (node (lf 417827) (lf 1080956277062631464) (lf 417827) (lf 417827)) (node (lf 16107815056) (lf 1044956066809110620) (lf 16107815056) (lf 16107815056)) (lf 7852679219) (lf 3482023))) (node (node (node (lf 9597722763) (lf 774704900767711256) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 864793389479493690) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 991329) (lf 846758097833099284) (lf 991329) (lf 991329)) (lf 2072701)) (node (node (lf 14161207443) (lf 1080969471201902616) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 630578720997998600) (lf 12953559227) (lf 12953559227)) (node (lf 7315726437) (lf 129755660517446) (lf 7315726437) (lf 7315726437)) (lf 17249050817)) (node (node (lf 88521223348365) (lf 8855392004271011168284) (lf 88521223348365) (lf 88521223348365)) (node (lf 860229) (lf 14765514844) (lf 860229) (lf 860229)) (lf 62129722662957) (lf 3178821)) (node (node (lf 100617059360903) (lf 9150422824656682041388) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056162730178) (lf 7231889363602151653384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 13724918087124272316500) (lf 3359103))))) (node (node (node (node (node (lf 155659) (lf 92361661374488) (lf 155659) (lf 155659)) (node (lf 1035927981531660455) (lf 9150449846254446313516) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1744981) (lf 107761266884616) (lf 1744981) (lf 1744981)) (lf 16712114419)) (node (node (lf 11476885643) (lf 927827290380009496) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 954865382027067450) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 11140530214) (lf 1794139) (lf 1794139)) (lf 68727329235005)) (node (node (lf 1220629) (lf 113256140750872) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 882780300131205128) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 134153975529546) (lf 7852564549) (lf 7852564549)) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 9150566931048665137180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519692063694914) (lf 15838576735) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16175177963) (lf 3162439))) (node (node (node (lf 4630683653) (lf 136352529055840) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 819750796135940142) (lf 1400875) (lf 1400875)) (node (lf 7852433429) (lf 7305757404690416893960) (lf 7852433429) (lf 7852433429)) (lf 8121147447)) (node (node (lf 9731940485) (lf 1080956277062172696) (lf 9731940485) (lf 9731940485)) (node (lf 31339772796967) (lf 954868680561950784) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 129753781469226) (lf 68725718605909) (lf 68725718605909)) (lf 141304224522429)) (node (node (lf 954848892909928580) (lf 131948912312344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564859) (lf 1004411577950584844) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 1098981670956531768) (lf 15638257863) (lf 15638257863)) (lf 3195157)) (node (node (lf 1319055) (lf 7822239234749645635624) (lf 1319055) (lf 1319055)) (node (lf 1663117) (lf 1062972120223285308) (lf 1663117) (lf 1663117)) (lf 7584211023) (lf 3178845))) (node (node (node (lf 13355786375) (lf 1134986279256260624) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578930204810) (lf 9298276001523035996206) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1098995421161226388) (lf 108861046964236) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70926621122617)) (node (node (lf 9731956871) (lf 954858784151683096) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023593) (lf 1117005965339394126) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832803997) (lf 12616958008) (lf 14832803997) (lf 14832803997)) (lf 2105595)) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 990873288258060308) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 8117477222917199183932) (lf 136904835915945) (lf 136904835915945)) (lf 3244331)) (node (node (lf 4362346521) (lf 9150512894450206359592) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339946054) (lf 945866978798223434) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1657395039200723052) (lf 3309923))) (node (node (node (lf 92918464454789) (lf 9150404794865009737744) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906218125) (lf 9298113876334496874550) (lf 15906218125) (lf 15906218125)) (node (lf 8120967255) (lf 97866467393556) (lf 8120967255) (lf 8120967255)) (lf 8255135803)) (node (node (lf 9731940489) (lf 954865381221548056) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 1117010363385905238) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 134153036005436) (lf 1892581) (lf 1892581)) (lf 8658067577)) (node (node (lf 33537050976269) (lf 7600923335263932383260) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 1044940128319766570) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16846266603) (lf 3473723)) (node (node (lf 1417349) (lf 9298275998224501112872) (lf 1417349) (lf 1417349)) (node (lf 63228026183699) (lf 1099005867393450088) (lf 63228026183699) (lf 63228026183699)) (lf 16443662547) (lf 3309941)))) (node (node (node (node (lf 1204357) (lf 116561319460888) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 954857685445673004) (lf 1384489) (lf 1384489)) (node (lf 5704933397) (lf 120955406614536) (lf 5704933397) (lf 5704933397)) (lf 139104933028069)) (node (node (lf 1155085) (lf 85768349646872) (lf 1155085) (lf 1155085)) (node (lf 16308986035) (lf 8855419042361449857082) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139091) (lf 127554489745446) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672121417788)) (node (node (lf 83418980732527781374738436) (lf 981901273039798296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115557073053) (lf 990866691188293640) (lf 106115557073053) (lf 106115557073053)) (node (lf 1908965) (lf 134154512400466) (lf 1908965) (lf 1908965)) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 1134992876326617116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385788735498) (lf 990889780932476978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906726061) (lf 3293515))) (node (node (node (lf 13221568645) (lf 774698303697911824) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 927837187193028654) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 9002893888271801679880) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803)) (node (node (lf 95118293049477) (lf 819749693805658136) (lf 95118293049477) (lf 95118293049477)) (node (lf 855784546461073558) (lf 963875879816708160) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555767837) (lf 990885382684344362) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131196)) (node (node (lf 5838921751) (lf 1135039055815114776) (lf 5838921751) (lf 5838921751)) (node (lf 11806208975238779568160) (lf 1044912086343999500) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 1044943972181000248) (lf 16577781959) (lf 16577781959)) (lf 3326229)) (node (node (lf 1269903) (lf 9297978760649094119464) (lf 1269903) (lf 1269903)) (node (lf 15906463885) (lf 909834883244310596) (lf 15906463885) (lf 15906463885)) (lf 16175194343) (lf 3342685))) (node (node (node (lf 13355901063) (lf 6346436645261274316816) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 7600923349557583544374) (lf 59927477723179) (lf 59927477723179)) (node (lf 5839151175) (lf 127552744914956) (lf 5839151175) (lf 5839151175)) (lf 8121032761)) (node (node (lf 11745222791) (lf 1135002771930857496) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 9298122900026426048596) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 14093533240) (lf 794719) (lf 794719)) (lf 2105535)) (node (node (lf 6107389979) (lf 9150368772665060474908) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1099000914557960212) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 9003056046445689634876) (lf 136905372803241) (lf 136905372803241)) (lf 3391789)) (node (node (lf 6510092321) (lf 9150539916047970631720) (lf 6510092321) (lf 6510092321)) (node (lf 16040714443) (lf 1062960569982378058) (lf 16040714443) (lf 16040714443)) (lf 16175194345) (lf 3260781))) (node (node (node (lf 92368171745412) (lf 927820694518611984) (lf 92368171745412) (lf 92368171745412)) (node (lf 11142328850567594852366) (lf 1080963973644025910) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120885273) (lf 108861583835156) (lf 8120885273) (lf 8120885273)) (lf 16980598971)) (node (node (lf 3422724115) (lf 1116994970222805016) (lf 3422724115) (lf 3422724115)) (node (lf 33539064438813) (lf 1135026961187078234) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 120959433146436) (lf 1925351) (lf 1925351)) (lf 8658034801)) (node (node (lf 85835946946058649289785356) (lf 9150449837458353291292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 13154902084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040943787) (lf 3375425)) (node (node (lf 30239724216359) (lf 7084369473998944649260) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 81372987424776) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846315699) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 136352529055768) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 981879283209945132) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 7231925392399170682888) (lf 64327135158341) (lf 64327135158341)) (lf 16712114405)) (node (node (lf 9887652990688889487364) (lf 774711497837576216) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16443220147) (lf 9150666026733141884986) (lf 16443220147) (lf 16443220147)) (node (lf 8191345281055680184474) (lf 8560136018197622521894) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067245789)) (node (node (lf 10182981046451145187332) (lf 1135023662652096536) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16980091037) (lf 747674510333100044) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 129757942218856) (lf 2007269) (lf 2007269)) (lf 3260685)) (node (node (lf 778273) (lf 6715389554328785485864) (lf 778273) (lf 778273)) (node (lf 15772377291) (lf 882808887433527356) (lf 15772377291) (lf 15772377291)) (lf 16980484325) (lf 3539279))) (node (node (node (lf 13221666949) (lf 864770297587499024) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431499) (lf 9298113871936450363438) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319301) (lf 81373255860236) (lf 134704470319301) (lf 134704470319301)) (lf 16577880279)) (node (node (lf 6346382602072256233604) (lf 963864884028997656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653868811560468630) (lf 1135012667535917120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406669852) (lf 11945836594) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872510601273245884)) (node (node (lf 14429642887) (lf 7084306414808068325404) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705568800) (lf 12819005460) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 1098999263142838328) (lf 1908841) (lf 1908841)) (lf 3522845)) (node (node (lf 1826967) (lf 8855274917277769089064) (lf 1826967) (lf 1826967)) (node (lf 1941725) (lf 1044957722250641476) (lf 1941725) (lf 1941725)) (lf 16040943791) (lf 3440993))) (node (node (node (lf 22541666164743) (lf 9150341744470226436112) (lf 22541666164743) (lf 22541666164743)) (node (lf 11068532865973856059404) (lf 8855301946572114755638) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 999917328870719638) (lf 891789696731381772) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153058410315284712)) (node (node (lf 9346855575561) (lf 954863182198259736) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399583387) (lf 1117009263874277460) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 16375513144) (lf 1827035) (lf 1827035)) (lf 2056383)) (node (node (lf 14698127515) (lf 819740900531290140) (lf 14698127515) (lf 14698127515)) (node (lf 14295801989) (lf 1062940778773078054) (lf 14295801989) (lf 14295801989)) (node (lf 1117020816129425576) (lf 9003074065242245660740) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457327)) (node (node (lf 105563922071696) (lf 9150548923247225389096) (lf 105563922071696) (lf 105563922071696)) (node (lf 1974479) (lf 1062964968028889170) (lf 1974479) (lf 1974479)) (lf 1153054011731837160) (lf 3375473))) (node (node (node (lf 2885787659) (lf 981863890047156240) (lf 2885787659) (lf 2885787659)) (node (lf 855780147877691534) (lf 9298276005921082507318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 991317) (lf 127553281785876) (lf 991317) (lf 991317)) (lf 16846250171)) (node (node (lf 10403094675) (lf 963875879145439256) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311917) (lf 1135039055815114848) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 111063962566726) (lf 1925315) (lf 1925315)) (lf 8657838145)) (node (node (lf 103914386186389) (lf 7896161312436369653788) (lf 103914386186389) (lf 103914386186389)) (node (lf 860231) (lf 13557555274) (lf 860231) (lf 860231)) (lf 1941613) (lf 3506497)) (node (node (lf 96218610196615) (lf 7084387488397454164012) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361361107) (lf 91268592222216) (lf 133605361361107) (lf 133605361361107)) (lf 68727597867093) (lf 3473789)))) (node (node (node (node (lf 1409359877) (lf 1080969471201927232) (lf 1409359877) (lf 1409359877)) (node (lf 15637749927) (lf 1135001672419639340) (lf 15637749927) (lf 15637749927)) (node (lf 7852499029) (lf 909801896486043656) (lf 7852499029) (lf 7852499029)) (lf 16980549845)) (node (node (lf 95118293049483) (lf 864783491727163416) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548437) (lf 9150512907644345892928) (lf 1548437) (lf 1548437)) (node (lf 1810525) (lf 107763548586026) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 10537312389) (lf 1135024762163740696) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 801717705861644300) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 8560172053591711318066) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 778255) (lf 6715398561528040243240) (lf 778255) (lf 778255)) (node (lf 8634058124478159274122) (lf 945859282216828988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9298240007368016167084) (lf 3277145))) (node (node (node (lf 4765048839) (lf 981863889643962384) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 1116988373153349678) (lf 129205167022219) (lf 129205167022219)) (node (lf 134704470204565) (lf 97865930522636) (lf 134704470204565) (lf 134704470204565)) (lf 16577650871)) (node (node (lf 3154255887) (lf 1135001672419213336) (lf 3154255887) (lf 3154255887)) (node (lf 31339772715033) (lf 954876377143345230) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353243) (lf 120958225186866) (lf 16980353243) (lf 16980353243)) (lf 1007727)) (node (node (lf 1677893641) (lf 9297915703657241051164) (lf 1677893641) (lf 1677893641)) (node (lf 140750441922720) (lf 1004410478975811604) (lf 140750441922720) (lf 140750441922720)) (node (lf 7584161833) (lf 8560172059089269456956) (lf 7584161833) (lf 7584161833)) (lf 3162407)) (node (node (lf 2214830097) (lf 8855301938875533361192) (lf 2214830097) (lf 2214830097)) (node (lf 14832672909) (lf 1004418178912763974) (lf 14832672909) (lf 14832672909)) (lf 8855513644349823500462) (lf 3539297))) (node (node (node (lf 2751602697) (lf 9297933711458680799248) (lf 2751602697) (lf 2751602697)) (node (lf 15906218155) (lf 9150512902146787754038) (lf 15906218155) (lf 15906218155)) (node (lf 712789) (lf 8560136003903971360780) (lf 712789) (lf 712789)) (lf 140754200461544)) (node (node (lf 1224996691971768328) (lf 1080963973643681816) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9224227824150620029098) (lf 981902372954128470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 115461338054716) (lf 942181) (lf 942181)) (lf 1958111)) (node (node (lf 14698111115) (lf 837755299040804892) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 860290894329774122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315742795) (lf 3309875)) (node (node (lf 1417385) (lf 1116985074618466344) (lf 1417385) (lf 1417385)) (node (lf 1728595) (lf 1044957723861254236) (lf 1728595) (lf 1728595)) (lf 7986896947) (lf 3506545))) (node (node (node (lf 10403029131) (lf 783712100156669976) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 8855301948771138011194) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794649) (lf 990873288056438804) (lf 794649) (lf 794649)) (lf 68727732019293)) (node (node (lf 12013756563) (lf 1116998268757737496) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187757) (lf 666607518017028104) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852597349) (lf 134153707094086) (lf 7852597349) (lf 7852597349)) (lf 17249018097)) (node (node (lf 103914654638229) (lf 9298113862040845713436) (lf 103914654638229) (lf 103914654638229)) (node (lf 565257) (lf 14764728412) (lf 565257) (lf 565257)) (lf 68727060930605) (lf 3227973)) (node (node (lf 127005875364007) (lf 9297996777246626889772) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043744303020015894674) (lf 8560054936911655288840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13724936101522781798484) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 92363473354776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 9298023798844391161900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6241820755) (lf 108860778528776) (lf 6241820755) (lf 6241820755)) (lf 139104664576213)) (node (node (lf 13624369291) (lf 954848888546885656) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 9298113878533520130106) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 107763280150566) (lf 51133398278219) (lf 51133398278219)) (lf 68726792364093)) (node (node (lf 15944596496403) (lf 1117005965339246616) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953559213) (lf 1004410478170505224) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 120960372670546) (lf 15906709733) (lf 15906709733)) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 9298140883638609985564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175256455500754599946) (lf 16376127604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507057873069) (lf 3162443))) (node (node (node (lf 9463472261) (lf 1135043453861691427) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 9150404811357684154414) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045637) (lf 8560136001704948105224) (lf 64327672045637) (lf 64327672045637)) (lf 7986896951)) (node (node (lf 95118293082253) (lf 1116985074618007576) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258007) (lf 8855392024062220468288) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398294557) (lf 134151828045866) (lf 51133398294557) (lf 51133398294557)) (lf 139104664527069)) (node (node (lf 1237015) (lf 136347495694360) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 909804096918732812) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 891820483057057848) (lf 15638257831) (lf 15638257831)) (lf 3227925)) (node (node (lf 1564833) (lf 819747497601056808) (lf 1564833) (lf 1564833)) (node (lf 14832722117) (lf 1099000917242314812) (lf 14832722117) (lf 14832722117)) (lf 7584210991) (lf 3244381))) (node (node (node (lf 11208351879) (lf 6420169578360718196752) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422538) (lf 7084387493895012302902) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9003002017000365523092) (lf 111060070252556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131113)) (node (node (lf 11745239183) (lf 963865983540641816) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023577) (lf 1135020364117311566) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353181) (lf 13153894456) (lf 16980353181) (lf 16980353181)) (lf 2105591)) (node (node (lf 3959660571) (lf 9297933718055750565916) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 1044916484390510612) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 8560199080687033729084) (lf 136905372803301) (lf 136905372803301)) (lf 3309867)) (node (node (lf 6509830169) (lf 7896161319033439420456) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339945998) (lf 990902975072010314) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1657395039200723048) (lf 3342691))) (node (node (node (lf 756683911430455428) (lf 7822284257551779889168) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062952877763674252) (lf 963870382258569270) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510272537) (lf 9932570644) (lf 6510272537) (lf 6510272537)) (lf 16980599027)) (node (node (lf 10805715085) (lf 981886979388424216) (lf 10805715085) (lf 10805715085)) (node (lf 35738222026797) (lf 1135024762163822678) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 108864805060676) (lf 1925349) (lf 1925349)) (lf 8658067569)) (node (node (lf 51129237020685) (lf 7822284264148849655836) (lf 51129237020685) (lf 51129237020685)) (node (lf 963883583311200390) (lf 12819251250) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906726091) (lf 3506491)) (node (node (lf 1876141) (lf 783720899605282860) (lf 1876141) (lf 1876141)) (node (lf 102158438020456222141603906) (lf 5460866824533992112136) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577880275) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 117660831105048) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 9298113870836938735660) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995625029) (lf 127552476479496) (lf 51132995625029) (lf 51132995625029)) (lf 139104933028053)) (node (node (lf 15944059559941) (lf 1080949679992307736) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945163411) (lf 1080966172667281466) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 129753513033766) (lf 121510733439131) (lf 121510733439131)) (lf 114852565098911132447113276)) (node (node (lf 10182981046451145187346) (lf 116554675683352) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 139101174472877) (lf 1044957718224109576) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443613413) (lf 127558113624156) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 8117414157133615890572) (lf 9150666010240467468316) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14698537163) (lf 1044957721042681906) (lf 14698537163) (lf 14698537163)) (lf 16175177957) (lf 3359055))) (node (node (node (lf 10000375941) (lf 783705503086870544) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 9150512897748741242926) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510330785989) (lf 8707854069482969071624) (lf 121510330785989) (lf 121510330785989)) (lf 16712130791)) (node (node (lf 10537246853) (lf 837764092583575576) (lf 10537246853) (lf 10537246853)) (node (lf 1107989974220161190) (lf 981890278326222912) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057693) (lf 1062942977796014122) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345000124)) (node (node (lf 12282159251) (lf 1135043453861691416) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601592) (lf 1044957718492545036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 990902974870536248) (lf 16577781927) (lf 16577781927)) (lf 3424537)) (node (node (lf 1564827) (lf 7084387486198430908456) (lf 1564827) (lf 1564827)) (node (lf 1810629) (lf 945863680263340100) (lf 1810629) (lf 1810629)) (lf 16175194319) (lf 3318163))) (node (node (node (lf 13356032135) (lf 6715371526736136437776) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 7822284278442500816950) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164807) (lf 129751768203276) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554793)) (node (node (lf 13892706439) (lf 837769590141796376) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 981901273442500692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 14764703800) (lf 778331) (lf 778331)) (lf 2056439)) (node (node (lf 10537361555) (lf 6863008536317934354460) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 12819152934) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 9003002007648207601732) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457325)) (node (node (lf 10805813393) (lf 9298113868637915480104) (lf 10805813393) (lf 10805813393)) (node (lf 16040714439) (lf 1062972121162809418) (lf 16040714439) (lf 16040714439)) (lf 141303419347177) (lf 3309933))) (node (node (node (lf 92368641532038) (lf 954842292282884112) (lf 92368641532038) (lf 92368641532038)) (node (lf 11142328850567594819598) (lf 1116992771199860790) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794709) (lf 111060607123476) (lf 794709) (lf 794709)) (lf 16846315739)) (node (node (lf 5570207763) (lf 1135009369000722456) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860077) (lf 9298239996915272777818) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887)) (lf 8658034785)) (node (node (lf 85837127663781805736280084) (lf 9298023790048298139676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581701) (lf 13154115652) (lf 581701) (lf 581701)) (lf 16846250155) (lf 3408193)) (node (node (lf 56628003282983) (lf 7822239236948668891180) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410953392339) (lf 666607515399782408) (lf 120410953392339) (lf 120410953392339)) (lf 16309182643) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 138546787147800) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378440712) (lf 9298140892434703007788) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 46734814781461) (lf 8560090965708674318344) (lf 46734814781461) (lf 46734814781461)) (lf 16712114389)) (node (node (lf 9887652997285959254020) (lf 783718697226534936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466517) (lf 9298239979323086733370) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029675162) (lf 97867943788586) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067245757)) (node (node (lf 10537312403) (lf 117654187327512) (lf 10537312403) (lf 10537312403)) (node (lf 139100905906333) (lf 765688908842614796) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876165) (lf 134155988795496) (lf 1876165) (lf 1876165)) (lf 3293453)) (node (node (lf 221199) (lf 7084324435803647606824) (lf 221199) (lf 221199)) (node (lf 14698504331) (lf 1004410481660166204) (lf 14698504331) (lf 14698504331)) (lf 139104127590573) (lf 3162451))) (node (node (node (lf 1613957) (lf 927820693310210064) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 963865984212058158) (lf 129205167038635) (lf 129205167038635)) (node (lf 117112149942421) (lf 666609714423037964) (lf 117112149942421) (lf 117112149942421)) (lf 16577880247)) (node (node (lf 1171471) (lf 94564442800152) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 9150666030031676768320) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492374438441861148) (lf 107764085456946) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1056891)) (node (node (lf 14429905047) (lf 756690505747988508) (lf 14429905047) (lf 14429905047)) (node (lf 106115624304800) (lf 9932890132) (lf 106115624304800) (lf 106115624304800)) (node (lf 62129454227497) (lf 1062977062656868408) (lf 62129454227497) (lf 62129454227497)) (lf 3359007)) (node (node (lf 8191210140627507527822) (lf 9297996775047603634216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810573) (lf 1062957271447494724) (lf 1810573) (lf 1810573)) (lf 16040911055) (lf 3473761))) (node (node (node (lf 1140924421) (lf 6420241635954756255760) (lf 1140924421) (lf 1140924421)) (node (lf 11068532865973856059404) (lf 9150449851752004452406) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1108007568553951382) (lf 990868890009927692) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140754200477940)) (node (node (lf 1224988445433233416) (lf 963870381587218456) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 138001394393259) (lf 1135023662652194900) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 107764756545596) (lf 1827031) (lf 1827031)) (lf 2023663)) (node (node (lf 12550627475) (lf 9150404801462079504412) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 12819185706) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117024664621465768) (lf 9003002015344788996178) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506479)) (node (node (lf 319523) (lf 981877084186689576) (lf 319523) (lf 319523)) (node (lf 1695889) (lf 1062972121699680338) (lf 1695889) (lf 1695889)) (lf 1990771) (lf 3408241))) (node (node (node (lf 5033271307) (lf 9150666003643397701648) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260774) (lf 7600923351756606799930) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 696345) (lf 129752305074196) (lf 696345) (lf 696345)) (lf 16846119099)) (node (node (lf 14161191059) (lf 981890277923356696) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311901) (lf 1135043453861691488) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 120959567364166) (lf 1990851) (lf 1990851)) (lf 17249050873)) (node (node (lf 121506572230805) (lf 8043735265026314502172) (lf 121506572230805) (lf 121506572230805)) (node (lf 581641) (lf 13556768842) (lf 581641) (lf 581641)) (lf 68727060930667) (lf 3522881)) (node (node (lf 127005338443943) (lf 7822257251347178405932) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410819158163) (lf 93467615510536) (lf 120410819158163) (lf 120410819158163)) (lf 112434676557187077582389332) (lf 3506557)))) (node (node (node (node (lf 4630585349) (lf 116554675683363) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 9298239971626505338924) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241820693) (lf 990866690986672136) (lf 6241820693) (lf 6241820693)) (lf 16443547861)) (node (node (lf 10537246859) (lf 954855485616750616) (lf 10537246859) (lf 10537246859)) (node (lf 2007229) (lf 9298086860234290741312) (lf 2007229) (lf 2007229)) (node (lf 53332555817045) (lf 111062083518506) (lf 53332555817045) (lf 53332555817045)) (lf 141304224719069)) (node (node (lf 117108525670533) (lf 119853210615832) (lf 117108525670533) (lf 117108525670533)) (node (lf 516151) (lf 846753702135431180) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 990895278289027128) (lf 6912794663) (lf 6912794663)) (lf 3490065)) (node (node (lf 86441664369572614215221262) (lf 783718700582027304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663173) (lf 1004418178241675324) (lf 1663173) (lf 1663173)) (lf 1957999) (lf 3359067))) (node (node (node (lf 9597689991) (lf 79171279847440) (lf 9597689991) (lf 9597689991)) (node (lf 837765199746654346) (lf 1135002771931267118) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1098999269653364932) (lf 9395699724) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2039929)) (node (node (lf 5301739535) (lf 819750793317302296) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 963883576398102606) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 127555295051826) (lf 14832853149) (lf 14832853149)) (lf 1007711)) (node (node (lf 3825410069) (lf 7822194192156302082076) (lf 3825410069) (lf 3825410069)) (node (lf 565315) (lf 909808494965243924) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 7453376421863937851452) (lf 8121032745) (lf 8121032745)) (lf 3227943)) (node (node (lf 4362346525) (lf 9150449844055423057960) (lf 4362346525) (lf 4362346525)) (node (lf 15906414733) (lf 1044957722384859206) (lf 15906414733) (lf 15906414733)) (lf 1974385) (lf 3162467))) (node (node (node (lf 2751668233) (lf 783705506442493968) (lf 2751668233) (lf 2751668233)) (node (lf 130304812884139) (lf 954863183003811894) (lf 130304812884139) (lf 130304812884139)) (node (lf 8120885333) (lf 91269397528596) (lf 8120885333) (lf 8120885333)) (lf 2056315)) (node (node (lf 9731956877) (lf 1116992771199516696) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029082) (lf 9150566962934502342742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 120958896275516) (lf 942183) (lf 942183)) (lf 1958079)) (node (node (lf 14698373275) (lf 8855274910680699322396) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 882798991828877354) (lf 118211393151111) (lf 118211393151111)) (lf 7315742763) (lf 3424567)) (node (node (lf 15369347241) (lf 1134999473396383784) (lf 15369347241) (lf 15369347241)) (node (lf 50033618231379) (lf 1062970465587028060) (lf 50033618231379) (lf 50033618231379)) (lf 7718199347) (lf 3539313))) (node (node (node (lf 11476770955) (lf 819740897712504856) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9150449853951027707962) (lf 1466419) (lf 1466419)) (node (lf 8120967193) (lf 1062930883168108564) (lf 8120967193) (lf 8120967193)) (lf 68727732019261)) (node (node (lf 14161240211) (lf 1135012667535654936) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187741) (lf 860280996443275272) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 120959835799626) (lf 7047258181) (lf 7047258181)) (lf 17249018049)) (node (node (lf 121506840682645) (lf 963856088607408156) (lf 121506840682645) (lf 121506840682645)) (node (lf 7046995977) (lf 14967079004) (lf 7046995977) (lf 7046995977)) (lf 13429734148749317144620) (lf 3260741)) (node (node (lf 127005338427527) (lf 7600923344060025405484) (lf 127005338427527) (lf 127005338427527)) (node (lf 8929188018558074372242) (lf 97865662087176) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13724936103172250566740) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p23387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f0427147bf8f7e138a39dc7c709c51ce63e284e2833f1ce40cf47378e76067a386c737033d001e38680068e131c2400347058e0a001a724c3cb07390b3e18e82ce85a30c741684489899e12221e2c4d307890f2626983c8870f0d0c1c3438b86860e2a1c2c34307090fb61a283ec9c33086c70c4e33843a38ca716c3251c590d5e1a383569c47086c7114e11864a384270dc34d1c35391e0e58de09b771bd46dd4df18ac237c26ebc5ef1bad368619f8da09b2b0ca46ca4d8d864a363213bc32904ed09f6194827c87a713641e9449389aa124a1cec34b07390abe19382ae85670c9c15942b5864e0ad21fdc34d07f50b8e19282e285bb0c9416e42db864a0b6a201c34d08050ff61a683fc86d70d241b5445989ae116222bc4d708ad0ab619382ac85630c9c15842ff864a0bfa1b4c34906d10d961a4836486cf0d241b34401869a1002229c4d708a5115626b845486730c8c19c433786460cda24dc4d50935125e26a8496892b135424a449989aa12621b6c34906d938962888e249c2f0d3470b4d9d89ae36726d4c3271b511fa605b808d01d51cbe3f4872e8e571ebc39581108e831fa43a0475f8fd21d7a722ccd30d063352721c5b10ba9390602c8c009c7f01646014e3d9bda1f921b6c04f0a620db271dc0cd0192006271ccc7319be05946254e3785860adc43f43ff869a0ffa70cc02b1c3238d627281e89c67149c6ea8009041138c60df82e91c5f051c0b747358ef21cd2716c66d05b90d5e01683569aaf149c2aa445f88f211c422f8916934716b42d584f89133355c4d1889d057622624d1c2c70582268a6abc2c9057e0b144684d4f8a4e15423a2c5170e8932066408d4f082e355a70fc6c70d9e1aaa1ffc5ef07fd387670f8e1c92c329fc4b6896105ce2512715ccf318f2105c68643ff82020ffa714c8fd11da0b9c45d4e27869615c427c4a7f94fe281417489fa9c4b00c413281e885bf0c9416f4e238056010c0334e218abe01d4271822b0f8e1d263b587489c3f387c16182b91355387e4df82bd14ad387646f88a7056e23f26b0cd6b1ac20f7c5724e1b81ee100211dc291003208ec0ad82e09c33010c1044e1789aa135c1fd4e158a5e14ac3704e13845e0b72140c1db050129fe17682f314fd384633682de9b6f1be46db4e0f869a0ffa706c2b3026601b2705c3490a4a0da26c2c52704091d466c287509c1302f413742e1864a0b82703c3250cda0b82702c1530315380e2b88089048909ee194827a9bfb0c8c0e883369bf337e46fe4c39987231041268c4e9c0309dc6ffc5b90b6a13e26fec1d900ea08b26fdc8911086024445d4df99b061c4a631cc67027a30025fccbf9027a318a6fbc6cf0d8a196a6fac6e70d1537ce0118dee9be3076403c822c9bdf140c1a847818f5e1e026f6c7af0e5537ae16485fa8e230cfc0b38da10e2235c63c1872d8ed61cb23a2c03703d119e627684ef0cf11cfe13f810505451c762988d70828b1bec358412b83961bc426685a7064202f416587b10f6e1ff43ed87370ea21fec38e87d91bd209bc06c80db0b8a171c112851d007601d400d855f09f608b43a387450f5e1f9c38687c10e7e001c27181f10256189c0cf86c3028a197c1704de98b4e0c8405e826c9bcf1bec19d43338dd20c6c0e682f5066537962d3857d0b89378e37583309bc3133437884da9bbf074c19d4d818a0236026eec5db084a03b408882810eb21c8a6edcdc90dee1b826ecc07904551d663f587589baf04042014dd58a1a07a26ddc31b1b75374e22d846712290a3e00c8d73051e0ac26e8c50d1b9f096c6e1c03103d136f618d86f11b7a370c3b68dcd8ffa1d426e5c7b30e631fcc398478f8de213342d283c90b8e36143c74dc98cd2199c27c433d86461bfc19e4dc786460cf26e2c5a70b8d370e2d381ed04dd370626681cd1b76136c6dfc7750f731eec3dc4dbd863e0adc6ddc1cd066936e619286751b6f16ac37047ed818e063e0e980ea831b06340d0818e8e2310b407681128cbb1fb438846598cba1b1c32c4db58df21aaa6d9c6810b0136c6340842b0bf936be2ae857e9b5b157c127857e9b5716043e5c77d03031f9c3e540e38302038c05a4da78d0617f23a1cda70e851c2e38587e30bf936a631e813705611e1e3c38da78fd61dea6d2c011001601a26d1c0e500d136862828025085a0d426cfc41901de044a6cec63d026e115a394c7d30e51366e3c387eb0e25366632786510dc1365e0d281a304f61b5c1594d958b6209ea038c07f016901be038800900dd364e02582089b2315742c04d8f8282192c4214d8d8cea0b726c5c0f501e606da6c4c7590fd61f8213cc32904f11ad626c85bb07a51ace35986c50d69361e36185c70ff636163fe87d48f0b1fac3c347078e0e1e126c1c7eb0e85360634185808f371c2c3cd4d7f8e1e1d1a3c6c6e70b8d09d619482748e1f1c3c3c64d7d853a31aa39ec7eb0e7935ee1a383568eb71d6c3f387449af31edc6bbc7db0e3935d60988135003135ce099812f00310cee191833a9ae3013c10442ff85fe074419d419b8336065c33182d10d1a1d843fe87ee9adf0c6c1994d6d80c6019400c4d6b88e611c422d891a9ad3068c0d5818a9acf06940d6818a9acb1b34362815305bd358e023804b036d35866b0847108be2b726b0caeb08b62b7a6afc251049a30e26aec1cd0661) (q (ReplayFast.packedGroup 6 0x11a448b4f3588d612045724f339436120445b4f3188fa11ec23789129e5b11f423d8890928f1fb478e80c71e5925064a08a170946251a4a0c4a1095e2502797ce03093602140ac824509ea0062796c6c904f6010c795c02b00d903fe23e80fe9e53118c4504f278afa1a4248dc4a1112503fe23d8463123503ee07f80fb036d3c96016806c9e470fbc2294f218242061278fc18b1c0a05441224f1d83a6371a78dc00b002201b2546c6630cc22a3212ac0c703a63c440468f1515ee0bec184898b060e095278cc1d31e2f1c046e34f158616379a12aca1b05f2089454881470cc60b443b2874f04aa15f41ec8af29e27074c0638f1184f21b246e34f0f806202d2786c30b06713c2e0a982e09e1305541ca84989df324bc2508920815f13140578ef9003139560658e549e0f05f46c54f0585a23b9c6b74f0385a23b9e3b1876e8e97169c173822704aa1d2c3a78dcd0ee609b40c98e6a9ccb0734732448b8cca122a2acc1470cca128c1688ee702e1155e2ab84e50ab135e605f81bd1d5203666bc80d89e0303340fd827a9dff0fbc22b41f1807607c21fbc3f708813bbe2dd8eee9dfb3b9c0b74efb8f221eda77cc14f0232061a77bc197059d3bd609b84588337089c0cd4ef3844a38825f3c6e917cd3bc671d827a9ddb3bb41f786cf092d0d2e1a6834b09293bbe068827a9dcb089c6f48ee505a13bb61f7849508ae0e5c6ba4eeb872e057424c4ee98dce06f42be80911bc53b6e6e386c70d923b6a773c7330ecd3b963b187529dc71cd43454ee1805e02d276fc23104f13b7618e87610e1a0b3c093827f05610f1e1e483c70a363adc1c54edb83e609ec0d982b29db30fbc6ce4ed78a62013c1b54ea385fa3a8a76ac22f1c4303447104007800e1d1a769c2f31d913b46296836a9ce319ac7384ecf887a35ea766c1cd1cbd3b2e3d087b29d9335bc0b88ea78e661dd2751cea7045e0cec0d081a51d453a0e3688e829bbf1c046ef4ec7829e05446b64e9f828e3a7a762c14f02a2006274fc2f11d3d379e0e98de68e4314f402e87209d871b1c36786b09d8316043e8c7190fa13afe31a86e09d7b16a41e345e98bd21b8275dc1d10e020cea75cc5a904d93ade38787389d6b01140344eb38cea0b82758c3ef092e1b3c22b4eaf844a15d41334ead85ee1bac6b74eab817a0362754c4af0dd2136a753c22f0d8a1b2417081ad1d053a963db87d91aee1ec46e680bd0b4e37143f8821301b53a8e74186d105c13a860a38e9f8cc60b4274ec56904813a6e2898d7a9d331bac74bcd6f0d1a3a563f1876e9d27089c1684e9180b6036a747c1551ce102be057811f030d3a063798e809d1b09d413d85b504893a2e6b982b29d1303041e440a3895e028a730c6770935028e0e080911c8e39843db81971aee036204cc0a30132006272ec5a51cb93a1e05e8e699ade39a406c4e85818e3a0e11782789d0339b473fce570b891cd639a87f89cfb053433282d0891705342454be797ce136a73dc527040d39e67348d6e9cef055424c4e75829212a4739c661091539c61c784989cc307047304e558726022a400c6631002169c11387d51b9a1d8472a826c8337198c346819b0fde37341364e6f871e1ae60af867709311726085816e8b87172435c85c29cdb06fc735c6f31add39a638f87749ccf031c13c4e658dea35ba30cc5950c321aaa731c16718e939867238dcb02e1397e37a8d6f1b7f36fc26d4e5d817e0f1a72dc7d90b8d39660a381709caf1ddc3ef4e55832e0b42729c1490cc20f7c2444e518b4a171a727c4db1c9b1ee43ee4e4b8b6209e2710c5bb04f1387628585250aa91c8606d87210b8d384e2868d569c1b19842444be78d1a1f8c3d947499c8e35e406d473b8e921cea02cc05901222f9a704c1d11b8d380601f8041036d37be00387389bcb141c2a84de381b21714390c7210fbd019e01380b50022019a6eec0bf01b5376620a8c6a9b832fa4608824f17ed328e6268d15049e328a6dbc7d90b8936ce2d882768ed31da43de4db18ec20b3a6cbc68b0a021a32095c325025535860ec8e20851f0c9c1474d5d864e383244cc45f1ac1200e1948e0083b7076c6ee48018dce37923ffc5011b611ff62808db28ff70c6c6e047f38cd236da3f8c3211c111fae1948e128fcf226470e47db8636378a3ddc33f1bdd1c4601287108f5f15846ec47a3834e365a071c02701c50cd618d833484db0c84136422d83b208b2115c1d904550e361a1838c89b7133426d41f183ae07c2137c32104dd0e261a1838885530c7c154426b864209aa141c1db05051de618d8d5c86630c6c198432f86360cba196c31b06590d4619f835087d70d141f5435d86820d721f3c34507cd0fa61a283e88917133c24543c789a60f1a39bc7790e6d1dde3bc87768ed31de43b447218ef21c820cfc7bb033d1cce3dd87328f271eec3c9476b8f761e8a38fc7bb0e3d1c663b58718800f1ebc00347ab8f5e1eaa38bc7af0e2d1f663ed87d88f231f6c3c847558fb61d523a7c7db0e9d1f8e3f987f08f431fcc3d047638fe61d8a3a6c7f30e991f0e3fe87c28e1b1ff4386479f8ffa1e7a3b0c7fd0ec11f4e3e987e28f531f4c3d4479d8fa61e723d3c7e70f4d1e263f387888f7f1fac3df47058fd61c123cbc7eb0f2d1b0e40086c28f8f1ffc36147c590061b0a3e1c7fb0d85138e3e184e28f83) (ReplayFast.packedGroup 6 0x236c45186190b120ac4159828911b307e427c46ef97ba1b2c36c83ad0caa2f945c988d90dde239e32589268ddf135444581a903621364250849f1df2242448a86ef0242061c0c4808d01520b94184884511fe072c05f8e6891b3135436586d9075a19545f28b930c9624821d6cbdd09aa0eb446c888b9116239c48f84af1245239e25184a91251236626a861d0c12385c5e98407121a243c2518886875b2e4c5ee86d3036a1b2c0d481b10db2135446c8ba30676062c0c4812105363e9415882df17a6239c35883ad1796101c243890c91cf13547dd88f711ce0bac49148d9836a1b6426a8315052a0c241588fbb123e236447b8923057612ac490861712193eee26a8fbb125223e446d84a50576243c30b89269f77128424f88ff11c2245415d86171df13ee626b89170d961b6432d80fe9ecb3d943c14eb981823ae27dbc1c11c9b393426d4fb58b2217527d9c4d709aa12842558ac895c3135c26a8acd093e2b827d8cfa717a53ebe72d83349f5b1bc47238e4d9c9a171a7d5c6f3065d396e72d87729f53010c0364fa589ae13547d24fa78bca385a7d2c0f707f93e8e1a68dd69f4301141b34f9f92fa25de25089769f3b19dc0af82e09f370bdc17888e29d2f1bac3308e968aff140c2bf491b860a3842445c88b123622327ccc43506ad3e5e37e865a9f2b13841f647298e521c527c9c1651b3d3e3e03b80949f0b01dc2ae83889ecb1cb40884f63846a056c16d4f5b8902262a764cead1c4b1c343b64da7837e3b226d1c0f10bbe0fb25b2c00505052d862af858096bb009c6d149fd85ee27f25adc1130e521dfc1a84b3381ee049257fc4f30c4129fe24383ec89bf137c14047cb9f1e1f3c2c042298f960a4c11482971f263dac5b68b3516f22dac6d38f8f0fc908a614c8b8716da08a45c1470584b63d8a114cf9316323e142f98f6b064a1b3436d83231c4a099414b829304522ccc5b08b5b16ba009421680ef0e0a367c088813b15fe088432a8b650c9229fa382c7290efe3682114cb6916d60994712833f0be60c9436686db06462cd45bc8025085a17640778229044219545c0864914fe17ec71e811284532cd45a781d7064e0ca4580803b027604447b287231eb61c144568229117d3e4e3e5850516d91f2e14c8b868aff0d443e5857e9f1f1e046d04f898a0e3e22030c03b027601826d3c4190bb2369a7bbc2bb058e22fa7a4c6490bf51ff62af87fc96e701dc243838a969f3e3c5c08b4f1e923ddc5b9837916011c5e3e787171f0136f60608dbc9f231f9c5b44f8f969e0c9c194821d1b093e362218d7a9f1718fc2a74f898ba2153a7c3c2c1058e27b271ac3270652080c0048327065238d41024f8584ba3d727a4c21b1e913e0e3e985fa9f0301d404a42478ae202241234f7f8ac20e227bec47f15b9288e27e8a229ef7119c5754f7990620aec41a4a238bb6288a7bbc32706523dd6298804f04153dce022836a9ee301e42b0838a9edf01dc04b4da3808a368a511c647084a17ea460ca23058223027b6c5e50c413dae1928327052304042f782909ed3296416088fe9ecf2adc1608a549ecb0c94194832311c6230411388b09ec70c941948f529ec300dc28b8d7a9ebf28144f682c1116127ce50282b913e53d7619283291d391d762ed80ed1eb60a043ae87591bda1f8408882c70bf53d6e15d82b91eb537ae2ed80ed1eba0a043ae87591bda1f846f581109ebb0af415f8f5b822238f42fd4f598fa2025a7abc075012d3b3e01a8ece9eab142c6bd4f5380fe08fa7a8c52506d50fae2ef80f107d53b3e2898ece9e9f00d46bd4f4d8a260d5a7a5c5db0bf53d2619383290086080a7a3c6f3039239a22f6c6fd0a9a17522f4c5ed0bd13d16331868c9dbf006471d8ede9e8709e413d823303ee13e27a0c7050e46044275ec0c11d793cfe36386d70ba93cbe05481cf03153c460af8677092d3b6e37b860f0cad3a8606180c50031394e0a38e198cc60b3a640c6e90942136a4a3c30d06751d9e0e9833c8e9f0be41138ea0814b074c06380a51e21199667c837319dd095617d8336814b074c4a3807f014a095419b455980be308212bcd7300320a1c158425585f60c1c12284e71b9d0296052847d014a251c03f81d3066e0c1c17d80c71b8e1b2413d81f506120b9437f86cb0d8a08940468f150646078412a825711223864497425580fe0c1c17d824509ea0c241728225011a0c8c0f0829f053a006412b83b7076603ec2ac84471c32221c44585f5093e3202052c94700fe074c6e38337060e031c364827b05f607d436586c5064609540528257848a13d400c80fb1e5d09560e98dc70dfe0cdc191894704aa01fc3808309060e031c364827b03ee0bec12283d709ea07d417286cb0d8e1b8c76d8225011a3c547a080a5076e0ecc00c83691b1603ec14f84470cca3cf479f8ea108a61d9c3b2874f0ed6095c2be8ae915a62b8c72987c78952129c56b4665931a25544c4898112ba25e42be831f0c4a05342fa84cf0cca0b443b087630fde1f1c34485a5158d3d064fc8a1d1432250c4f88a15063a19947508625099e1d8c3e385a507ae282270cc1c1095e3aa43d887b30ec21cc475081710292239a2acc923112623bc0e08558928f031c0e987ed128e3b6c6e383370d920c1c70c827a9e7f12044944f3d890223a279dc43109353ce679a89271e6f))) (q (ReplayFast.packedGroup 6 0x6ec4b4434588be3cc41a2502f8a0e407a36fc4f1205d1b7636f86d10dba1b24825407d80fa01ec0db404980920da24eac9dd08c62752826c085036d412e70a820aa09314842958222a08f0a1448d904583560ac256ac47d08ee2b52821c3050481410600a8124a07f00441b440cd802203347464071806201c20a7c315029d40f630486ae9fd714a47f5503b8a42154a81cc4ef09e616f281bc1a308ad053e05484c71e5e05440a78d6d1f9940d6263859117c9081e15882af0266081a819c15b048540c61f884568e6b12c439a502f89ea16f2816c5630b3940ae0a9830320530a1416f502781524096262818ca0471b4436484c30d5d408614986ac9dfb394c17881471df9407e290854e9bdf185c32b45b78b6e37ba80ec28d05bd0a260f98288a03700bc092428985120aba80cc3f11f0f115c229813506d10d361a6834908a527ce7c389f2a02f0d342f784f88f4707cc3d1501585120ac2809c47d141940466ba8458a01f17d4345500d897a1262805c08304851cd6345873502dd402617b89429cef055425f84988983130473b5007850a36a275dc3091d75401625183c8a0071b2436b86549cb311f42408af294e70b1c15c8a729b7f07041768e588ef31bd46df8778942711ac5094d358d0e1a0c69a435d8a3e0d72800c137056530a618c8c289fff06fc17b87da8f431e843b74ffd86d2033413a4fc39fda013c7e14ffb82ae35b27fcc2af0fcd3fde14982b09feb0b2447d4ff3914a26f415c89a89fe314fc61040b580fa02d24e5c8a5139611cc4ed4ad9897a1aaa23cc47912562b642398af29fdf057c1714fed809e081a23cc479124a11c4488447988fe11e45694fe7835a3f9c13a4ed389760fbc21f43459da62b520bcc009068902d60bc80b49fd70f3c0278368909b213402f882c9fd30aec4564fe785aa02147464fe585aa09127f1c4c508913f860d980ea9fbf005405a4fdd89861aaa7edc0451c153f660638fd7839e02a40754fd582a60b7a7e9c2c911613f4606382749f9f26f44f082c711493f360d081ad01d53f2e0e781849f9301141b44fc793c60bd44de4fc58bb603b41414fc38b763df27e0c1cf01d53e56076828095bf106456f4f439bfe3d0a6b0c24f1ac10a3e27b828e9e9313f47a44061841e0182793c6e71e4d200617788009d0f07247434ae58a423e5222fc45f15c903660e580d894ff104c53f4f9380423e4a7d9c02306a12b867d98ae08f8f128c3e34eab83923aaa051c2f90145397e0e58e5e9f7f093c7df4f9985e639b2206c40508193c262898f989ca70bc47294ead897e3c22754c1bf1d593a3e0e08ea89ce312f47384df3897e3a3a19fc33f1be51ebe0ec87ae8ef31bd43bc4fbb80563eea7dfc0750abe08aa77ac63d1de93ef629085230dc1251e0e889469df701fc03d82788793136c77d83c89f7708846ea4f9f8cde3e7a7dcc04d06cd3ec60d581a3030d3e7e0aa83f9097e125a7cac5630a0e13e27bec52906d13dee02481b69ecb11bc23e88389e6f3cdc56b847712513cde237847d12293cd60e780c5036d3be61a485311b91203e40784f89da718fc79a8f369ad71e9c3cc4ae59ad6249c6b5846115c9391e1878de69bdf16cc27c40d9817a03647234dd783821bd476947fb8dea1fea6cfc57d0dce17125f2c6c90da21aaa329c6f70ca52f8e30b8658881b1034212842317723e9c5d84bdd85760ae44934bd78eee36ea140c5db050129fe0778a7e97a73e7c4bc4bcf890e3e545b94bcb880a3d825dfc04304363caa5dac4190bf52d4e03f824296932f3c2438bd695df2bbc4c84b2f88623e9a577caef09462bd2587c37b16e122662b482448ffb10cc7d2444d81a616fc1ed43e38ad2167201cc03907c62ed201cc3b311321ff421a8bd3007210f45a4813d161e2d4c5df844d08722f7426b81a903622cbc0c38167172711f44bf48998ffa0f8c5da851311320f8c5da87fd00723d34587813b17252b7e2ec86191b3d1ff61f18bb515be1ff41cf8bca8ffb1ff41d78bdc8ffb00e42438bd30ffa2d2409f8b928e131c243c48f8495bf00e436584d70db213543298be31ef62b7a5f1c4d709aa11b47be4ba38bb617f25c7c7870f7500062ae87990f361e243bf838b00021eea5a9c4d709b23e82385c70b0efd0f8e77c83e291333d3c5a447fd886e3e921f1c36f177d0f8612787fc877713544be8ad109462b5a1d6c4d509b20e9e044857107390d1e0128f651b410d1600880b4807300e41a28fb10db21b2c01c865b11310d1601c86cb0db23eec3298b4911323e945e94039875a3ee426b84d9171e0d1c21d8439085e0ef41dd83a716922f945d18bd3165e2f8c5e583e1068a0f8c226802100ee15742808bbf06da0d941b38b530a3200e40eb8dee971f3ee42318fbc87c3135c26a83e10bb62f4c6eb8b8e9f7b3ef436c86cb0ca63ee423489269f7b2ed41d68fb908622f4c2268bbf1df3135c26c837d06ce011458748999f72135c26a88991df13eee5f28fb90d961b6432984251df3244c232890e9747135448f8fb90d961b643298ba29cd3128447b4e179d2a1a225d1c46512411bbe08886199c7a17f21d6cbdd0da61b2c36c84d517260eb432a86ef0d561abc18a830b0c322e8c49084a311212e8e5c983ad0c962f9230cc6d3036a1b2c36c84d5111a204448f892711f2129c15d82c5121e) (q (ReplayFast.packedGroup 6 0x1d4e2a385411b91064617382270de6169c0c8826d0326065c78241918ea637343b1876d05a2064473541158a8615246e4410f8de639fc1974003822a000c08750778a4a154a7dbc6f11f6d24ce1758932a0c3059c0b58c689cc7398c626504b85860adc46d49af926a270417889ae93230bac4c85045a0fa4182374c6f10dd22ae2818cab509522aba80acae915ea12a44c450018a7a170a030c01d00c13fb60c190769fbb18d48184f0d8df63c32798c63720290a2631b82889d1316a474444c18cd61302776c63d20013ab62988fec869719cc756434986963bb2007c00f1e620c4c7ee908b06921b4436486d71e3642dc356861d005601b4022901106893f7636886c90a42411482586ac9f8733448628cc69e633cc47e18fdca097186c82550458b964112862c37119913f0e0078fc30691430e16182c512254306325864d1a2d42fe006801300d93f0e0158fc2a027404c45950bd8a42142c2a95079a0f210842118c78842f085c3a08770a177011479250b9954a259c2518aa2a16f0d24007802b0b363f0a85ac1ab092d41962598e2b8f4e1df26ecd0651bb238aa7e1c51103d13a367468c79084e31aa746c42b085233ca1a4c00f0dae3a341a485cd1fd242d47f08fc305661f9c109ccd11802321410990229f871b5c7f485b10b5a3f0c82c852aa16b0c2c6ef50b3858a249a858c0c701d514ae2958204a15f08bc83750ad94a60af447c50ab94aa0af447d4ff998c20b34632473b8ac21cec3d74e4f8de2393c2e24349801e3fe40f3903b06261b44364908b06921ab4854c61d2131395e72b9096a14f0a1471650a588c22742851cc0119a2084c6424ff9801e3fe4850c521207b14342a94ff986923c547fc800f0e8a3a3436b908b1fc20ac43f3909ca0432fa41be8c429337265c44a82c713353fe636886c9053240821a4cff9001e41141d886650ac61b4436483490a5216541da903d09f127ce14e844892bb25744f9509f876a1aba846ce571cd53fe6007904521163c5484686d7213e0a4c7fc509f801e41141d8909d99a2426e663837f1801424e29f853d125542360079045076214ac7e186649caf395c8494f7f80f23dfa841ca01127e0ba44fb507f9a3210b463b507999e610946355077805e10cc59950659c5610642168ceaa09718442aa4e8d87721b443648e8d076e1aac824c6112131411629090438a0e154a332c665181e301c1b88c048ccb19941bc837f19cd40e630d860913451d961748764a06726ec49b82e9136539363788e4c93ab2754234847b13a140be1798e80a047408c23d847d114d408e451848113b93fa63088652801f003c7988fdd9d1a4262469c2bb11a53cc636486d7211117be2f790449d83157c12780751d8202524f9c9f312d13a3636886c90c3a3f7272dccc719920dcc6004d5f9abe33e41b78cee9abf0dd41bd8ce6994b303c1be8cee97bb326c1278ce295ab092c6af8ca488bf41fc22f4a4d8de6396c73649f394f60bb45014765828e369a3aac1e100311b7e1608a4c8b7b27cc7f488ba84e709cc83c44798eca1d5475c445fa0ba117a139c2c720c9053e29c85c6802f2f7483b82c711b5003e36886c90b3616f42dc85bb018e0ed400780651f92053c00b82730c22422c357821f060a3a32139c0170dae41c20a7c5bd0b2a1b2436b8dff0c12195c36483b50b2a16f46ff814f0dae0a242dd85b91e3a09cc196d083211909ce36886c90c121abc17285910aea167c36b80ff1f0e0fc41398f3115aa40cc4934273a0fe0cb43b987d9212611e2007c5bd018e0ee41d183b50b223f347f0800f205e1844364902f0dae195a007c5bb0b2a1b5c845822304e6412c04586df1bfe003c83846df8da21b2430486af060a166c2dd86d71d1a412c84a45bd8b3616442b186d10dae0ee40f083d720721b7c2de8ae50a52422c1da83a32092038407f907108b2114c00a8eeb03561004045861d2086408a84ccf3115aa243c23a8926a12f1bcc19a509588b203fa849c6f30b8937666ec8c70a12329b415c8924a11f3964492508d91fa11f45595083890211ec47c495da10625741738942a1171b2436b86110ca942263088656a10f11f445d50859cae39aa841c2f305d227e246cc1372002405446c5033858e0aec8414e119c5a40cc708508388f6236a840c47b1e6541fe82e81c5037e223283ed07d05d60bdc4ae507d95260ba44c6507b8cc205242548488a0f3255c15c88908ed33a3c3b48e9ea0ef2f74537507582420632839c1212049172625885c8a0e3404407f506f86020b82836c59709f10516187859b09860512822c10108013de6183833886bb0a1482282de807b00f41ae486b804e01a2431c86b1ef20b1c160886290d721ac42182b910c90f2637483c8a0d7172c81750698976100c2224ad589022b5251cc467147111b623f846d146d03de07b843ea0cf0c4408b8184a0cb220c15d887ea0c708d40454ffb82b63fea198c6f3066141864b48a7b05e22ad2154c12905513d9e46e82bb11f529ce5398f66a0bf0fcc22b505d839a07040e38882a0b7416c1bd83811845416e69e837d184d416677a80fea0af142480f50558a16407a829c1cf014e03aa828c52906c93f860d18fe0826703140998050a09f2ae44b582f114f9412e0278f7c9e731b4436486070d5903fe07f8f38a0230d34808445f91f2) (ReplayFast.packedGroup 6 0x3a9409551af843a08228b2c285055e0ab43679164a35b1b3c3628656a1131bdc84451ab853e0a840c651a98d9e1ab28d3c61d0d6546960078e66a34702fc2d28720a3430bec80e4f798dfe3de219dc1a10d8a0cea8cfcf0d0b39434e0ee90d2a33b0bc47a2434d8c620d3235ac0d10d69466e27284ef0a8245428ccc307203927361ea910288eb27344ee84751391273623d846f1399465602291951ef9111e26184469efb3bbc7be827aa32f0a148ab519587ae440a8c9c6150cb10ad614282b4a0c7056c831519185d63d128c7c3d71fb53cae0228f2a97cf12bc0e08be69ee714b43188f72a31b0a7c133434989760d22827c5630aca1b8254bcdff09f215a413c4991862206322f8c6c50be1257e827899112be0bdc54b499185d226428c5c1011b3946260d286c904f1417e318905ea30f1b5c364865a8c1b180430684f8a30b090c11f856f05bd45e63188456a0d313cc8bc5037a0d211225b2c6c7206d23ce05188f2845b0b345b2822ca3073dfc6bf87ae86db3ab438e8e211b520db28c0c0c704f545fe01580689bc319840a48de0a2fb070425184da95ab0b9456a8c38909b213402e805b112945ee68c8c51049e329a171c67505c545e61198802a2ef0a646d451758a2a07a28b9c54721e545c627784e90a9d45be1048d85008e09e273cc1c905e6024473c516d85d239b272bc2b91cad3b2e0a382f102e137860e084a31bc23b2c244516b83ba3d7a8b3c6171af53afe2138fb28e6f135c75f4193993232d41668cc481bb29cc49540d781ae064c06e431f863e04a439b516583560b7a781c6eb029212a46d3480d817e3d1a2f6c3b90d61066e1748e6d028e3c0a051c19b1072028c44f916b1166458c4438091121e06f402e80dd1aee1edc74791668147459448986ff06720c1c051891122ca244c40685ed077245b2406c8b3033620e440691651226028c4889163110e02442a6890f0b5e400c4808d79122a183430089a2a2db22cc0cd883922ca244c051891122c6221c048890f0bda16441da8915095e312a051c0a3116645ae1839165122645a637f83388147066c41c9163110e243c05191679e1a24528b2c63f2131407638083388b5319c480e43c98b520f2278ac30f2215066e0e9819b1166377e18383368337029478a8ddf1222379c0cd89149e2b3c54462822705f6239278ad1651e2a24528b2d1651166458c443916711ca1da4487516783a60bf419b51659e3224440cdc57d22c6221c17c86e703a6029446283370b4e243c17d84af033623928b1c3091bf945860e8830d066d413611f80832099457e3088658a2bb15142a584f89ebf16f47af4d5b8a0613fc2828d5a9feb0b147fa4ab792560b0c55b515b89da139c2a751599dea3ab477651578c660ac2143c2870559455636882dea2a73b140c25151934617527a0c1d7007604ec7a0514f8042059404b514d87963f6a2dec32b0b79452e0e281c9107d162e2c586ac990b0adc0f68c84a0c3418461a8169188145260198dd48e531ca4088506d89ae13648a0410f8dd615f4836810ea28f17641f651458e021752309cead01a2440a301c6130c0613e28a1c2951b5145062928364a27f179421a8620a27b12f4775415982ba056289dcba1172a10a459c5139853e0a6416f513783a60cda848ce951add0e6e89984f90736126278bc1a51e2d3b8e0af867705bd18d68488ab087f312c477185c882b3056400c4395a2660fe427c839509250fe61fc86351f0d44d6240891e9cc3057c73051338cde19cc27c504180164102898c5230c6a13e2897c035086e35ea896c78700f144ae0148eb4a25344642b0c1670f160e363d484b480f3134c26780790ac20e32893c4d1099a2a2450882ef15cd443688d910d224144960098124a233134c2679118a24710b40015121899e133488e511f899e13442ec83e69ad7133c26885d90822447c6b583e6a23f133c2668681082212ca88ec6810965446e26984cf0aba0e1288cc077070d445e1108f2aa22b059c8888d6b0969444e0b384b4a223133c26880ef07d1443e1c3910d8f0a1e92862c4c72189442e37d8338871715741c5473b895e0bdc72f41d983b21cea3bcc1cd0ef13aae19386330dc1058e0df85a70de602f46e287dd149a1c7c0cf81631d55442637990e6a207013c8815107862a1aca882c5470a8213e26b1cd6304152b7e0b38adea20714c41b451018c721162064c0c904ed43fe27684e70aa917ae1b78c068bcf17ac2f386e08193032412250fd9c161494024804f1b2943ee2f185e10dc143e60e490f785ea35ba87ac5070a9d43ce317862d09f141b635e86888b17162c83650f18dfe3822877cf8f1b363e12876c6f70d5543ae228804d06d543a631884589e170c0c78550e78b4e02f439050e59a26106c6794ca5994a438e1c0837b1809438629686e08ea303043a850df9f7a153a86ecccf21b7334c3408cd4a1b3006471d804304f5435e0e4908ca1ab07246b747518b4e17143a8826e829f1bb40a750d38b3a0f0257fc50f15fe1672868c4ef0a9d433e2d2908c9cf339e406e50cd89de0122746ce8d19da344c2168c72a19710a467550c989ca13b42ce50c799da341c20b8c72a18b0c5c2cd86b2a0cf06940d680a71f96419c08e8ea0a16f1b4436285d4a117187483ec4c30d653c16059818c9cff18443b1c3130d65)))) (q (q (ReplayFast.packedGroup 6 0x3eec1248095089a36ba3fec2f70ef11b4e3698b708db313bc27485528d97147c3df44d7965e2ef2206c4e90aa1102e0968b7f081a102c5dc8b4d08121ff45ec440b881a04b45bf842108162cf43fe8bb080731b6401c86cb0cae135a4b8c5db054a3e546c48f48807325c47b0803892e304b45bf843900710eee09683b716fd00e61dd80388da704b41d78b7e80732c3c01c906d16120df45d5425f8a1e097a26bc4d701fd17b636584d70db2196c07f44d58f0a1e5c5e743479b421dec3ac80ed0bb63e542828da1068e1dfc1608f828997149c8d744078282222a1efc3d900dd04b626b80ff0d9604b436c8dee87770ddc1b78b06875b149c2a9425f8ad21aa412f859c86170e2c002914686132b9c23e891c85ff14e429e893a836311f4822418f8156063a096c12d09ae0d12096c1b10c2204b20dac009224906c636586d3093a04b40d886aa825b04b417f81b507750bfe26a84a705fe127c252898c85ff13542538987095626020d8c1b106160bfc7d2841d169a10a4184430b8822103c184c3b117710bfe5ec842707622ec20d8c575025a127436986cb09aa13640da83bb0d5e164417281b112f225c44bd85a5239a0c2c85c41b185fe128c26a84d703610bfe2ba812d036a0eec36986cb093a1abc2c88ad309b22af42d282e506163a0455241b5825a13540da897712f106d626a84af09522b3a0d4c0bf0b4a15f46f1412d875a0f7c7d3812d083e101c5a1412d89ae13540d4812d159e06c65648467121906a617f831509ae2b5c6e98acc825b0f7c17f81b503521b6414a82b106060c2424e81b1075a061c05482e509ae132c26c84a110de2a945428abd1596297c48781c306361bac86a814d017e04b471243df8d96135c36c865706890eb614e82ff893a06a40d884d5031602cc2f682ff075a0f7c50784a114150f7e255849f142d0eb62f682ff15c2116c0d8849d0352062c0c485ed05fe2b841d683df0942374a1efc6cb09aa2b4417a8e0915450eb67d284d5173e0ecc1d283b9172e2e6c5d2840f090e00045688da30d022e2c14d8ba685ff06c424e81a9031602cc26a8b49075a0bfc1d983a5172e473c5cd43ad89ae13545088a1507be283217fc5ed1692474436982f505de474c24384a505fe2a141d68f0aa3a71b2c26a91d2969317b424e81a9036206247d2818b01662e7c8ea83b3074a0ee45d88b490d0e2b5c21382a117b1475636584d5142a2bb417a91d39c122aba17fc1b1093a06a40c580b3141a1b2c5cd82ef05ea2a1417f8aa4a3a3135c26a8ae715da0f7c56b45ed893a06a40d8818b0da61b2c2f651cf890e103c56751cd839a42328e5c4c30c1e387a7cdd1c50cad0a267cd888105d6220a143c1f3051207840f18287239337fc778458f8b0a163c27c4e7f8b3639fa8e3c5890b2a43ca8e2c6150c0a13e2749ce93118a11fc5194e9388e211cc465422d8bb61404341855f0bfa1f846c1875904591c2e28284270d021c2c3dd426d84da1af474951c38c62195a23cc22708f21d3a7bdc5070b3901360268f7aa053057c33b8301205147060e780a9098a3b167628186a37f033c00c519b85e63b323a4c1cb0e910fb607783ec80a3149c29280510031438680185d4952f149c28486511b3243ec2b784f88a5314a4870434d869a2a5a306c34d0c1945ce1a6919a9de30d34778515d869a45ca834c34d20d1454e1a6915c8c070d343014395869a0e522c5c34d0b150e6e1a6839aa2670d348995131869a44c28a8c34d22a105661a68158a20b0d348a950d9869a4362762c34d1d89419e1a69066822b0d3408a4753869a1d4a879c34d21e53a2e1a68e8aa0730d348824ffb869a40e246cc34d11b11d561a687549e870d347fd4ec7869a3b1a2dbc34d0b6d2b961a68ae49dbf0d3476f4ea1869a3a8274ac34d1e85095e1a68256815f0d340574dff869a37fa04cc34d0131268e1a689a284770d3411d4803869a200a6edc34d1bb537261a68dc89ae70d346b94d75869a35d26b6c34d1ad900661a6801889f30d3427c468f9d2a1a3a840c63f21011ade37586b6a3231bac8c844f18b4e13c2781c2f71e0544260e49108a03318b480c500d8cd6403275fc5051d7d452e0e6914a850f04bc14346e98dea1ba2853c305214d38ee1a68e3a84e70cac13945c98376172280cc4ef20310a3e31b828ea37b169c61351bb8f263a2287cc6eb21f146e62578ecca36f073472750cf8a7a41860e282c3184d3bf6162853b184d37ae0e490ce8d6f0bac86a46918dce15f4344468f8d221adc3474b53827e3bf2256c0250a0a37aa16fc2df05b615bc5a944a7894e12c42568aec9c73418471c4faf838206fc0de8868984f1bcc7d74379984e308c1bc8d3c984f0dcc1b88c269a4f0de469351b580d2088a8d9cc1b06e23082696c37306fe34b28d8c3d307b53b2636886ae9c5f0c6c0a48ec8904b18cc15948238ef6368240ac6cf0d5d20460e29096901f003c8c040a7839e029c85844f785e238ba19dc2db06760b72275c0b3132103c62ef80f0869b13dc23184f7069a13aa27bc34d2362208a27ac35b1d1113c637985c6869b0d34278847d09022092278c34d102211ec40a44eb89ee13ac27a84f108fa203a8d8c46b10213b9e0df814902dd3a9633086eb0d15369e7738e528eb702446d342838c660aba078c0f1059a0a0c3ad8df08257) (q (ReplayFast.packedGroup 6 0xbdc43d4fd388c611f445a4dad9c2e35ba38bc7171b593cce36790b897b32f6450282c311752f661628fd2932f42048438f32932b265c44a82b9132916b62d585ad17b11b965a786e485db29e41768966892b056424a44d5882613528f6c1ab011635ca52cc50f0c4127064e082bd14b12bbe82788f8942f285c57751eb921a243c2508914a36b0e046034f31914626ec15c89a6934b26e415c89a4987713640924a81826e3cc427c4987826246d224fc49f130d25be78d907092c730ec1268c52873b13942778620810f021c0ac839c92b32a044b1895905de25ba8f4c0ff217a1552859d0b311f1479e66b837d1805479637e91731e7e175432a91e38b564712657c23f1e322c1a654cca904a2092c6574ca99a46093c6544fef85263fba81fc241047e139c00581e885af127476642d585ae40fc1928529207e0b540264c3986fe30425eecc3f19a609446624ad595aa2f7461c42b5826e18f415a496385ce0bd44b151e18512224a540c2f305f20bb4540503f848208fc276903ea3bf1be43564b8396ae09345c151dd989a094468a51db876219928ecc0e901ca3b1c790420ba202082a644cc9d1886093c67845198a32147428d83691911475e64c8cd3049e30fa8eac3051131474e0e1884a909f0b24160884e9fcb02147f24f299e52228a8e8ceef07b5473e2b984f8a07b149c81e51b587e611528d7c8c908da28f28c5c9b30cc6277a8bac50d1b85451e2228dd90145449604083d2a1f7141c87a90c90d461a6457050e18c624222577c0c3015d260e57784af0942260a86fc6d70d92195a86ac6710cea454a868d18b1b5142f62929100a17315cc8984d898236006260fc13d183d1ffe6c487fea0771b3c81d50a58df23ed2836c1310205413e23188f4a09b2c242ce42d78ade0b5a81dc5730c6d396672c892b08f624927f7c6771fdd3c660088f18a01f36a476b42d785ae09027f4c6fd21c11a960e781868d371a6c3524fcb8c6e135a7b4c32904ee09e40238f688413011c1044fbd8c663fa27d3c6f715453e968e286549f4716c419486fd21e6135a7c3c2b913593da637282088e6f159433884f88c731cdc31c84f88817102c550c8f31542119c55244619ed22aea205c40b08e611845564eab94a63aac5594f83838e20d27c0c60d20053df670183c09ecf050409f8bf28d4b1a9426b4aa789860f02530c01322fd18ee55389110572298231bc63b0c6e13e21abc61706ad3d261aa80189e6b0edc2244f258242470278cc01502713c2e2f384f89e0f1a6435184d69d570b0447c4e2585f223fa70acdc91bb53826007902c9a4335b4750808a944f3484326864b1a99186651382b91195044e30c81129a7707848da4c25a1e619521bcc379184a34ea690cd250c8e3482700cfcd1f9537e66ed86cf1fd1378e3368dda80ff01fc16f823e9a7f0d041a18d3e8bd314441f142ab83d62d3c2f482ab161213e26edc6111ba71bdc3564c7f9a7234cc2158c7e9b7b1b3c36286549b7336e417a82f312f936e655582f912cd368e02291031ef930966a1837f1849366687986e09b171a745664d63805a3ad26aec5251f11311680e83390dfe153a5ecd1c5200521ae022886a979f3e5c32c850f21e52f0e340868719c92ef66fc8f8097770dd46224bb98b4a293224bc159092d2ec63b38f190aad2eae899849289c7138c1484ba7802621aa0edc13f03b529ce07c813881bb29cc7b380dc94bb2a7415c8a5c974b0c1c89b43e9904a0acc291854e8717333c0b38c3e8087088402140058f0a1e5c1c5800507d12e7e6ba845497371b6c3668656972718c47c34309861211ac231888d12520bdc47c430997262e6c17b8308973723d423e8aac97272e4c4444b979b2a42f413d4b8b88d62b9a5bfd1cb0dc1010e021806e83b70a940ed4b75a266126253fcb4f03ae2e0c5ba8b7b170e0c2c5bc44d581de059c01084d50e46044a481c5d914fd010e792802d0086004c1ec90bd1de2142c2a985231fb601042ab90e901d20cf46ae890314ce246647c88db11463214464490394ce118c4818919118e228447a8dbd11ad299e235847d146e299c4e88c8515592dc650e87c188fa22f2271c6b91f450c2e280855d0686121c2ec87c109c61e243cd830a8e5300843948f8e969b05641cb808a96930e5c24a4b4382b6055e0ab801880d7142c5a1802d073e0f5c1e980cf00d52d0e2d7903a967b3e742f74b2fa2624042592c50720ed1136258844c961f012c02381b685b30b640db4a97805645d22f1c085036d17863108a970bc2178c2e685d309ad2a5e8688620807300e454b4529807214a2584c039209d2c1e01c904c95c300e486f407d807201f22f3c0390bcd2b3601c90fa959300e46b14aa380723aaa50bc0391e69282e01c8fbc8bd300e42f449c780723c1a07dc03901f525de01c8e008fe700e43f946e580723852370c0391bb51b4e01c8d988bdb00e46dc44d98072362a26bc0390dc106de01c81b6889b1b94807440b91f2116c47a44098812102c4e48467138d102e23990a48813227c450845b11450eee8798656809b00e40268368825b00e4349869d0b12385427c40398da60dbc2f686d3007204b45bf84d91fb610241dd8b2507420ed45dd8bc300ee113419f44098da60d3c0968b7f0816102426b444d8da6140c011803909b21e0c3be87190302) (ReplayFast.packedGroup 6 0xb0c52849b98a2a370a4dac01f004a2fba4b1c50d0aae2bbc55b8f7a91431d14347cc010bff0df466345518a1215422fcc57d125d13762b6856f0da51366654896318b111ce6ed86cf2111102626c901a866717fc26e85f8853740dc0068dd4821f408c0878bd7136a228432c85f30c2e18442048f1b0c6215f432d86ff0536227c44e84ab06660bd4347429b8c22185c78d8473028204fc4d2829b137122860878bd7136a14d423189bd114211bc318889f2112185c45486571fea1bfc3ef903b113926f623e8bd6936b272c452861708ce46b486f8b9b13a618c484484d713c61bfc7f989bd1f8e401c76c8da9066626d454689d904fe1db40a68db097af043c4518141027e2f5c32c86170c2210244ef86310cb61bfc79889bb053736a48a182f505362fc25ebc10f114604fc0a089db15de11dc23589c913a2185c31890890cae277c7bd86ff0afa2fcc79889bb0242401c17a8c28821f2f5c32c85f30c2e184420489cb0c62196c37f8d891e36043c44e847313713626451847713912f5e29a8d8908c611f445288a108de18c444f90890c2e22a432b8ff50dfe1f7c5eb889c9b1314d445189db08ee11ac4e489d10c2e18c432b90890dfe277c4dd81c5212e32063b987d91fe9048e0918d888e93128464087490f62065c3cf8e0ca11709fc6d4410f9b761dbc3f1810e9b271c746c990e8a0ef017c60050699b3a1c7422984550a5e364a81dc77706653fd62be85c29f9f45641018ead040a04d48804c2198420e041be87451a513086610874506f630627e5c50b20ed3ea62be88fa9b73031c8054a7992f22a941748a84893f129c255849e92cf2aac2578966927313cc49c4a019402488455582f114f1280691082f705d22a1a245c3131f5108ee542848b159d03e607c823a927f36e45078a0105ee24fa528c2bd14a13ea62cd908a9f23056424d40fd8dae40ea07cc0f901f9284e15e8a74916b0c9c7c846558db61b3432a430d861a0632234c469142622ea234c469090222d2795c50f16121a4c2ce4f1b939e11cc4544c7198d6103c63843f789760fda72bc16718d9251e37f894699071af474c4c258dee309255bd0f3211127b637b86ae938306941e94995864e3f2a4bdc2c3056e23824a4c95312ce221c4bd8e57129124f649e89b687bf10b41a341fd846607f21abc63304ad09c60db8271104901b64f6899480d701b485d806b07be19648c983568817102c4d243df80da0f7c0379137060e1d1246bcfcf1fea2ada1efc06d217601ac83487e719a20dd4664406d87be01b43b3806e80db0f7c0378f1d0d8e00ac03644ad9906321c62f84ad19210f7e1ef89c12142461c46b4aef89da139c2a949c19e5647d48c783df0aae42fc78d802b222e14347d490d90082154c874882509de18bc577861713812bbe84489c1206e04841848aeea31f463c03751f5998e47d41b78cc8a3eb011488b4f2b9e56357a46bc06f01c248643f383d71abe01146d1915906cd116e1498ad48817102c204904b05860adc22d88d693db47d44f682bd116148a6672842518d13b8e1238ee3074d1036277840c87eb0fd45d55227895e221a4d2c9a512de293c15e88f2a44b3354633842d198d47f6237847712312bbe5338aef1232118c76691fd095e2222911ccd706de3362872d22321c904060808291046a0062911c421083a33b2910c95b12fa0bac4b3497592f225d42338886927313a42ce42ff85fe263c29f8938a43f4304668864719a948766ff827aa43712bc4965219998e485e1bd8cd083fb07f427c5215999a30fc6658ccf09aa319a905c6371d1541a685d90589aff1ebc6bf8f70a0cf0a1416e412d8b2a04b2717c1bf1c5d395e0e28e569c130f6470444ad885a12b282fc4e720d139463798e509f370c4483348d98c7a23625a4cf9b16d119c6338920a80e3096c038406b80d6010a2f4c25d0bd105760ae8b48826304c482f46e583d61b927a0c01d1e810fe60dd83f882c70c6c0b14e2f899e38ba72bc5a71cad043e17a810ea36f16948db475b85e61d6a0ecc34303b1394629e8e5097b336a40fe9016940b2514502499b97b2266a909cd73056142ce90990b305860b2455952139376277416388a29d5718dc1594017802e3aaa908c929057229c2907c2b914bd47fe55589150572299207ec0fd036d26be1618289135d3e6e5a7820f1601270653389c108de24624d2c9a5113d3e1e64288d69b5f3e3c3e88dae9543150437e915d1f3525be161896e93832a842048a6712df0adc46a49358622419c829406d80da01144b74933926a24ca4dbc9c111fd26be16191ff11dd24f67c388a8926b26bc17b82e9136d24ce49e89331269483614582daa4170a3416e4e1795ae2a141758aa48fb71bac70b87daa413304c1be8cf2a40f23e42358aac92ff2234235897ea40b35d422b52039346473a900c47d08de23ca8efc75323bd47fe17491e0a3fb118c48e51fba20614947768364a3f309fc72951f781d203840db46398c72135a8b9c6fd22e522be45788b08d63130c37c86b0a01340245015081a10222c28f8cef51fa73f4c8f888b6a3eb0b0c15b88aca3e7404c2378477116d27d617889f486b30d647444945928a0bdc51049fd85d227f28f8cfd308d628428f7c6d10d6122be45e82eb115d40268048a1ca1730bac4fc5087822e047400c5081917a))) (q (q (ReplayFast.packedGroup 6 0x1b1c5278ed092ff25fc7ba45eb97e60df42f54bf3980a0ddc6734a3996da0df458040f7887e03dc201497f9c4225fc88184e51ff9231e2188f6c88db46bc23688c7119511b68d7846d14712b86349869d15c103de07b844897e338ec13a4205840a2bda463c46508fe231a5f7cceb19e610446764bd7a18e104c8654b7f9dae36747ba4b49882a33724bfce212206200c8668274911325fc23e846311112cf675682030a56011c1e9405185b606ac0284ab7925e12bc44847c58b4e1f12550c0cb237d29d63648ec8902b191c199417f8d8e20520bbc17f02ee06da4abc95714ea0bc45244a8d811635d247ec8fd125e0bdc4484a73941637922cbc5971b921aba533c6c7149d298e552897905ee2b5a252c98d094a2602528c3a32361293e36786d70c7128d636786d70db618e24f1c29b0e3a1ad2148cb3d0521276633a9066937b25e4048886e92eb0a844ba497b92f640224dbc2f71d9925ee4bd8ab505f225a24bdc2f505e626324bac29d0d65258e1a58f9f09f11ab60768f408bc7372435640519ec60b6c0d680508107020c2f1493d801a3f7a03ec07d1dc1238e49e88e3110524f61798e24927728d41138a868b0f161c69691b29267298c15c8aa88c5f0b041638a4e822b04546da43298c5e0ca2498cd351a721a1469949198dd636b247ad211156922d645a88b691cf287455a82e71525238e17a8892916b280c15c89f0826f18bc09b48a199ca338c3a1c68119bd1ac6499805f051118f603d91248c6f310c1278c9c8c5b31dc630824f1869184e19188b4849730fc64c824b198916ae048827384e6254444182c112d9161e6948d27183115fe011857e88c30abc15686370366159c8f6440b836647b2177c2f905e6118216cc93b058224c216bc7431be1084e53982d8837b06f441f420783960704414420589522baa01cc039040a084c11182068427153402c85871541081e02c8587179d081601c8207040a17441114205840a0162103c2070446084a103c5d1007300e4111854d040e00e4111854d05de0cb407f8eed2132102c172868f053a0a7c00b82d70891102e124832d21321a3c00b847b08fa479c17a8e29125e19b435842ef8072088c2a682070d1e00e4111854d1d76407414e84d904920f64786829f07aa4824473847b1e5a37ec49788431af2241a103c1dd132d0406903847d209d012e4b188ff05de238a01cc0391e7e3e5c103805901fe42647e790690b620fc41f9810108b2012c0f28ede8203184c38e81e70201081e01c8f3f1f2e0164103820581fe3bb4102420780723cfc7cb8212840b46643f3410183fa392a01cc059020245cc01c81eb169e173410289d30c9e102c0f282991142081a0d8c6171ec100e601c81010dfa01645508f7920be25d4316863d13a2299c48c8463118e3e1c47a4039820245cc02c81b10b9a081430b8f61036204048b980590b9a00e4102c6fd235a195c551915d127a081201cc1eb169e00e420591771dae396a0d8c05902022a8482f8f790dfa06c44e886311dda195c30b91fd046f272423e889e8363040455085ab00b23de42a3917316921a3c7b083b316fe0e7c30b91ad0ae6096411b8cc520e606c414449758c660a0c14c8656820301648cc81010fce03fc7098eec8203016487f909901fe14340f285551aae47a489885251dda06ac0d981351aea114c72d83b3086a10dc1cf808b04b2040415148a18b623c04450493d8466102a450c257002a3b7a426c5b11de118f63188dee8c5b269423784771e62412c47c45cf8a163d3a144c28923c223fc17488ee8b1f26dc4bd893c89b327646314365a2060d92138c52507a504de367862d2405016602c88a0810b1964036c61723e5016602c8fd323e6265c31886170cae1bf4042806d22ea14342a9852522023f844268c00810b01644cb91f30c2e3f4c31886570dfa2bbc37f8b9b0a4e3f3c6c9855323e247ec80381370a163884122808504e20f5c08781d480db18c477686570dfe01b222dca0b09f10d9677683651f7214b4159429b8b760a6a194c63106d50a6e068827c80b30164450410f898a0484224405980b203fc1948dd5001245248ba850d0e8a016408784d91c6a149c7198e7b20d236a414d845a89b33bb426c85d10d1e2b548bd89d90526192c4de88a68653016408780ff0a1a355c3a283290d1d13662e884d886533bb419487e7234240fa26cc29f203a0d1c3f3837d1801102e293916e853716c42e7829b1e150ca67768d951e2e1f9a14dc5b10b9e15942b48b090c7a3da202cc10f09b2016430b829f05363e5c3188633203a102a14dc059053e18546e18605021e1bf43278aa10bda0a6c56a84dd065240fa14dc5410b1d016626c810f0dfa0f6432c91ad21be195c551862d0c6227443a28dd522ea4524006829b0816383c8788dd9228e25d423e813f08d6016443944d9821e2da44f1829f1372308437e864f15422c2426e84d893c71d1437e86590cae15046ea863100120dac72d49d19e5211f423589d092c70bd417388ee821f043c450c74519492206440880110f912b631b82ae821f45d44b1810f0e8a14341a3837d06de154c2928c06868f33c466b82511885043e450810f0e8a0a7414f829320f240f4256820f180a304c5f6834717fd27660a0813f17d9274e26e91c49397142c1d649bd9b82083c256446788ce) (ReplayFast.packedGroup 6 0x384412d826504c2023402891631ef23c3419d8d4f01e2055c116828905920afc43f88dd1062236c06c88be85130a2446588431256224449380d9895e0362144c2bd10ca255c71f422d85b227742578289045a278442a80d913410a2644b88a501b220aa116c2c1109e267406c89a882af055c45489ad058227920abc157142624ba0abc2c9057e2382078ccc519aa334c0c9868311de2a4c23f8a9880a3079c13282a104c2096c7088297016601441db876280a301ac01780510b1e33146008cd51932334c65a822d080a049407a920d0d610146035802f011a03c40ab867105ba004c0288dbd0fce39144df40f1849210541de83ab1fda301c20880f100d630540a0828923cd104620886830dbd1056124802f082a1014599840f0752301c20886830e8510560358c1519662f0c3588ce28823342c20a841119e20ef468849bf980633146708ce5042a19244f089bf10aa1bcc743880d134238844e24e358dfa195a708c25b04ca0a840f38e11074a1bf409b86569c2307740f38261052e096c132806b203a00bc0508e1106da355c79f83b324261f9c2c34e1180d60ecc01c4b7b81fa484a36ac6551ebd1abe1db8b7b011a0ecc11482a10daa1b3414e86af16d21c145a78325064e2e1c5b38b5716d60a9416686851495380603580389a4b0ecc61c4d1f92c22daa498c9311a4a347c3408d2294d72bc41608a6a96b705a4214802516b52b86287845b15c104767008fcd1fc20472657c423083631ca433c86f1d9a219a5a1c0771eb1084e6578e111686084c8c24e2b82b21002703cb431c0d38962d291cc9c233c6404147eb9d061faa5dac5d9176937e630891de8bc7178c6fc421780be0714379853d042e37ea533ca6708a5102e20580fd0565383e1da8266875b08741d6428f883e05a4001421f843e01aa0fec1e703ca08c414781fc9c1b144408f4d8b8cc60bc45f34b0783ba01aa2f1c6f70a8a152c2f147538d8e46a218bc317016643141508b068d6b1d4c85b427d84fa1ad25b0c6ab16c219a4333915297df0ee40c64a5d9c560d42207cbef081e29725b0cdbd0d5528be7ab87d116c125562d285a7145d172e445820508fe0b044aa45839d8e01aa22dc6f90a121a4c2c185cb1b16116a702ceef21f91c466678c67187e331c65a871119a92a5e54b80588bc343542f041138bb603b40894e039f4e199c33491531f7937ee1618334928701ac02c487b90f611f44a14df1838e02f47484def86460c9c3f34da793be26cc49b8da71d5137961eb8d389bb34214278463587b218d26ebc22100d51a36375868c9bab1b248f74dd380de01626e1c5071b3243d261cc21d044200e2583c4c703192aee7f080eb018e2c1a50bd07f19e117c636385f08adf3f847e681cf142e3f02121cc3919e108fe121823f0ade3f520bbcd691c0a2c1a08ec1cf0316045c08e817692db194c6de91c71ba51cde86483e30e6d25164a28abb05f225b231cc6a30d3218e267cccf906ea46d26dad10108d136c622183af0889356e80690c916e935561db86b29aa7394c4754d518d0a2f0c68c4c339a221a0c68949f593ea281a618c01b00422fb2616c50109f6345a0bbcea102ed308e881866492a712bc4a94c17943214e450d4c15984630425fecd5b17fa354c2808d5097fb13ec27e8d5497f72fec1bd837d17fa30c4619822d182d2fee60a838117f630b2338cd8d0ce11f2e28087ca9b5b17ac7a88ca49b13128c6eb4a719a4e0f8a534d1cb1db509f676b827d053641424c9c6cf0d8a3caa4aaca7112aa12a45344945928a0bd4179899299f3303c1bb8cf8930b3c4470182450ce6124a338c67109f1026604c8fe0928325044c24d3da2963622615d14b1856070c4344d1d895212bc4eb41bd837606f2659ccdf1a26344465e822d194130ae8a58d8911f1308e5fb8c03182608b45ff4c15996634f25fdcc2b182a308c1168bfa9967354c68e8cb3045a35426cac01507e648126c9c1f31ddd18e62c486389b13072c7c14d7985ea3a626bacd051a26121c686440f884e103c68642779c96082413b48d391a623c2694c4cd09a2134c55f4d07951a43a266cc37519b104666b3811884af18cc69442018402095a463c8c70205055e16d8f6302ad301e6038ce494bb341c20a8d12858f412c856424d858e29720d4c6e7035108b6126822c9a431bac87b412b8de204aa5e9c0651a412d2636b8f328bc318cc7d2430b88220c2a252c5090bc1127e5e9849f094916862d085a30f7d261650e8a150952250a102c2051316264c25089849457102c75546df9692335a163c2c70dbd186630c8a2a9a9f0ce48c483369a73169451642d985b221e2546c1ab03662a324adc2e712b534d653a902c986f31ec0b58169186d054671c8272823f432449c834c8233054408f81190031081610284af09462bc2696c5671ef531ee63d8d1f02ce314a694c40b056127764ee89a70582228a693c5691c223a72103c1c7040d339e71d82799bfe09e265dcf0103f61b5c74540f1999a331464c8ccb01e232d251ac6c71469200e71e8332881b353c20688028e6f1cdc1704bd99dda2f646ce415182a2022a654cc4118d2336c66f84d519b92cf638e86b51679318e09e8be8985317642ed8cba83ff07fc76f4c2199b20ddc6014c079986343465380f11a092fc61188bf097e741045999204949f)) (q (ReplayFast.packedGroup 6 0x61478346d5830a47da34dc1850d351b4e0c290fa8d9b06146cc404d830a0132294c1850a511b2e0c28b088bcf06142f346af830a2b32353c18515911a360c28a0a8cab06144e340fb830a03ea328c18512ed19360c287f28c5f06143704613830a1b4a26bc18509ad06de0c281b688bb117423b846b1595117648b845d121d18360a48d88894f3bfc1f790b4894b0ecc65281850c1a129c0c284a48c1b14246e744dd830a129e26e860522a5127e24f87c7094e2b442578ace8b7b12bc0e08e8f1b963b2a064c0c9243914be71c8ad510f504b60c2812c8a3b256428e4489891225648f3448990f612248f3451d90f612264fe89f4883304ec63443bf9bfe399a100c52f04010056005801517e10ef625787fc875318c477f432785721f6a108c38f07a5083e106806b0422428c10a820f191908465fa8c0f0422428a192c2511b0106fe0c285070ca2193c2a28b090c1a41320b8c4a90cc205240df87750ede1ccc3b587e31dce05c473984890d1a03bc2be872886470c843e242e7845e0b6c0d687ea859b0edc70742bb859a18bc46a82bb11e50b364998912849b3cb47ad888c845304ec0b38002835f0d0c03b8708834f0934469890683130e7c1e9418596d206140d78b34830b06245c08dd71602069c0c28b87169e0c9c14b8b670c96050415288de835f06145c3864b03122e040d38def064e0c8c6eb81dd160204ec5a7832511be38a41528b6b05262d9a0d3cb9b030b06245c081a7030a142c01b9166834f06245c08b4f064a0c9c1918dd705322c045b381410c260a9446888cf03ba0a7c2de82e716d506260c48b67053206245b38297166a3dac5bc8b4f0a3a06145c384fd0c922ed420c87e51bda0a4c5b58f9316320ef41d483bf14fd06260c281891d9e06243578b4f054a084429a8185064a069c0d7832706462e1c32a864913560a747b081dd16d63c844b04189969e0a9459a85350d9a0c9c36d865b0c9a04fc46f4185969e0c940d381af064e0c8c5b688af16d206141148b1916ce1abc38282a5166a2d5c36588a1170e0a7c5b582cd148e07744f58b8305e60bd44a78a4b0d4e0622365c06b147106164578b6d030a0dfc5804185811a2da45a78325034e06bc19383230daa092445f88e105320a7c5b3818516d61b2c152895105ce253a470cb35011a2da4457853516da2d3c19281a7035e0c8c5c386550c9210b44b88b670526061468f48bf96d222bc29a8b4f064a0c9c191829705420a745b38b870caa2dac152864914920b9c52b46d5915e14d40358b69064e0c8c45f8b3503ba0a8436a48bf80d604145b488af16da2d3c0ee88bf053e0a4c5c388a116cd22fe04681a7035e22fa457c8af170122fe0c286cb10f522be6eb8a388d971b2c59a48a1885a25c2448ca610249045e00981171d8921fe61783811ab1219651a920490ab140c5ad484f884a04f400e86b08fa309442ae80771b021f448a7471780421c5a3a1c3c107aa0e9a38bc01d004a2faa377c5010d611b2e0b28b6a86830d0436546df932e18c47e9426f8b4e09ba358c0ed0bb61bba351d1d900d51a662e88bce8ce307146fd427d81a209f231cc00d1b290fd627783f48c0f34f461541bd838206f207cc3d901f104ae0e5812a8b2f00445a64533865626ba1fac4e907e910562cb86b2875b238c84042d987b203e46c68e2d0b390b060af867720dd0a361b28ef484373b1c7e64183a16e1be4355860722a103e60c1825d0a220f8c07c91d5001e1a8c34c85691fca3d7431c89951e3247da07cc183076a097428883e307460b0469a856907723d7407c82d9048103e6035806300ca05fc0748f1f1bce375c32c8db90cda3d0c48d90470b5203e48fb821309f2086c14b853302a2114490a41838a2209740c183e30ad236e4160833b03460eb474e8d27051a19b41d883b509f227b46528411a17a03fa1d6c56904ba01641f18e091eba203c0fb83d70762370c8818d5e830709747ae851107c63824182889900220ec40c185ea86770ee407542df957212bc4b542d980d6086c40742c9986e31ec62b816518f90b0616085e8848f3c4412384948583143c2b482c10c1213e2160c59b0a1e13bc34e86930dca0aac12f829914e10afe11180588557031c90e4289818e3a52138c45708aa14b41b44209a3262f8c6bd41d58a1a0eb20c1c5950b12293c783407f8a061c5a03ecda905563bb203dc26304ba353a033c1b305620822028c983202900be028807f02f200bc034805100fe0a74150818300ce0ecc35783b7087e01ec32c854522d2075403e90eb0bd501ee028807f00ce0ecc03d803907aa30e4611407b8772060c1d98051054201fc14e829700ce078c2028ee1010201ec03883db04e22fec82d4271a03e09c42a7406780ce0162105c33716ca0ce20c1c05100fe05ce8208ee0813f3dd4105407f82e6014414b829d013e0b7c03f818305420ee488381211ec237f487282bd150e2aac50782e705110af64508d5118650a2664d8cd719ca337c213893a845b29ac491417b919224a44748801116d033653282b91555012e02588ae813f01440bd86af02e6045c14b829d005e033404f8018819b2c3c06691551de1055e6ca86cf0dae15cc51a405183ba0142078ccdf197a0b3465040d999ae0dec670405183ce0a5c028825b04ca00bc1d280a116f5014614b806b0542) (ReplayFast.packedGroup 6 0x10ac886839f164d0b4e10f82cb05a62ca40398b31007a2e241d78d6b16550b4e01e84371ec200f210fc3b3007b0b2c5c482d3071a087c01e8b21176610ac0178b3a843f087c01ec37d0079087e16982cb00e62e245908bb706de2eca01ec2d3059601cc5c4803d16422edc5d9821f06df44341d28bac843f00f4169836f176500f65c48421084e0e34169803d043e00bc5a2421f80e60b4c5ef8025064a141201ec42700e62e24216802507c22c440398b89004a0f841c6837117c2087c5aa80270ab62f0401e87071045156e1c68eb486e3009c5c4802507c201cc1b88eb5178110b6213838d06f610b46eb802f15f910b60178b46884f2e241c682d3059601cc5988b2b15f6109c89087a50e0e1e1488d8b271c462c5401e8b2306f64534596438d885a0e342ad80e51605156e1658afb1bae12ce1bd8b2c885b0b4c5b78b89096610b42138b7c885b007c5c4842d064a0f84282c3a5178d0f8628283e0896701cc5c2442d97121414165807316622cac1f0ca5d22410e361658b2101ca2c12192cb8f22350b4e16583b716350b2e5c482d3064a0b2c011850106a21dfc3d49121071a2e241698325059614043c383a116ed0e361bd8bdb1bae0df458642cb864a0b4c5c4838d05960e7c1d78bc70d0244843d687ab0e5a1f941f08167102a2f246eb8b0b027a000a1f0c38d05960e7c1f08b3f086e3d821f0c2cb071a0c941698b8907c22f1488f87990f4e44841d78bc687c30e7c165c38d17120b4c5d682cb071a2eb419282d3171210b45d991210f4a1ea438387cd07c22d7c259838f09fb134c2668d2907de2af2259c0890ae2133c26683a71c920f5c5d48875007a2d4448f8e2300b62c12216c38d08590b2e5d78d6b05950e361928b8905a62dbc1d784d31f0a1e2c3d491210f36447c3e9850117a23d8421b8b450fa22e841498b8d1722192c7a54325971210141b7832508423d845d9432585a62e24210838d075e0c94216c3a117590c96269855d1f0a1e143e4829d064a2e521c6c421084a0ebc59d403d89a6134401e438593ae077450a436f883a2e22169c07305a62edc5e5836e848b01dc26984cf221e09121b7c07305a62edc1cf8bcd0a2e01dc03982d3176e2e2426984cf070e1e2c3cd87a9223e2f548978b4b048a0ebc5ef42d380e62e24282842106f61e1c5f08bcd06de2f048a6837d16210b2e1d08bb280e70b2c03983b10f460ee45c483b505a61414210878706f62cb41be8fbb15f50b4e26784cd16422cec5d9841d22321e2c3d484b502d60a745ca42cb80e60ec41d183b917122c9c5d68b3f05960ed45e342cb901e1a1414e8b9880e70ec41d187a307722e2426784cd00e60b2c5d6842d07190b2e5c483b90f460e8c1d88073096613f445988d5096613f403988b30ac1091626784cd222501ce26984cf099a2c84593842d076a3684595877b0efe1d643c287a900f20e1c1c284b5162e01cc2ad8169048a2c7c16582d31f8a2c72259c8dd119e2c845938b2d0a0e17441da8da116561dec3bf87850f5201e42598b170cf60f8a467c8dd099e13344678bad071b0ed46d08bc7071a1dfa46ec42d11ab10ac1da8bb2919f158428287868ac3133c26683b5223215845d9438d82ce0e32459c42d0f0d218e26784cd161644a4586480f899e133475f842720c91e1e88c87871f651ff66eb8afa8f470ee45c4825d16362d641d88b6f0f46109c1da8b7c8f4714143d183a316ed1e8e8968fb28967133c26684b28b0f01d403b8c9e899711f4231890a856f0834035893500b108de1ec90ab07b20b0c15b88dc83e7320487c40cd819a28c443180cd846e07cc06687fd09960c4c8d280f90b0e11cc8614587901e01ac1eb910307b23d840ea8586899707cc06380cd00d6414c11b87fd099611f448a8887119e26da265c4cb06560f64569890f14c639ac3b987d90586085c72881eb1dde2af211bc0cd046d07ce06681f3046d18ee2d28e8083e70f640f985ff922211f456941f38ffa132c80981f312de430c161853d0bfe24546408d208bff18cc84444cb839a071448741f38ffa425c3b987d909960f5c0f944cb8ffa425c3b987d908fa39441eb8abc83ef1f6472841f39ca2240208bc06b0bd503363fe88af03ba07cc08b80cd03ed12961bb8cc883ef30047b085fe82733d846524117819a3d346eb80c7232a3f0a066c32b019a0a1c45982bb05ea18448ff40cd819a045c26590b0822f0a1c19582bb0c0a185430884a5077d033614380e50996019403180c706560f6446282bb019a3b3430286150c223b1c23e849d243a06dc8f5811703ee258c09c44cb87b2073c3d180cd8be60cac45988c50c760aec73286110ede03343f18f271e6d07ce45790990cb2437c8c081f303ea132a459c9ef057222ca469c32b21060bcc4ad48d19f021b32066c32b119e0ae44a980cc919f489c48a48c5a41e243a457ca3110c711f446247fd90c61ff43b388ae917f07740359052915f23cc23e8aa4914315f47274863890223ca3fecaa9014a28ca096c60902591d8e7af85ab8b56218a064c1f70191084e2cd8762830b061410947f3830a30ea3f5c18515c104760c2811c81070614041445b830a116a3edc18514cd05de0c281768f8f06146e14409830a10223e2c185157515be0c2856e8e5306145394709830a274a382c18520991b860c289928db7))))) (q (q (q (ReplayFast.packedGroup 6 0x2dba0aac7eb0d26184a085cae50a1243d410f84f880f308746ab4073876600f626784cd007a05544c084d3158201cc3608195033a1aec1eb83d510ea2ba40488721070900f603c8073007a17cc35f84d3033206540ce86bb099a042c24e83a1076a12ec25e816b1cc2091412f8abd15ae074454283d707aa05944378ad30d161fdc3f787f50e3e1d843ec82d1044a38844578dc506fe036a12fc2cb166e09140b5807900e600f40b28417053e2e72122c16b021612f425d83b50742055403980790046134c266897312f226341c683d5131215f420d836f082e2f120b5c10b097a12ec1da83a102aa01e426984cd02d625cc4bc898d07aa10844c4416b807a042c25e84bb076a0e8424e807300f2008c2f986c10d7e1aec266816b09fa2b5c1ea8ad303a2059434587f50fb20914192878709fe1702122c03d053e2e620e8c2cb00e601e40118b3f064a2d2a0b5c10b091a123c01e85e5097a12ec0aa82cb099a0c9c28a829f2272188463491692089042e08583d90b7e0554165807900e6134c26784d1099a0f544b9886d012228242c9825f03a205ac19f857f0ef613843cb83e71682059c5e8416b83a2134c266815502160f544b9807307b221b4048816b059601e41a7803d0be61afc0cc81950d7644ec1228ac70e6a12c420b8bd0848b134c26683131411074603c834f0216134c1ea84cd02aa25cc03983d910da0244504816b059613f489d81d106262b1a0e8c4d3099a05544b9816b00f200f42f986bf0332065435d84230e69042e0aa8079069e00f40e88249021639bc1c783d70782143c3708d5b1dd6124c0d688990bca16dc1e9830d072e0fbc2278aff0e0a1bfc4ac831904890e5e12486bf033213442668a89224e21cc571827d1dca28da186c50f0d3a162429484f882170744124815500e6134c2668973120a0c341d1839704be093c08584fd130a2d62186c4d3099a07440aa8973120a05ac1248079069e00f42f986bf03321aec1e082450dc21aa42498ac707f213f2085c2cb02162cda0e8c1d101a60554165807300f2008c1a784d3099a0f5c4b98ac3141224140b5830d04be140c1f08ac71d82391c54d842709fa0c4c89d442789a613340aa89730d7e3c440cd8a8287c3134c266815512e605ac1658079069e00f42f986bf03321aec1fc84fd08822af2186c4d3099a05541eb897302d6241450480d3059601cc03c8023007a17cc35f81990d760e8c07c859b0b0e2b1c04a83f90e2613f43c2911907c107460aa8079069e00f426884cd03a20f6c1c783c10a1e0c3443d8a110dc205ac24982450bca0fbc3548a590b3a18c437f86ca861b0f6c1c781d102aa1b040ca819d0d761334183824502d6212c4c4872103ba24da122c2cb00f20d3c0398b9918d244ec1228ba082d70b2c039816502d62d120e8c15500f20d3c36084d3099a07445048a191406216c737838f12ba0f042ba90d684bf0b2c12f807283a307441c783da84bf2d2c0b38bde83a3055403c834f007a17cc35f86bb099a0f0435c85750b3641140e8825f15ea2ac434487f90eee3aa212fc6c11d0200f42f986c10d7e1aec2668ab50d1236dc3fa41d18d821334425898921ae25a20aac07300f2008c01e816103a20f5412f850f07460ed418681551ab609241b78b76861b00f412f82cb076a063435482e50aea07441ea83d70be61b0435f84cf0d761334574887515da435c3448aaf0fea0c343ec8d9f1429097e0e883d502c201e426784cd04be0e8425f84c7098a2ba45768acf0843108c20dc2cb00e601e40118b3f169615f41b7425f83a20b2c03c834f099e13347d883c107960e3c12f90e9226a2baa1c6c2cb00f2108c5a541d183a2133c26684d3158234a41658079069e0e841c683ef08810e3626684d3059607441d08079157a0e3420d8b44871b13342698abd064f108c03c41d1899e13342698ac102aa34a41658079069e00f42f986bf032a130456384bf078206340c3857505ca24140e8914315360c9c52d42d3a30228b212fc4cf09a21334694838f15b901e60398b6f00f200f476783af073e0b4c12f8f4d1e1210141c683e1899e13345e38b3f222a2f121c6d1190f161e6c59b824522222f4212fc3af1796097a169c03d1d9e2f6c5a383e11791097e01e8ecf07022bf41cf886280f32dbc1cf8b6f00e60b4c5bb803d1d9e2cdc01e84d3075e3d842028435048a2f4488887990f123e1403c8bdf16c6174412f42d396de0ebc1d8803d16de3b3c0398421167e2f1c5e68b9905a61e943cb838d1ec210d45e24421807a2dbc767807308422f7c5a28ba100420594128836e884300f45b78ecf00e644643c587a908422d2c1698b38884301cc5b783e1979609121c6c41322210dc628485d30c261a342aa436fa232366c7b742d3899e13340b58687096d0b2e150803c80e700f403982a1162501ce0398b2106f62cb40398b2106fa1ff2039c073080a00f421a8b2922221e643c4839f164e446c1d88b3080e701cc59084b31bae01cc590837d15f501ce0398b2b083e00f426884cd1e9a144c57d8377027a2c8c1cf8d7b164e0ec40048b310702446c596878b0a4a382c3ce83d51f16120a039c073075e2c82039c42300e5087e2b2861280e70ebc590802507422c9c1da8325166100f6165803d043e01cc1d78b2a80e70b2c10f82d3162601cc598803d1712) (q (ReplayFast.packedGroup 6 0x8d4841442b8a1a10a62928126884f10147468e1b081d055630483b10b2a16dc0aa8d5e83fb07ec0fe442183ba155a0bec4a5180105d60ba817d036d107e27684e7024d106e3468126882f3b344648dd912490bbe48e846312510bb67f090e8851f1094147868510050b8e3f28332830f421c0c3428b839e3b1211ac8d305d9058e6ec82e282671d44514412f82660266097809882bb251450241278aaa005c2a740c98766142c09380c9002e38740b18555006e3d842e983af0d1a148c838907d04ce08d433c815d07de03fa0b1c0c90b26049e06480170e8903262ab81dd0a16005c2a7852520aa10441d9839f075e049c06490750b9e0632093c33713820f6a064c01722b60ec41d786b30a16153c292852722e2415420883b30a6a032415e828b10f636d442e8a07143e27a4093816285172b545ee824122ca1d8c13982ef1881032613d81b322020d1401b80c91de2046c14582a288230ecc28583d91bae3f84208854e84ef148c84a4111803a0a9409d80ed022107c600e86ee82230444391873d0eb2137c0f84015802e0a44286806721fe15546ab81e50a4a005459780fe80cf105c2a0801704ee18cc71a87091c9636cc14c806684ef105c2a38541002e16c41ec82770e1246b47d182331ba5105e37e8e430b0a1a62204c92f1196200447643ff85ee46e212fc25f19aa0ebc1d9839f187e332c6338f09199e1354666425f875e17cc1d983b118ce097c5ee8c3f199e334c149802108561a040b38501022632d212fc39f07660ec466a8c6704be31646988021075e34cc63f81671ede1c543e98dd71a6e191c5118d1b052624c4199425f875e335428083b318ce30fc6678ccb0042059c340825e87f70a7c63c43f99ea61f121f0c3051bc50f2610689428423149434682110cf108f678e83da82b714740ad85a909f208f4759407d9dda07e403e439999b233821cac60b0c3e268a1c6c3b100710dce035866486e30c441334363802e0f646e942c7858e3cc2157c1f9055d0b8e30c8f77118109b60a3822704d90b3686a8df6852b15f46bc42919f760162138c5950b12234211cc0f91ccd06c60358c0e81cf0dcc63640df8dae1b2429083d90a1a153c32b81b11bae0f6482b82390522185c13880e701be02a4204429184720f643648f1d1bae415c0d8861104e202a405584d9075a0a7c8f342718c2e18442d9856d0ac615ac3648f1d0da21b5c7e68fe1078209c4264849b06c60a44171829f059a1222148c29505210d8e158828d07fd09c614f811c847f02a42b7423987b2415c29091c483630f6411c81b120a908e636b86c907b2195c82a422d940637644f341999bb2280a0c1c69b064902c611f822d0162005c8ba40b1876e0ecc0c183b90dfa0f6405980b1014245cc11c80170b9a08fc0cc864f06e21abc32685ed0ce6404430b8f7907f6127c14f802f218e2804911423f84720e9471a8547002e0ee46e8813684730ee47f4822d877245cc37e91e30ba9087e657841f18d5060e1ea910307660f64435803882ef14b41b18639003104d6626838117d100fe01f83d2816b02d41ea9103022b005c1ec821f1a7502d605a80171abd02d61d880370a2e426407f801707b23cfc85b83d507660e7c1d78183022a02d41f889a3228a04d427c920302ee358c881822282ef03fc8088459047208f47d883191c72093209ac01707b203fc79f8037026a40446d28cf8826b0f6400b80ff07aa0d8c02640b5802e0f6405a4115802e0f5479f83d9086e02d622b8453026a01368818d3a802f30e41cf80b5043a15342e885491872375c1ec8f61087610f408a81771c0a150c21b80ff071a3bb402685d307aa09c422b801116920a7419c81dd065a00bc14b8997057a08fc5ee822d049a16ac306801682ef3d8407f843b086e00dc1ec802f130e11542298b9f0fb621340d186c70d9e1b5c1cc8dc70ae60a7411c823d02ee265c4ac8c20816b153484c854d01fe34942a485430ba230e46eb8037043a136477685d3075e0f541cf83e1086a0fbc1f98115109a0f2405a8cd519a60e5466740b5865a03fc00b847b03ba02d4497899705ea3b321e4c3d91d76371c44581b9189630346678d131b1e192c06a8927125e241c465837707910f862a680ff043a3bb4692844307c20e5c14f833887c3349490a4397a3560a7c0a8439581fe02d4340847b12510e361ea8394809b06ac0d183d50099038e46382a2816b249c4978ab70942258c4904027804e369405a80e30ca22e9c00c426f9b9a1d8477b826e86471a4c34e845b0e5100f601e8322870b00f46c3431f807a0c7a0b1c03d02c50dbe01e8edc833f00f40cf434f807a1c3219fc03d0d850c9e01e87c2862b1a8434b84d68317062c30e83148327064c6338cc7199e10a44fb4315a092062a165c6090c3616da0c5c4c7220e0c545f79107062a062a10fc0450445062e53a817f03160ee46b383a307a60b2c32981212131062e0c583db043e1be408a90351f6904562e88114864b1bdc5b042cb8b12164429287c684bf2d0c6c842458d6a2a8a10fc3171285062e054818a83a32f5c63890c683170c540e784c71ace062c2c18fc0833b196484c41998a121abc27c419590ba016c45e40738a4a2e4c8a0403d807a01ca0b5d00f12fd00f601e83b9007a2e1416583a5166e2ddc0128325076e10a45be407380e6) (ReplayFast.packedGroup 6 0x3d1c74380d7017202ec1158057000d084e2ff86f3063621bc40f8821157a169440680bf149a0c9c03a85dd078d07ce8b6876d0ec2394c331876f0fc61dd439986f3039207cc3b284f71bea365c667808f0eb907e60e4831b14be2314094834f01aa050a0f9c26303ba436c4e482c3121d06460d48aa50bfe016c542886f12f245b43b687610eea1ccc0a38a790de618440f98a0d137a1d6c406849d157a0644876857506161d2c2dd88ae832317fc32f819103363bcc45741f38c22051c189859b0426376c24e865f1c621cfc167405b8656016c0ee8a0c80b70924506832b0bfe21bc0d48aa50de6243c02d8e7912f2054c18181f90316231456b857d03e60bd4691853523261cda195c5ff03522a94379886f0392272488491a3115e2af477781eb042e243a0d4c4f303522a1417d916883530cac47984ef09e6146c4578f79141a016c87889bd0bfe035c38d876112f2100c0d48f0d15ad06a60d48e9f1de62af228dd0f109e625e427785ff1e1a2b5c7bc80bd0b4e3ba450644f3865611f447944ef89de3de442c44efa1e221244378f0d10e20be42ff44cda1be195c8d6830b1c3d0d364378ee5141905be308866d060a427c6ed41098cc21bac0e2814905ee12a42638f03092604240b740518dee1844028834d213d0dbe1b7876c8927131c83d84871d2d0bbe177847d1715114e179824c889f02a403180650b060384229828b0caa2f4a01fc3b1007d100e0de820723a50e662858428869b19a433391531b790cee71088ae831f14f48de40b5816a017c02e8838816b214402d889e81473fbc18c407b9bae17aa01fc06b194a2c942f540099e1a01ec0c783d5016a028c03d818f00121444816859d0ace00fc1eb917e816b250c6ef830706721b240d2807b031e0f5c2c685990b26410c2668a51016a08461079022816b3ab438e8bd91dad01ee27284ed09de02d419d85b7128601ec8b486ff067a133417e81a5042101ee05a833b1286164c1eb84ef09ca155c811820f092606940b5807b1d5905ae2db8a50816b0024864816b01690cee4a1859312862e941ed418f86760ec44a1859307b6410c035818f0092199219dc3b102d63e240518fc91abd0ca61b48d5e82d705ac287854b0cb105ae19e81a50ece1bfc051851b0ace158c2c286cb1ee646c2004c30701460ce436491370b260e8c27e800922fd028e0ee83b106521c0437d86c90d8e0d34288833b076a05ac051433b869a0ec419486fb0e0243247c482bf0a220f8c3649137066e06840d283b907b63954528897f1dae013c868875482d70a7c4f940a3a1923e2415f83e3014644dc78981d3067606b40d98ff70d4d028e8648f89057e0f8c051829d052e0cdc0b5839881472bfc74684d901450d361d886ff0653371c0d281a11e3a0ce4288834d0a3613b427985670ac6161436583b514a218c45ba832900260a7c201829d09b2451a1a6c33904c6371c0d28f1d0a22148c27684f30ac6161420f86cb069a294415f804f06d6113c5bf45238a22467c2e8852187aa147e61180388a3713341ab851a899b1bfc266451b8dfe0eea10fccaf043e33b21abc357002e146c0ee90c88a373e24302810a86af005c3f5859b037d02b61d283d2813b02b404e8356824b17cc0924505898a141228cc5b521be16e430144e989d22292282c0b308a904260848d971b5d13a623e89da882b13a427786f7062638541da841483f7002400881fb1d1513fe5018ea9143913f6034803f07b506de0db80fb1c5513ee2918f8889cf169c846417f82fe0ed43a944df87b23962269ca3510ca18e41f891c883f30c0c8b28285205607e46b286750bc1134650c847d1171133e49585f911751336879865a898f3aa43d08e7489830b4473e866315d912de3408ade83eb00640fa8ef0896733bc6358cf3190e25c465b44b1801232ea1a0c1d7068101fe011807e842f0b0c10b400b8016165a1fdc6f30ce1055e14e83fa801b00340ab44a5849e28ba250c1cb0e9101fe127807e893736846b891228927098c19b448f9f3622fa246cc832119120e4528539114d116e75482f71d4e172222ac31120e90be617c81c1095e15f445086bd17cd0fd62d381c51022309c3ba8375237507860f0802b00b10f3e8078282879b11bc22e4399834a29421b3cdd70cb10c2e37b91c709ad06260c483da84db37343b0826c825f04bc4124205a1121bdc30883130d9e148c2c5412586220a8a07acccb1efe326204dc24b053e475c125829d01360ec4149871081370ed48eb40518c22178a021c6eb21223a92016cf6100a2010c5f1805100863d84016843d144e10ec21b809b177e0ec435980510086338467282bd19c6337c66e8519104e0c2c1cf8cda813701440218045073100b60288f61005a03d4022836506ce3f240bb8125204e026c89b825f075e0542092cd6301eb0144021839880a30144016839f07ae00fc034405187860ec47b086d70d920f3c1e685af1a7e03d41d985b7075e175c1fa8f391bae2efc32d812520e601446a48c5b1a82351464984fb0a3615747c281d71d6d04962eb8d3f07623d846a58c5d1a8e350c64a855d1f0a075c28f870f0e7214043058d4c80a3014429c820481eb0d4c7b040f39122049407a80f30da9114e7638f2e88831424093403f808a00fa1c9c3db07260f4a0c4caa1031110b621d8f4e846b))) (q (q (ReplayFast.packedGroup 6 0xf642ab8fcb0766008c17640e193a2036401183d9041a03845d889cb1f96155c7b08745091604bc15b820d046e0b1c2c790010fba1ee423e8e8f1c6e220a070c0d90762008c68a8215182103661d88cd2812704cc54d40898a7a408a043c50b00f10196285812680c7190432286490709001e03a80071f7d00b64bf8d5e80472c1c0168dd70cb2265c0318023005a03940708dd70136487c07f84df21320f5c146806515aa328c5df829d04ea36c4316895507de04fc49388cb120e24841ba86f10382030480240658aea002419681a705e618ea031c087049a021c84c806b00c601947924087805a0d9a041ce6911fd008e01183af01f200b46eb8f61243e19640418443053a1acc15e8af708fa24ba041c02d1bae487c32c808900463d842028bbf075e01ac031806501ca0384074843701f60a2c12f8d6d010603fc12684511c720a4c0498c731916021c689409397760dd472b408980463d841cf83af01f200b4035806300ca03946eb8d0f011210dc145808b9cc60932044cd171a2a343c3408d01092a110c684829d090e1acc578408792e232f2011c0f900d6018c03280e501c203a40438b070046331c6eb8cef005a33cc1d080e50c8e19644cb8347033a33c41ec8aa7099e04fc6be40238112008c6eb80e901c20394035806500c600b404383a1093a03e45fe80d301160d443bd87830f0a1c641bd8d151a0201dc7c28f8f0126487c32c819d09be2a9c2d2857d1f6e2bda045c4051bae00b40ce408981ca375c621837b1899021e1eb80f90782021c04483a70cde12444c2824703be0a22043c3d7078202241d3801901f6125a016c08b010e1874016909881170a64074808b031601ac03280e10c3a1fcc35480f900c6381c0ee8f0d076a143c1d8802d01ca2efc230839704960532045c0f90a1e00b4035806300ca03941ec81dd177e0a64150829f076a0b6457f8461238244dc0a8851d198900b6035806501ca038407483d90c22185430287670c2e00b4045857501f20efc1da83a3089e1fcc5df8299053e0a0c71c821f1291022e3088087853e01ac07281dd07ae021c016806300ca03840748dd7011618543028df723e62b545df829905420aac1418ee3220a06141e084c91f2206dc2288d5e811701ac1eb8087005a018c6eb839d0651021e14f86a300d6077489b8617005a375c06c815d12f611fc1d6402d80d601947678513075e35ec04386170c1613e414f806b00ca039403180e91d8a097c89b802d03ba05440ad851d050e0a144ec8f432309021e03580650a2635ec784808709da1f6c30b80fe810f01ac032851307ae35ec784839f075e3b3c03180e501c203a41ec8da306d23e8476284ed010e05dc6ce808b160e090430b82550e060b540a8825e810f0f5c7d0852d0356021c7848456810f14b41eb8fa1035601ac072821b008a01940ac830b09da021c27283d921a50c2e264843108ad0b3e37b84cc852b3eec8b4850d024e0324131c5250bd5091620f8240847719ac89e422b8a12107c7aa84350fb5084e19190c883f323fc45882f9110507ce7fa86630fae1f8c34841ef8dd635bc3b987d91bb21e342d288c2839324b46ec88cc83271e3c1c44191883e19a4309414b920a052c493408181023c3a0a5c5a5029505367af819282971bb42e3412581560f6a07ac6570c66361205cc8f311ca0ba44434097802e3802033c5d10b9a1be400b86b5048a019c6eb86130d5636141d7803880b71404252405780b6062c02b405b80ae058402d8a850bfe06a455286f310de072456b8e170cc61adc3ba876f0e3e1e4c3f180b9032e05340a58acf01ea17cc348868b096a1eb47a380db0e32006c04b40f5a35a39dc6f983831cba2af205cc1a9154a21bc02d8a8515ae1adc3b787e30eda1d843318e1700ae17fc70c827f017203d409285f3005e0a8a092c6910166283207ac86f154a17fc046880d157a198c35b876d0ec20b441128311069a0cea05cc05b150a2b5c33181a91c2e2a9443786b70eda1d8416882251c3209fc3b8872f00ae18fc2ff80f5020a04940c88311017106464878d6922ae23140fc8c52824b2a1433186b70eda1d841688e190ede1f8c6e687750ed61bcc0e4881f1042127414a8f451bea365c50685770bb617ec25f87e1047607746c185a10f7e27243d781ef0fe103d6552886f0d6e1db43b08e1904fe1dbc3f18663039217fc07a849d052a37d40928a0c81eb198c552886f0d6e1db43b082d1044a17fc4c880b9941a0d342be88af1bd6388455e405783522a942ff805b150a21bc4bc916d0ede1f8c3b687610eea1c7c399814714f2072440f882103222b5c3318e9f1ca609fc05c80f502da041407682a30be61a4448c857700ad03d605c897900b62a140d48aa50bfe21bc8b6876d0ec2064456b8e5304fe3a7c112876f0fc629e404689bd141a03d48c88deb093e059c55e8c69071e00cc12b81dd14be278c59e89c9190a22ba07ac9bd141a023405c897900b62a140d48aa50bfe45b43b6876103222b5c7578e9e817325e402d8a8503522a942ff886f22da1db43b0819115ae394c74f82250eea1ccc331876f0fc61e4c53c86f3039218fc05c849d09921d948ce84f71bea365c242808f0aee1d747a582130fc20f0c1c7878501e902e60d48aa510de016c53c8a8512f217fc0c88ad706320a7c0f940578de6) (ReplayFast.packedGroup 6 0x73c01183b91f823f341da80c3018a061a030c09f091e073c0b0800d004602a408e83030f8a370414e829f0c5a45ec09d80a719e2285c03040a7893618da030c3d901a6000c1bf87251a2a197403081d5191d027e04f80a70152026a053c0a900463f0406280c31f9a123c0e780af23e5027e24781cf0046027c1fc83030152047204fc0231fb1019614f82591cce037c801401b958615f4563400d87660f5c01183d9001a074c11e876701d61b1c07f90990186031431c8f48801b01941d883d7004600341b2828d20b204047b08a6905de037400d806507ae003414683b106ca41647b08a6905de040404f83d908d62afc571857d07ea03840ae8a36803701941eb800d051a04041d8836520b23d8453482ef0dd60d4c1aa809f075e0ecc1cf802307b2034c0748905124a245c2be857706b6029c62a8d2b1956306c12b840b02ba006c5de86870cfa09fc0f588c9065e09bc3b640dd877a08fc444400d9ec20374072800d1fa605344cb40e5865a0534080400d86a60d5407480e500ca0e7c1d883d701f6241409880ff124e003475083d9124a14e42d28023184e414c22f413181d20f6449286f307ae24142d288db06360394032809f076229a40a68929122e0d6c315815d11923a243ca87910eee0cfc33f8faa81f703a41ec846b01f6137c0a68ae281f70194240846b02b6071407480e501ba027c1d783b3073e0ec401180fb0eea1db43c983f502ee04c42d2815914d20534177413186a60d5403283b3073e0f5c07f8131151a3f741df4177944a29bc0aec5191ccd056e07483d7158a053455f41598af21bcc18d83f502b20c9c313862902b61a040ae81d9183a0ddc1e2415d99623b3c5fc415b98ae34bc65683431ac1056633e86611a5e35fc65640fb86620b9413340e988fa03741d880e901f629a47b040fba132122c4cb40e981d2039406e8065073e0ec47b0835506a603ec0a68997001a3a84011847b125e0ef4829824c81f7019406e80e91ec20ebc1d983b11fa6115407d414d81ca0ecc1cf83b107ae0f641aa9019151a341c8bc84350cb246b486f8fcb0ae6454a074c3b1065a040423e80e881cb037407080e508fa040419680e1076203a623788f314d223fc1aa83d911f60ecc0118fcd1fc208fc1a49179110623dc1ee8de081cb0374070802301d203947b0823f0dea0734032809f07660e7c1d8802301a611ec0a688cb10fa29a41de88cc829b0cd461f8ccb18021dd400d83770f263a2487740e584d2039423780cc81cb031c0118fd707663f847e68065075e0ec41eb835506a60394119823101f628d4269910308b103ee07f888914d20ef417740e981ba11f4070c06507ae0f6405380e901c211dc55e80cd07ea17fa070c065014e038407483d7029a0ecc01183d91fc2136407d843722f105361eb84df0263120456283f5147903ee2358abf146e0fd457140e9814e0ec4032832d08ee2a945348101075e0ecc0118fcd1fc208fc758917912d210dc8188c1f18cd038605383b307ae008c1348fe101d20384196810121d211dc88180cd0a324602074c26907b2137c268847708d608cc11880cd15c60d541a990e92206134a070c0230766031c07581b91fc23f347eb8269014e01941d7839f0762120423b846b019a0d54072822f20ee03843b0876d0662077481940e59fa6265c6678eb114d22502070c231045e089407480e1049a2224072893681c30ba40a38e7d05a2038432f849881d32a444d98a8901cb146409881f481c32a2c575814714d21302053c22500ca0ebc1d9839f07ae008c1ec88f9116e241449280e1216208bc0538fcd037223a444682e9028e0cc43b6876105a239f432f8499123d03861ec892511f2232475c87571b9a1e4c3ea8e8906ea13c206ec06501ba038403283b1075e437206ec06501ba038676783af07663d848d5829f0c2e0b2412640dd87620ecc032809f004630045ee8cd5053a0a4c2808c67109e32d206cc6350afa23d2032c0d9004601941eb80e080cb008c1d98fe101ba0e6413b806481bb03640ee83af00460e7c1d98fcd0a1615145ba83b101be03ec3b380e50a6a03747f0809f029a050426c8c0d225e45e4074414d88be0f641d6888b082e22c47d488fe81bb008c06c83d701c20f6406f81d52301036606c802307b201645d287e701ba031c01b820913962e5a06ec02300b22e9401b802301b20ecc7f08059075e0f5c1ec87e7058e39fc24782090b1e117c29a8fcb21d22744233823702020c240f740d981b2142c1d9802307b207547f083e881b303645f18f6081b30ecc01180d90a16107c0438fe11d5503661eb8365004633e204fc3d701b205340ac809f01ba0d9482c40dd87ae0f6413981a701ba056c2d2902f06590386111910319f1027e07083b307ae008c1ec81d3047a44dc3f68fe101d61b1c062815d08b20d9404f8307057d05760a680fe82b745ac3f341599ec2008c11f414d80460ec406c80e10cb23b3c7b38df7075e0ecc1cf8fcd09321a9443f915f111504ce093812f038a05ea097c4e71a724232093ca03156a28a44008a7a81f7151419281910d9903a644482ef111612bc254846b15b9038607083d722820ec40118cfb06ee3042072cfcd047e173c35240e19ec2038428580df01b20ebc1d983b100463f846888c11047e10442a286310c5e0ea420340e181c2)) (q (ReplayFast.packedGroup 6 0x6c04d802301563f841eb8075014a018429e845f018e09a40068023014612bc25580cd014e167c2d2827b015e2212053c45f184e418405b88890752222a051c20d014e309c051858e814f167c2d2827b015e2422032c09b014a01d40308065014e02a2032c01b01560f5c060807507b2026c05286e900c2117c26d87b70fb214f472685c30b3e16942ba8e85153e259454e8a77003601d43b4822500ca099a053c4af014d030623d8074816f0b1416188fd156e3b32054c47d11fd029e23e8882813f0b0c90d888e8137003401185eb0046003404d820d00360f6429281e70aa5026e106820f1d5a199204ac3d9111e24b41de88fa80eb006c5d28075012a26ec04d88f9004641da04dc09b012a0b1c319807511f2006c030802301563f848cb82b11fee411414b8419180501d604a8075013e277c49480a9014e24a477780af83d6085a054c095013e277c03a892900c2117c161818f147d027e04a807500c2117c0068023013e24dc17b80a91ffe1dd43c980af133e376429a83d713860d6433240af812a018404f893701520bdc00d80af06023312057c269012a027c4518061126e026c03a918b1366051c0cd845b044a057406640a9812a0b1c030809f126e0bdc03a800d00460f5c1b289c3177214d4332409f87ae01d4030809f014f01d41fd87730fb20b0c030845f014e433c10b818f0b3e07ac16940a79ca201d204fc88d1d520f5c3b981f71209026e04a807500c2117c04d88a311f2249c77e85a507ae241204dc075012a026c4dd8ab30a7642cc01183d90aae156204dc06100ea025400d90b308be026c0448c2681371af42cf85a7090228f47428e67152208940cd898a812b077400d4075803607741ec8ab107b201844c48af5124a13a41618fff0ede1f8c3b687610eea1dac39987710e5e006c124800d01a60424574807500be11ac571809514da40a46d491f9151d02560dd8129028611dc08285ff0c2e11141ee83ef20f62ba203ac3d9124a13a402f82c300462bcc2ab8ff08037006c031c02300b100f623e88a8803701841ec801b03a63c7419e913704aa1b8c17280630136134443d809f007a11ec4fd403d9d1e1ecc3f187310f621d843dc84af0382008c069831d1b161da42de8663028e13dc729808d00ea37d401080ed01d6025405b8713069e360c3ac8fbf05020a9c01e409f88f6288204dc0630036008c0e98255014a0fe419e80610136074c19e80a504aa027c89b80a9014e11ec54c40a988f61022053c0a7044e11ec52240a780462fdc64c813b053a318204fc3d915f211fc496409b87b2026c053888f013e23aa053c3d9014e11fc4c740a7814e027e04f8d8a814f0f6423f8a9481470d942f5409f9d1e1ecc39884af1b7e093c3b4409b85f211f444040638036074c12a833d00c63cf4548409381360ee4669406380c2006c0e9833d014a095401183f9226e0b9478e86e30126027c1ec8063013632641dc8227015e334a031c663063a0b941ec80a3147628f429c81f31bca018a051c3d91002423a04fc02307b2263451f892915ea2bdc54985a7029e06ec0a382270fba1f545fb8c990e6609b409d87e902d9024e1ec84d110f627e44f38a1d0b4e198c18e8a1b182e053c1c287d50c4618943b08a1113e2422c729401b814e0f640498af500c2117c00d897b09a22ac4690876f0e9a027c1128252813f018422f801b014e25ec04983d909a22bd44c48ab11a421dd43b5849315d21db43b080a306322a3c3a78a3b050e18d4662409387ae0184053897b0036117c0548969156a2a6c47c86e70b4a17143ee87d50fbe1e4c6e680c5013e28a404980c11d7213d40f58225155a0ad4529831f0292028c55740c5814e23e400d83d9018e38340118c110282334a054c00d00461bcc0978d6f211a1dcc2cf87d90472090c2e140a78036018422f80a701b20f5c06280a910f60bd4712847d110903163e080c508fa238a062ce2508fa2422054c4af05ee1232053c0610151028e0518f9c8037018400d80a7015303941ec847d1259029e00d806101b203742be83d900360314030845f08fa0eb40e48ecd0a72029c0548ab681bb2dc4030887b00363a3c3de87771d52036623e81f8815314d45f1401b81b20f641eb806112f6031422f800d004602a41b280dd003615f42d2898d147e2ad45268f990a6a1dd41bc8793063213d48038ae681bb25ec43d89e709fe282411687750a6a1e4c1bc84f50632401c50840a981b20f5c06280a901ba279c50188b707ea282206ec0d907ae15f407040d987b20f5c062806109a228ec57a898915862ac475484790eea1db454787931b9a3af427a8eb907062b8c112824f200e3c0c0548ae90d720edc04d40c5801a008c14383d7018a03742be80e901b24274006802301be46048818e5a81d30184072c47d07b20eb44478925237223ea06ec0c507ae0184006802307b2038423e83ad112624b447f80dd12110386030800d00460f644c6897b00362bd455a80dda1c62ee2062cb7107ae0314030887b07b213440068023140627fc25785a521c63eda062c06110f60f6426883d7050e00340118ea905ee1dd43dc8e8f0152282484d8bb8814f3cdc2be91f2813f0f6404f80a70265030e30b810e815f15f451d40a981b222d2053c8e705ea42e204fc12715610186011848f013e018411f91f2813f) (ReplayFast.packedGroup 6 0xd5c00640e78a2644fa008c0110961033e00d85d4819707940f0409f803624e203ec01b0bd1019617b817080ab0634297404f8db6060a01fc01b0e8500a601480f2805b2fb40738c6a801b006c3708ae5001a184c1094009809e00b401f801b00923dec2b4811d1c420ec400489392192042c7c48535076a439402a843f21d6019202ac14b003615d42ff8057115e01542e185a706961f7472681250e3e37c48f54065809e006c08e83d1007e00b41dc83b5076201247bd8569127243240858d2d089201940ba834b02320d7c07b406580360ed401f802d00920ec449c90c90216112414e803f005a0ec400d89392192012408583b50892013c7c48f7b0ad246b40048065052e0b742444055803615d42ff8057115e24fc82e85a700aa259c726404f805a00fc00d8049023a0ec449c90c90216141c7c4816b076a06cc04f90e901ee0182024c02b007e00b400d80490a1e0f8c02782bf1dae45dc4bf40498cb2013c01f802d0036432403e83d1009101f6027803f005a006c06580090e0605dc00d8feb0a22047c03e40cb807e250a04fc01b02d606b41cd404f8762357a016c03f0316006c08e802d009e41ac6ae8159019604bc7c4852709f606cc15981ad1ce2033c0a7858920161b4c885809f06ae45c41da83b1084e265c12582bb02460542027c02b23b6006c08e809f02ee04b42c485951dae14c477c8a3509f2013c26b81550be20fc4015813882ab16242ca809f02ee3b5c51a8ef9007e062c1da812d0036047402784d70df61b6c298802d202e0e8c1dc83b1081e0a5c2238ca9242a08d482382ba809f05dc0278ed711b205e2016c09f0dee05540bb85950b1209c40168c2482ab027c01f801b037e0ed4167409f803604741da809f059e1804349830d02a9027e00d85890b2a04742ab9023041e027c1d883731dae14c4540407d82ee01f47ba403f8036077401f41798b761b7203ec17700fa3b5a0b0c11d019605820bbc02b044505ce25f8f048103006c8b987092319001e003808082df001c0d44057800e015a0b5c00702d505b600384fc82c7001c0c44161800e0e4a0aec00702e5009e003802682b7001c0ca4159800e294205ac0070169053e00391d0829b001c433414b800e181a0a4c0070379050e003893c8267001c1034131800e05e2097c0071e1d01c60038070824f001c7d74125800e3d9208ec00707b504560038838821f001c4204109800e20b207dc007106503e6003884681d7001c42b40e9800e2182072c00710bd0386003883681bf001c42240dd800e21c206cc00710a5034e003882a819b001c41740c7800e20fa062c007107503060038830816f001c42140af800e20a2055c00710ed02a60038834814f001c434406f800e20f2034c5db0ffe3e52026c38f13ad003e18e800e808b183c16740419e761262015c0a7000e01bc110804d005601a4022804114c2062436b91872129029e003802b00d2011403782211abd029690c907909660294012837b18e902961bd8c75191a345c0ed8cbe81470b0c720409f87462cf204dc14111c502666478c910d02322a04acd151a2e1a04687408da0de0b6c14c8dbc80eb36c47b04065800e44aa017c007005d018e6608c3d049e325a030c45d079a132a026c3d900de005c00d91e500360f6403780171e7e36940158bbf022a41c201ec6630899006e1d8801b0ba2357a016c6930dc9006e1ea910300360e32011c0170445006e1ea806b008a0f647ed804c801f051c0cf400d8c261542003c007001a1844854400d801a003c003848b213100360068062801f001c20a8205011900360ee801b000e0184006800f044a03e40118997065a137c12680ff21321bcc1798e6d0c3a1dd43b687730f721d843ec802d07ae00f42408539029500f630e8ed320fa2bac1828e7d152100b623e917d08f63b4c4904023801e03e40038611064a1274870801b00c2019408088892336130c22e400f801a008c347801b000e0184032800f214e00b401e8453065900f637b816e801f001c032801b00c2003c172895d08fa11ec23780b912c218740bf8eda801f001c007802d1c0641641eb8364805b008c003800f1cce003401e8535005a088a01ec0610036117c003803d21c20cb40b184de807b018400d845f000e03fc08088890c2200f424e82ce80cb265c36f908880ab42142e1403d87b2466c20b863505723764512401b9e1a001e00d81dd00c2001c01e805500e900f60038065007a01d2046c00d00463292032c075095e26dc03a800700ca1d9c03fc47d11390196003902280ab11f443c400780ea006c030800d00460f64069809b04d2029422f8065012a2ae447d896b1036207416f8e8f0f6a1ec43af87610132001c53e8301045e0b9c7e8827f050a07ac1548a54800f3a3c3d987311b161da42de84f7011a01fc38b8107183201540034099814a08341ec823711ae18cc0fd809922ae465c13f8e5314f90256051806500ea0f6404d80a50dd2018422f801b0046025426d87790f621d8404f40a380ca006c04d80a500c2008c1ec895f1d0a1b442dd90af024a3f3204fc0a5041a0f6411b88d7058618cc0fd888f125a02648ab919704fe354a04ac06500ea01841ec809f00ca026c052806100ea11f404a40658036026c03a8061004602ac7e6806501463b343fd85331d0a1b4485740a380ca)))) (q (q (ReplayFast.packedGroup 6 0x3f2a079c013029d03c600981d481df004c17f40e380261b6206ec01315dd033e00986e88173004c2a940b18026043a056c013156102ae009888e812f004c5204095802602aa045c0131475021e009894a8103004c4094073802623ea023c013125900ee0098a42800b0ebc1cf803b1896311c02383dd0056145c01b81050762008c63180051c720a7c7c64005890e104c00e80ef021a1c8c39380050f4e118c25a403b808e007408283b1004600ec26a8167082601cc04086110c2e0a7c0c68cdb0d0e25f2039cd050a0212da01dccff008e0074077803b1a1e00ac01b801500823a6a01dc01307ba0ec401181d51916075c01d8377035e33dc1e180730731020602384d501020e641bb8cf481030e046804047805630345f484d51811010629a8be3002610f426c83b100460ecc0208439053e18740ee90731c72133c29c888e8083004c30b810a802b011c7b083b100560ecc1d78015008233e200ac405004630b426c838118262fa46068bed18621a04358801520fa0a4c5ff407b98261a04606407999fa1a0467b404787660ebc68b8cd10056196490f8c4d073e34041d88023185a303c0a080951a1e10740338d09122624bc21b818b01150106017802b026a011c21e83b1004630b421d8437080a010404a8d0f1a12019c1cf8d0080cf17642ae848716e61e2c3e9879b0f5217dc1f384652239010602383b1004610ec21b802b070230340208c0a808f10f40158c130702345a020c4050c8e10f461686810bb217dc3f087970cb20e7c092844b07d60f9c2438297197100e600985568007000c2458038804b37248e7400383ba000a00fc0130239000e1d98002802b136490f8659125d000e00a804104ca008c01c840504b600bc124800318f21a0c630855f18d6009400f802b17d90096281804680070924132826104b600e400a8041076e008c00184e10abe32746538ca1004a1c2a001c2bd004610140018cf30a060094023cdab0f75000e0158023080a14043e58ced180a05a42c087cf1bda000c09d8cc680830994011825b04c200bc1248c6919ca326c2af83b319ae0edc15e87ca802b00ac009825b007200c43058617053214540178015081a339c13c81ad0366040c21a8ca4807f010466740158026099412d8039014200c430582990a2a00fc0239213002a03f41c8811c808f004c1b6852b0406011c056811c807f00c414c83b3014200fc6b982ac807f0994011824904c2096c01c80b3014200fc30b8299080a00bc1d283b700f61f9c020ccc518ce32d466380ed10a900fe01882990a2a00bc0358337067206840d181a50d8a1b241d280130046182c020857309f200fc00c806707a60472033c01306c2047201fc617080a040c071843509b2222c03d4039876e00e40178f61043d00e61d28f6100f20994011803904b60984017824901660edc0408067007d020614c807b0d0e127c4be8f9d02d23fe4543407b99da32840788cff18e6009416b87ba80f33d84132802304c2096c64d855f005e31a41248cd70a0600943dd80b30ef61df43c281810b0219ec03c8cdf093e12147b883a519b501e626483ab090a3dc466d4067853238b201fc02b09b202e201cc01304ca098401c8d55076e0af448a803f02de2b6c23f8ad6807f00e413282611aaa0edc15e80dd122a0774555806b0146273a01ccf61005e0edc7464023803600ac608401b86fa33c41d98c4f002e0df46788ecf1a32145c7b0912f085a10146858d1107020ddc2ec8d1519f60e7c292839919a6340c5d58073028201dc24383c3070e247c3c584630f360f9a00bc01318ee00ac60883811a2a0df467883af1a220ddc67d83990c7e0ecc1cf8c4f1a06334c09d801d1ec2075426a8c8f1a1610d468c828f03b6338c1498cc0802b07940f3820109f1004e01f801b0026008c00b80150fce00e43a2839f00ce00dc28b841f0192021c12c8a2a80cf0f5400b8013002a1f9c1b2802b19f100e61ea8017002600543f38365005600e4332850d00f1005600b802b00260054600403f802e46644a1401b8026006c22085270a4a00ac0658039045603fa00dc013002e0f54033802b053e0a64150851500f602041ca860b152e032c00d80e7007e41a4108403f802603fa00dc0970046006c1e08039007e3b8c71383f703fd025e011801b04ce0152040c013213101ee1ea83af0a3d019e7fd90a4802b408c02f805d016211ec06340138dfa004c06785ad002717340098dd7002a00e2009c5470a820ebc033839f07aa004c5c986fd06c6020432b80f30036096415e82ee8027025c009807a802b375c37e801700b2005404080f4812f375c37e801700b202048e186fd002e375c02c80810cae18cc8d68547225e179c81c801b073e0ebc2b984e304b20a8a040c0230101004e2a3854107aa1bf470591412206004c31884d7226601cc2f38401012e10d432b41378176036a011c01700d6008a058c05f00ba02da011c0b10046005c1d98e130071008e1d98520802f00ac0118017139a33e2096c02b18010496015842b1dae083c11189d48247184437b8ad8823f221c487890d11e6128c72f41198c221bdc8e1804500c103de189805180a2184437b811f01ee2bbc08c8472823f18444b641198a0e0eea085d0930905013e18a804e808b130c022403d85e200f207bc01b1bf103ce00d8136801b) (q (ReplayFast.packedGroup 6 0x45a405b402d804201bc01380af0946031a012c001021200b401280df018e0004084802d004201bc330802701621bc475180cd0b4e0c8417e80af22fa1ec41939169016e189431180c1200e0312016c027015e031c0a48001021203ec01380af0052037c01880b0805300042458108804300a40638021005a037c0178027015e3a3c3d88dcd016204cc01880fb05fa19dc0af82e1044a40a406081dd016203342d380d303da09aa018ce8f0f661f8c39887b10ec212bc33182f11ca613dc6fa827f020a17cc18382a2805f009c05783ff0151008601080df005b031c004866b024611ec05b4021818e009c05783ff0152009c0578e8f0f661f8c39887b10ec212bc09982691d4603ec2de8d8b0ed213dc7298fbf0e8e00b401080ed0e5500b601380af007a3de405b40278316037c8b1800102120c440599073004e0452014c0010211009e01380a9018e12ac766402781520c6c05886e705ca0bd4175810901f6031c0a584ab004e038426d87fb0b4a46dc3d88e4d0cfe373419385350c8602dc0148225045e3ae4066402982a60232013c0c70956052c05482eb01f60bd408480b11daa03342d38e4d0a7a077406940258cda0512011c053026d004e1728050801b0c3c02840078006099a002c53f02810006000802f000900060038001001a15d403e8092801b00ac0068007000a0ecc0098e5b244a10ac31f8cc719aa008c28189b506a21dfc1db87d321ba0cca009c02b000a0ecc003909c801b001c14f800d00262f72006c007000209241d8809f198e003490b400780120014012829f0766008c12490790002009c7dd84d91e6a001a013c001000a009414f83b30526008c12490c10cb2029408e8bbf09b10096002801380460924015805909b200041d98ca523ce17ac286842b0a4a311402588e3059a054c89c8030800b0014004802b0046004c0139021053a09448f34013804a00ac0008009004600542868249000a004c7b0839f075e2f7414a840520e60af40148be901363102014c25118d2339466d8cdf225e14040338cdc802b0054652402797da0df46354025800a0a8461a80090046094414f8c68800b00240168027000a0414000802304a2009404880290062004c9149025000d00c600090791fc6001a016c13f027a04b2013c10502720014013802d00620ec4009802b008247746704031800a009c018402d800a009c0168049004500c60158ca4805b00140008251004a001c048842300520a7c8d583af19ad009e1248a97020a0d5c7dd802304a2009a014c8930afa02aa013c29f0196479c1cf83af1eaa10d46544005800209240048943004e00ac009813515aa00a40028c4909ba039a014c009004e004c6208c3f027e00ac09a8249004600046288295084a238c8398006804f00ac810402581be15f4058401380560a7426c8f61080a09243a2829f002a087414e82930a6a0e7c1d780230026009486e8cd5187e0e2c65a85011862044a012c023075e0e7c14f80150a6a092414e8745043a3d842028013052600946068bff18262fd41528068804b0ebc1cf8023053e005429a8249053a1d1410e8f61080a004c149801d004a32f464581db1a25009601183af073e0a7c00a853504920a743a2821d1ec210140098293004a15f404c868101023414661802718a100961d7839f00460a7c00a853504920a743a2821d1ec2101400982930002011c40b857b004a34146618c511922009e03b86ac804b007420286b1187a08a46f6864b05c5004e149800102ae31cc6328c6f186a2fb462f85010d02176c5d1855d00ee037c02387e10fca024406a878506821eac0c984b8800f24542be8012800300cc7b08029001225d40048029000209240038f7d00123c34014818b060a19b476183e11c722f741ae8272800f2b5414f829301fd000601980290012008c0c582490286057400086110c3618244dc8299053e01c409780071e1a00fc7618dd50476009420081d1055e0aea000c02900121acc124818b006605740a181310046013c149812f000e00c411d83fd0002009c1b58b5d09ca1494298822303d100067468d0d18f235d46798d051986177c00083ec804f00cc124818b0286013c004802902ba04bc11d83fd000e1acc14980231d1a004c2bd867b185217f43f087e50f2e1e040138ced19d231ac4818cea804f09246d080270059013e0278029001209240c58be5025e18f400f404f8052002435982931b522f940c58249025e3bec7ba8e1f006605748448943014a078c214403380520024019802b234e0c1430e8be51c3e101433d8249053a0a4c22480370e8a0054027821d0766018c0878ef11fce0fcc836410f84920912031c0230c5a018c0a8917b03e2370207fc62d00c632248eb83df22f500ce00480290c3a03fc8d690ec8053130c00f818b1e1a12740198029097a043c172814d023e0a7409cc02b09b1043e0289098806718441d0869f0d2a0b2c1d780cb0272043c65240298012062c0aa81b5075e00a40ac875300662fcc6d64159853a05561d7907882a3475c316813b005637020a7c36f1cd502761c7801e8023004404e8371046608c40fe81e703ca482a0a0c089024904e6284841a8027004c2ff40578026015a092c01309d1047600984ce821f004c0b6410d80261342085c01302c5040e009816081fb004c21040f58026) (ReplayFast.packedGroup 5 0x225a003cf61000e185c07e800700023d8401b8617073208ac23440079bae03c428580070002006c0048399083e032414984ad02fa3d7c17d80f3048100267b080451bae006c0048001004a03c400b84d9117a0ebc15e809921ba0a4c14188ad054a330c3408cbc8037001c0128dd71ec2000c12e825920fa40941d784d9057a38e44494007804a03c4013801b1ec210bc1d880070052375c07e81dd09160a4c183828301ea163c00b807906ee01ea00dc3b1004e3d840008291005210bc0128dd7003631e45f6801709b231cc340864b02b60c9445d401b876603c40138f6105220834014842f004a375c00d801709b201545f48c13052630c4016401b880a007409d801b00aa0a4c0168c9102220082016c0010c9622ec02288bd01321a040ed8cbc80533d84013842f004a375c6008c67003a0ecc1d88cd518ce005c6678c3f1932436c1c5805a804f01d4012cecf004a0a740644025804a3b3c86f85cf006a046c085402581ea0774767850b073200042168009059e0a7415e8b708047017402f8012803300044cd850500320c443f383451b5236740b985ee803304847b0803900d63292008c029002214144a140118002018403591f3016a426418b8f370022127460089a509d63bd414b83ce8023002c3fd8e5f134a0bac80389b105862392005c0112402002a008c00b005a072c01380cf004a00cc24e801109b61edc6bb81cb00ba377423e88f0802300cc262849d005e002c01681cb004e033c01283c300ba136c3d887b70f3e35dc3ec802301b6035c0cb803d11fe23dc03988091016220c2508e73003214f4800808f1f5a15dc0088f84807b11f40054033805e00b4013800b004a01ac02e8c0d08fa020a017c32d0c2e040425d86311e463b4c25380f51b7900b6005802988fa004a013c1190659006629b85790b8500462d181af0e1e0f9439c400b804a004409380a7015a0cb408c8ab50dce468c54d90e7145216ec0008a0302020794318800b02064042005c32d014e02b40088119156a009402e81270dce468c54d90e71452034401381010002280c03581e50c6218e447c835f0796006411880a113c6002c8318da9206229ec600827f16a5009e196805708ee23e2008c0ad0002280c1968969062e2ad437380a711f2070c012800921ce28a40138011058d009e0358e40804b01fc4dd40058c7e0012010c293053e330a009c0c700420094054802d004e02bc1ff8ecd0026037a010c0b7004a008406f8029022a11c40634021816202a4013802100de02bc01780651d5100be01380af01520bdc010806f016e117c01685f5008500960008109004a031c08a830708e2))) (q (q (ReplayFast.packedGroup 4 0xa6c59e809d13ad007623e89df001624dc754876d1b9a0bdc000899901b207140928633003a369c8c589b304fe051c0cd8da9029e089405e80bf0012460c4e1827d098e013200ec30100260a148cb81ab05b5006e00e850500350076006847508fa11dc02b401b801a000400bc47d1331004e112822f1bd20022008d02301ee250a006c011024a004c4518025100e2014000889520460034454801710f23a3c018889b1d460bf40958008802f000444a8011128e408a008d0230016228c009811911521cec00888788013005c004847d0035005e00089e70013005c0ee8008802f083400b80230011005e00e8017060e009c00e8021002e01ac60180291e2a00bc5f68165005a2fa2017c017066e068c19c86c700d630048b48e9308da3bfc10591590866172c606402d980605a41db8c0c8053005c43e847f1ef22532013cdfd002d00960e581c70025008600b8f790116002451e853b007206c200ec3c90011005e00e801701c90076004800b002e01ac05188c8802f002c00b847b012e046401d83ff010e00462378010802f005c23788ae802f101400b801108fa21f200dc0011155005e005800100120ffc00b82c3119a122c45540178016005c0048dbb0ee21d0402e853d0431005e005800101d6141407c83ff091603a2004c99f08fa) (ReplayFast.packedGroup 3 0x25402e802b0006300c5f48c01002e0a845f6816501dd005e0ee800d22c2006200ac29f0025003600981dd001a001c07180dd0a1213e42928116801b004c0ee861700560a647b08665079e1c74006401383ba00ac0f38015000e098c05c400d82ee0032004c0f3001100466c980088017008c005400f810a265a006c20f00170004006801720463de48118011001a006c23e89df001624dc754876d1b9a1dd439982f70002266440c80d9038a049400e89a70252003c00982c11a3a275c78184c71dce38bc74b808f020e02ec05f81ae801f277c754877501b204948c589b30336003c11280bd017e00248c189c3098e)) (q (ReplayFast.packedGroup 2 0xc36f400980060162003c003132d00160048005000e00ac21585ea8013000c00280070a6a0004004806d00150026001801f00120044719400b8006052c08685a723e61b7c7e98edb01863b4c4a08e4d12f60662002c001001e000e00681dd0072000c015800b181d000e00a801303ba00340a08089000a) (ReplayFast.packedGroup 0 0x8007000a00048b4829f0dfe000c32b4005800a0024002806a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23387 : (runProg 6 (evenMask 217) (s23387,get4 s23387 0) p23387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h88 h90 h92 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23387 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z963,Z5366,Z963,Z963⟩,⟨Z2134,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2134,Z2134⟩,Z2992⟩,⟨⟨(R u65 Z227 65),(R Z4909 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1259 u26 26),Z5662,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7169,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3194⟩,⟨⟨(R u65 Z452 65),(R Z5029 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1531 90),(R (R Z5974 u24 24) u88 88),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2546 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z711,(R Z5183 u112 112),Z711,Z711⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z6390 u24 24) u88 88),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R Z2778 u38 38),Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4659 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1012 82),Z5417,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u44 Z2150 44),(R Z6826 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3012⟩,⟨⟨(R u102 Z283 102),(R Z4931 u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5732,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2351,(R (R Z7407 u24 24) u88 88),Z2351,Z2351⟩,Z3216⟩,⟨⟨(R u90 Z504 90),(R Z5049 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6063,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7640 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3399⟩,⟨⟨(R u79 Z742 79),Z5220,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6519,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u63 Z2808 63),Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4748 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1071 u81 81),Z5506,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2184 u108 108),(R (R Z6948 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3075⟩,⟨⟨(R u15 Z320 15),(R Z4955 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,(R Z5828 u112 112),Z1404,Z1404⟩,⟨Z2384,(R (R Z7499 u24 24) u88 88),Z2384,Z2384⟩,(R u63 Z3244 63)⟩,⟨⟨(R u44 Z585 44),Z5083,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z7701,Z2678,Z2678⟩,Z3510⟩,⟨⟨(R u15 Z762 15),Z5267,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1975 102),Z6595,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2880 u40 40),Z3769⟩⟩,⟨⟨⟨Z162,Z4812,Z162,Z162⟩,⟨(R u82 Z1119 82),Z5635,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u44 Z2246 44),(R (R Z7068 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u104 Z386 104),(R Z4990 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1497,Z5856,Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3263 127)⟩,⟨⟨Z671,Z5136,Z671,Z671⟩,⟨Z1810,Z6326,Z1810,Z1810⟩,(R u49 Z2719 49),Z3589⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z5310,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2095,Z6703,Z2095,Z2095⟩,(R u113 Z2940 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4077 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u81 81),(R Z5393 u112 112),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u44 Z2138 44),(R (R Z6798 u24 24) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u90 Z2998 90)⟩,⟨⟨(R u65 Z239 65),(R Z4915 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1265 90),(R Z5694 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R (R Z7311 u24 24) u88 88),Z2318,Z2318⟩,Z3199⟩,⟨⟨Z470,(R Z5035 u76 76),Z470,Z470⟩,⟨(R u90 Z1538 90),Z5996,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2569 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3321⟩,⟨⟨Z720,(R Z5187 u112 112),Z720,Z720⟩,⟨(R Z1894 u38 38),(R (R Z6399 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u102 Z2787 102),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4733 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1026,(R Z5460 u112 112),Z1026,Z1026⟩,⟨Z2154,Z6837,Z2154,Z2154⟩,(R u63 Z3036 63)⟩,⟨⟨(R u102 Z288 102),(R Z4936 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1362,Z5736,Z1362,Z1362⟩,⟨Z2358,(R Z7423 u92 92),Z2358,Z2358⟩,Z3221⟩,⟨⟨(R u15 Z518 15),(R (R Z5053 u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6079,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7649 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3417⟩,⟨⟨(R u79 Z746 79),Z5244,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1957 102),Z6535,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 Z2826 63),Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,Z5596,Z1076,Z1076⟩,⟨(R Z2188 u108 108),(R (R Z6953 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3086⟩,⟨⟨(R u79 Z340 79),(R (R Z4962 u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1414,Z5838,Z1414,Z1414⟩,⟨(R Z2397 u112 112),(R (R (R Z7503 u24 24) u88 88) u92 92),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z622 15),Z5095,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,Z7728,Z2686,Z2686⟩,Z3525⟩,⟨⟨(R u15 Z766 15),(R Z5294 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2002 u40 40),Z6619,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z2885 u24 24) u40 40),Z3810⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4855 u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R Z5643 u112 112),Z1129,Z1129⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z7084 u24 24) u88 88),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u104 Z397 104),(R (R Z4998 u76 76) u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1503,(R Z5863 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z690,(R Z5144 u112 112),Z690,Z690⟩,⟨(R Z1814 u100 100),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2733 113),Z3596⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z5326,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2105,(R (R Z6717 u24 24) u88 88),Z2105,Z2105⟩,(R u113 Z2953 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4108 u76 76) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R Z5404 u112 112),Z979,Z979⟩,⟨Z2142,(R (R Z6804 u24 24) u88 88),Z2142,Z2142⟩,(R u90 Z3004 90)⟩,⟨⟨Z261,(R Z4919 u76 76),Z261,Z261⟩,⟨(R Z1287 u81 81),(R Z5703 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2338,(R (R Z7319 u24 24) u88 88),Z2338,Z2338⟩,Z3203⟩,⟨⟨(R Z483 u26 26),(R Z5039 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1543 90),Z6023,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7562 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3352⟩,⟨⟨(R u15 Z726 15),Z5191,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1900 102),(R Z6479 u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u102 Z2793 102),Z3684⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4738 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1052,(R Z5490 u112 112),Z1052,Z1052⟩,⟨Z2168,Z6881,Z2168,Z2168⟩,(R u127 Z3050 127)⟩,⟨⟨(R u102 Z292 102),(R Z4941 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1390 u92 92),(R Z5747 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2367,(R Z7433 u92 92),Z2367,Z2367⟩,Z3227⟩,⟨⟨(R u79 Z551 79),Z5060,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1629,Z6095,Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z7665 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3452⟩,⟨⟨(R u79 Z750 79),Z5251,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6548,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u127 Z2841 127),Z3758⟩⟩,⟨⟨⟨Z139,Z4777,Z139,Z139⟩,⟨Z1096,Z5602,Z1096,Z1096⟩,⟨Z2230,(R (R Z6958 u24 24) u88 88),Z2230,Z2230⟩,Z3108⟩,⟨⟨(R u79 Z346 79),(R Z4980 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,Z5846,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z646 79),Z5116,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u38 38),Z6255,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2695,Z7766,Z2695,Z2695⟩,Z3536⟩,⟨⟨(R u79 Z787 79),(R Z5299 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2010 104),Z6659,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u104 Z2897 104),Z3817⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4888,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1167,(R Z5649 u112 112),Z1167,Z1167⟩,⟨(R u44 Z2254 44),(R (R Z7089 u24 24) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z426 1),(R Z5004 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,Z5868,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z695,Z5165,Z695,Z695⟩,⟨(R u36 Z1821 36),(R (R Z6364 u24 24) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2745 113),Z3616⟩,⟨⟨Z941,(R Z5348 u112 112),Z941,Z941⟩,⟨Z2112,Z6737,Z2112,Z2112⟩,Z2961,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4237 u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5412 u112 112),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2146,(R Z6819 u92 92),Z2146,Z2146⟩,Z3008⟩,⟨⟨Z276,(R Z4924 u76 76),Z276,Z276⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5707,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2345,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2345,Z2345⟩,Z3212⟩,⟨⟨Z492,(R Z5044 u76 76),Z492,Z492⟩,⟨Z1550,(R (R Z6046 u24 24) u88 88),Z1550,Z1550⟩,⟨Z2594,(R (R Z7566 u24 24) u88 88),Z2594,Z2594⟩,Z3380⟩,⟨⟨(R u15 Z734 15),(R Z5204 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1907 102),Z6503,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u102 Z2798 102),Z3701⟩⟩,⟨⟨⟨Z88,(R Z4744 u76 76),Z88,Z88⟩,⟨Z1059,Z5497,Z1059,Z1059⟩,⟨Z2179,(R (R Z6932 u24 24) u88 88),Z2179,Z2179⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z302 15),(R Z4949 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1400,Z5751,Z1400,Z1400⟩,⟨(R Z2374 u38 38),(R (R Z7493 u24 24) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z562 u76 76),Z5070,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6127,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u36 Z2664 36),(R Z7687 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3465⟩,⟨⟨Z758,Z5261,Z758,Z758⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6568,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u127 Z2850 127),Z3762⟩⟩,⟨⟨⟨Z158,Z4792,Z158,Z158⟩,⟨(R u82 Z1107 82),Z5607,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z2240 u108 108),(R Z6980 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4986 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1490,Z5850,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7513 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z657 79),Z5127,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R (R Z6295 u24 24) u88 88),Z1765,Z1765⟩,⟨(R Z2699 u100 100),Z7849,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5304,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6672,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u49 Z2920 49),Z3829⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4904 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z5656,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2258 44),(R (R Z7094 u24 24) u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3175⟩,⟨⟨(R u65 Z446 65),(R (R Z5008 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1520,Z5872,Z1520,Z1520⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7536 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z705,(R Z5174 u112 112),Z705,Z705⟩,⟨(R u36 Z1828 36),(R (R Z6378 u24 24) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2764,Z3620⟩,⟨⟨Z952,(R Z5359 u112 112),Z952,Z952⟩,⟨Z2121,(R Z6781 u92 92),Z2121,Z2121⟩,(R Z2988 u26 26),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u81 81),(R Z5369 u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2135,(R (R Z6795 u24 24) u88 88),Z2135,Z2135⟩,Z2994⟩,⟨⟨(R u65 Z232 65),(R Z4910 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1260 u26 26),(R Z5683 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2265 44),(R (R Z7307 u24 24) u88 88),(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3195⟩,⟨⟨Z455,(R Z5030 u76 76),Z455,Z455⟩,⟨(R u90 Z1532 90),(R (R Z5975 u24 24) u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R Z3316 u112 112)⟩,⟨⟨Z715,Z5184,Z715,Z715⟩,⟨Z1871,(R (R Z6394 u24 24) u88 88),Z1871,Z1871⟩,Z2781,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4680 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5432,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u44 Z2151 44),Z6829,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3024 63)⟩,⟨⟨Z285,(R (R Z4933 u76 76) u112 112),Z285,Z285⟩,⟨(R (R u90 Z1337 90) u92 92),Z5733,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2352,(R (R Z7408 u24 24) u88 88),Z2352,Z2352⟩,Z3218⟩,⟨⟨(R u90 Z505 90),(R Z5050 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6067,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7641 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3412⟩,⟨⟨(R u79 Z743 79),Z5236,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6524,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u63 Z2811 63),Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4749 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1072 u81 81),Z5507,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2185 u108 108),(R (R Z6949 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3080⟩,⟨⟨(R u79 Z328 79),(R Z4958 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1411,(R Z5832 u112 112),Z1411,Z1411⟩,⟨(R u102 Z2391 102),(R (R Z7500 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u63 Z3247 63)⟩,⟨⟨Z586,(R Z5084 u112 112),Z586,Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6148,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,Z7702,Z2680,Z2680⟩,Z3517⟩,⟨⟨(R u15 Z763 15),(R Z5288 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z6596,Z1977,Z1977⟩,(R (R Z2882 u24 24) u40 40),Z3771⟩⟩,⟨⟨⟨Z173,Z4827,Z173,Z173⟩,⟨(R u82 Z1120 82),Z5636,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7070 u92 92),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u63 Z3128 63)⟩,⟨⟨Z390,(R Z4991 u76 76),Z390,Z390⟩,⟨Z1499,(R Z5857 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R (R Z7520 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3264⟩,⟨⟨Z679,Z5137,Z679,Z679⟩,⟨Z1811,Z6335,Z1811,Z1811⟩,(R u113 Z2727 113),Z3591⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z5311,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2096,Z6704,Z2096,Z2096⟩,(R u113 Z2943 113),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4079 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u81 81),Z5398,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u44 Z2139 44),(R (R Z6800 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u90 Z3001 90)⟩,⟨⟨Z244,(R Z4916 u76 76),Z244,Z244⟩,⟨(R u90 Z1267 90),(R Z5698 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R (R Z7316 u24 24) u88 88),Z2319,Z2319⟩,Z3200⟩,⟨⟨Z472,(R Z5036 u76 76),Z472,Z472⟩,⟨(R u90 Z1539 90),Z5999,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2570 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3324⟩,⟨⟨Z721,(R Z5188 u112 112),Z721,Z721⟩,⟨(R Z1896 u38 38),Z6408,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2788,Z3666⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4734 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1046,Z5462,Z1046,Z1046⟩,⟨Z2155,Z6846,Z2155,Z2155⟩,(R u63 Z3037 63)⟩,⟨⟨(R u102 Z289 102),(R Z4937 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1382,Z5737,Z1382,Z1382⟩,⟨Z2360,(R Z7425 u92 92),Z2360,Z2360⟩,Z3224⟩,⟨⟨(R u15 Z524 15),(R Z5054 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,Z6087,Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R Z7656 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3418⟩,⟨⟨(R u79 Z747 79),Z5245,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1959 102),Z6536,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z2834 127),Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4764 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1084,Z5597,Z1084,Z1084⟩,⟨Z2189,(R (R Z6955 u24 24) u88 88),Z2189,Z2189⟩,(R u44 Z3087 44)⟩,⟨⟨(R u79 Z341 79),(R Z4964 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z5839 u112 112),Z1447,Z1447⟩,⟨Z2401,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2401,Z2401⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z632 15),Z5099,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6163,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2688,Z7730,Z2688,Z2688⟩,Z3527⟩,⟨⟨(R u15 Z767 15),Z5295,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2004 104),Z6620,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z2886,Z3813⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4857,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1151 u24 24),Z5646,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z7085 u24 24) u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z400 u88 88),(R Z4999 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1504,(R Z5864 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z691,Z5145,Z691,Z691⟩,⟨(R Z1815 u100 100),(R (R Z6358 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2738 113),Z3613⟩,⟨⟨Z917,Z5340,Z917,Z917⟩,⟨Z2107,Z6721,Z2107,Z2107⟩,(R u113 Z2955 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4111 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z5406,Z980,Z980⟩,⟨Z2143,(R (R Z6805 u24 24) u88 88),Z2143,Z2143⟩,Z3005⟩,⟨⟨(R Z269 u38 38),(R Z4920 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5704 u112 112),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2342,Z7349,Z2342,Z2342⟩,Z3208⟩,⟨⟨(R Z484 u26 26),(R Z5040 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1544 90),Z6031,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2575 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3372⟩,⟨⟨(R u15 Z728 15),Z5192,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1901 102),(R Z6484 u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u102 Z2795 102),Z3686⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4739 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1053,Z5492,Z1053,Z1053⟩,⟨Z2169,Z6882,Z2169,Z2169⟩,(R u127 Z3051 127)⟩,⟨⟨(R u102 Z293 102),(R Z4945 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1392 u92 92),(R Z5748 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2369 u38 38),Z7450,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3228⟩,⟨⟨(R u79 Z555 79),Z5061,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1630 u24 24),Z6110,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,(R Z7683 u92 92),Z2645,Z2645⟩,Z3456⟩,⟨⟨(R u79 Z751 79),(R Z5254 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6555,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u127 Z2846 127),Z3759⟩⟩,⟨⟨⟨Z147,(R Z4780 u112 112),Z147,Z147⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5604 u112 112),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2236 u108 108),(R Z6971 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3118 u108 108)⟩,⟨⟨Z353,(R Z4983 u76 76),Z353,Z353⟩,⟨Z1478,(R Z5847 u112 112),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z647 79),Z5120,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1755 102),Z6284,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2696 u100 100),Z7767,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3538⟩,⟨⟨(R u79 Z792 79),Z5300,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,Z6664,Z2029,Z2029⟩,(R u104 Z2902 104),Z3823⟩⟩,⟨⟨⟨Z194,(R Z4890 u112 112),Z194,Z194⟩,⟨Z1168,Z5650,Z1168,Z1168⟩,⟨(R u44 Z2255 44),(R (R Z7091 u24 24) u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z434 65),(R Z5005 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1514,(R Z5869 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2534 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z702,(R Z5168 u112 112),Z702,Z702⟩,⟨(R u36 Z1822 36),(R (R Z6366 u24 24) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2750,Z3617⟩,⟨⟨Z948,Z5350,Z948,Z948⟩,⟨Z2113,Z6746,Z2113,Z2113⟩,Z2965,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4541,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z999 82),(R Z5413 u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u44 Z2147 44),(R Z6820 u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u90 Z3009 90)⟩,⟨⟨(R u102 Z277 102),(R Z4925 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1324 90),(R Z5728 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,(R (R Z7400 u24 24) u88 88),Z2347,Z2347⟩,Z3213⟩,⟨⟨(R u90 Z495 90),(R Z5045 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7576 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3392⟩,⟨⟨(R u15 Z738 15),Z5206,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1911,Z6504,Z1911,Z1911⟩,(R u102 Z2799 102),Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4745 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R Z5503 u112 112),Z1063,Z1063⟩,⟨Z2180,(R Z6934 u92 92),Z2180,Z2180⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z305 15),(R Z4950 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1401,Z5752,Z1401,Z1401⟩,⟨(R u102 Z2379 102),(R (R Z7495 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u63 Z3235 63)⟩,⟨⟨Z579,Z5071,Z579,Z579⟩,⟨(R Z1656 u88 88),Z6131,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2665,Z7688,Z2665,Z2665⟩,Z3467⟩,⟨⟨(R u15 Z759 15),(R Z5264 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1967 102),Z6572,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z2852 127),Z3763⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4795 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u82 Z1108 82),(R Z5628 u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u44 Z2243 44),Z6988,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4987 u76 76) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1494,Z5852,Z1494,Z1494⟩,⟨(R Z2478 u40 40),(R (R Z7514 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z658 79),Z5131,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1770 36),(R Z6302 u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,Z7852,Z2700,Z2700⟩,Z3557⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5307 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6691,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,(R u49 Z2921 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4905 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),(R Z5659 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z7107 u92 92),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3177⟩,⟨⟨(R u65 Z447 65),(R Z5009 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1527 90),Z5955,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2542 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z708,Z5175,Z708,Z708⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z6386 u24 24) u88 88),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,Z2766,Z3632⟩,⟨⟨Z960,Z5361,Z960,Z960⟩,⟨Z2130,Z6783,Z2130,Z2130⟩,(R Z2989 u26 26),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4053 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z965 u81 81),Z5371,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2136,(R (R Z6796 u24 24) u88 88),Z2136,Z2136⟩,(R u90 Z2995 90)⟩,⟨⟨(R u65 Z237 65),(R Z4913 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),(R Z5689 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2295,Z2295⟩,Z3196⟩,⟨⟨Z459,(R (R Z5032 u76 76) u112 112),Z459,Z459⟩,⟨(R u90 Z1533 90),Z5991,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2549 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3317⟩,⟨⟨Z718,Z5185,Z718,Z718⟩,⟨(R Z1892 u38 38),(R (R Z6395 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u102 Z2782 102),Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4716 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5439 u112 112),Z1023,Z1023⟩,⟨(R u44 Z2152 44),Z6830,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u102 Z286 102),(R Z4934 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1343,(R Z5734 u112 112),Z1343,Z1343⟩,⟨Z2354,(R (R Z7409 u24 24) u88 88),Z2354,Z2354⟩,Z3219⟩,⟨⟨(R Z507 u76 76),(R (R Z5051 u76 76) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6068,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z7642 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3413⟩,⟨⟨(R u79 Z744 79),Z5240,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6528,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u63 Z2814 63),Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4750 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1074 u81 81),Z5508,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2186 u108 108),(R (R Z6950 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3084⟩,⟨⟨(R u79 Z331 79),(R Z4959 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1412,(R Z5833 u112 112),Z1412,Z1412⟩,⟨(R u102 Z2392 102),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u127 Z3248 127)⟩,⟨⟨Z618,Z5086,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6155,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2682,Z7708,Z2682,Z2682⟩,Z3521⟩,⟨⟨(R u15 Z764 15),Z5290,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1998 u40 40),Z6607,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R (R Z2883 u24 24) u40 40),Z3773⟩⟩,⟨⟨⟨Z179,Z4836,Z179,Z179⟩,⟨(R u82 Z1121 82),Z5637,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u44 Z2248 44),(R (R Z7082 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u104 Z392 104),(R Z4995 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1500,(R Z5858 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z688,Z5140,Z688,Z688⟩,⟨(R Z1812 u100 100),Z6338,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2731 113),Z3594⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5312,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2102,Z6708,Z2102,Z2102⟩,(R u113 Z2946 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4096 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5399 u112 112),Z970,Z970⟩,⟨(R u44 Z2140 44),(R (R Z6802 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3002⟩,⟨⟨Z247,(R (R Z4917 u76 76) u112 112),Z247,Z247⟩,⟨(R u90 Z1268 90),Z5699,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2327,(R (R Z7317 u24 24) u88 88),Z2327,Z2327⟩,Z3201⟩,⟨⟨Z481,(R Z5037 u76 76),Z481,Z481⟩,⟨Z1540,Z6015,Z1540,Z1540⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7556 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3325⟩,⟨⟨Z722,(R Z5189 u112 112),Z722,Z722⟩,⟨Z1897,Z6435,Z1897,Z1897⟩,(R u102 Z2789 102),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4735 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1048,(R Z5484 u112 112),Z1048,Z1048⟩,⟨Z2156,Z6847,Z2156,Z2156⟩,(R u127 Z3045 127)⟩,⟨⟨Z290,(R Z4939 u76 76),Z290,Z290⟩,⟨(R Z1388 u92 92),(R Z5739 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2361,(R Z7430 u92 92),Z2361,Z2361⟩,Z3225⟩,⟨⟨(R u15 Z531 15),(R Z5055 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1627 u24 24),Z6091,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R Z7657 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3420⟩,⟨⟨(R u79 Z748 79),Z5246,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1960 102),Z6539,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z2837 127),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4768,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1085,Z5600,Z1085,Z1085⟩,⟨(R u44 Z2191 44),(R (R Z6956 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u44 Z3091 44)⟩,⟨⟨(R u79 Z343 79),(R Z4965 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,Z5842,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z634 15),Z5100,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2691,Z7731,Z2691,Z2691⟩,Z3528⟩,⟨⟨(R u15 Z768 15),Z5296,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2006 104),Z6623,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u104 Z2891 104),Z3814⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4879 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1153 u24 24),(R Z5647 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2252 44),(R (R Z7086 u24 24) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z414 1),(R Z5000 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1508,(R Z5865 u112 112),Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z692,Z5146,Z692,Z692⟩,⟨Z1817,(R (R Z6362 u24 24) u88 88),Z1817,Z1817⟩,(R u113 Z2739 113),Z3614⟩,⟨⟨Z922,Z5341,Z922,Z922⟩,⟨Z2108,(R (R Z6734 u24 24) u88 88),Z2108,Z2108⟩,(R u113 Z2956 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4116 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z5408 u112 112),Z990,Z990⟩,⟨Z2144,Z6808,Z2144,Z2144⟩,(R u90 Z3006 90)⟩,⟨⟨(R Z270 u38 38),(R Z4921 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1321 90),Z5705,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2343,Z7350,Z2343,Z2343⟩,Z3209⟩,⟨⟨(R Z485 u26 26),(R Z5041 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1545 90),Z6039,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7564 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3376⟩,⟨⟨(R u15 Z730 15),Z5195,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1905 102),Z6495,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u102 Z2796 102),Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4740 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1057,Z5493,Z1057,Z1057⟩,⟨Z2170,(R (R Z6887 u24 24) u88 88),Z2170,Z2170⟩,(R u127 Z3056 127)⟩,⟨⟨Z294,(R Z4946 u76 76),Z294,Z294⟩,⟨Z1393,(R Z5749 u112 112),Z1393,Z1393⟩,⟨(R Z2370 u38 38),(R (R (R Z7489 u24 24) u88 88) u92 92),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3229⟩,⟨⟨(R u79 Z556 79),Z5062,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1631 u24 24),(R (R Z6114 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,(R Z7684 u92 92),Z2647,Z2647⟩,Z3458⟩,⟨⟨(R u79 Z753 79),Z5255,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6560,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u127 Z2847 127),Z3760⟩⟩,⟨⟨⟨Z149,Z4782,Z149,Z149⟩,⟨(R Z1100 u24 24),Z5605,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2237 u108 108),(R Z6973 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3119 u92 92)⟩,⟨⟨Z354,(R Z4984 u76 76),Z354,Z354⟩,⟨Z1481,(R Z5848 u112 112),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z648 79),(R Z5123 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1756 102),Z6287,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2697 u100 100),Z7768,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3540⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5301,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6667,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R Z2907 u88 88),Z3826⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4894 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),Z5652,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z7092 u24 24) u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z437 65),(R Z5006 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1515,(R Z5870 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2535 113),(R (R Z7531 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z703,Z5172,Z703,Z703⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z6370 u24 24) u88 88),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2753,Z3618⟩,⟨⟨Z949,Z5352,Z949,Z949⟩,⟨Z2115,(R (R Z6765 u24 24) u88 88),Z2115,Z2115⟩,Z2977,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4543,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1000 82),(R Z5414 u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u44 Z2148 44),(R Z6821 u92 92),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u90 Z3010 90)⟩,⟨⟨Z281,(R Z4926 u76 76),Z281,Z281⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5730,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2348,(R (R Z7401 u24 24) u88 88),Z2348,Z2348⟩,Z3214⟩,⟨⟨(R u90 Z502 90),(R Z5046 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6051,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z7594,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3395⟩,⟨⟨(R u15 Z739 15),Z5209,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1923,Z6511,Z1923,Z1923⟩,Z2801,Z3729⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4746 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,(R Z5504 u112 112),Z1069,Z1069⟩,⟨Z2182,(R (R Z6946 u24 24) u88 88),Z2182,Z2182⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z308 15),(R Z4951 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1402,(R Z5819 u112 112),Z1402,Z1402⟩,⟨(R u102 Z2382 102),(R (R Z7497 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u44 Z580 44),Z5072,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6132,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u36 Z2666 36),Z7694,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3498⟩,⟨⟨(R u15 Z760 15),Z5265,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1968 102),Z6580,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2855,Z3764⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4798,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 Z1109 82),Z5630,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6989,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4988 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1495,(R Z5853 u112 112),Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z659 79),(R Z5134 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,Z6306,Z1791,Z1791⟩,(R u49 Z2706 49),Z3560⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R Z5308 u112 112),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2083,Z6692,Z2083,Z2083⟩,(R u49 Z2927 49),Z3831⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4906 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,Z5660,Z1181,Z1181⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7114 u92 92),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3185⟩,⟨⟨(R u65 Z449 65),(R Z5010 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1528,Z5959,Z1528,Z1528⟩,⟨(R u49 Z2543 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z709,Z5177,Z709,Z709⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z6387 u24 24) u88 88),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2768,Z3635⟩,⟨⟨Z961,Z5362,Z961,Z961⟩,⟨Z2131,Z6790,Z2131,Z2131⟩,(R Z2990 u26 26),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4055 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u81 81),Z5372,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u44 Z2137 44),(R (R Z6797 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z2997⟩,⟨⟨(R u65 Z238 65),(R Z4914 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1264 90),Z5692,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,(R (R Z7310 u24 24) u88 88),Z2300,Z2300⟩,Z3197⟩,⟨⟨Z460,(R Z5034 u76 76),Z460,Z460⟩,⟨(R u90 Z1537 90),Z5992,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2568 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3318⟩,⟨⟨Z719,Z5186,Z719,Z719⟩,⟨(R Z1893 u38 38),(R (R Z6398 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2783,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4729,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5441,Z1025,Z1025⟩,⟨Z2153,Z6836,Z2153,Z2153⟩,(R u63 Z3031 63)⟩,⟨⟨Z287,(R Z4935 u76 76),Z287,Z287⟩,⟨Z1357,Z5735,Z1357,Z1357⟩,⟨Z2355,(R (R Z7410 u24 24) u88 88),Z2355,Z2355⟩,Z3220⟩,⟨⟨Z512,(R (R Z5052 u76 76) u112 112),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6071,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z7643 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3415⟩,⟨⟨(R u79 Z745 79),(R Z5243 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1955 102),Z6532,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u63 Z2815 63),Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4753,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1075 u81 81),Z5587,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2187,(R (R Z6951 u24 24) u88 88),Z2187,Z2187⟩,(R u44 Z3085 44)⟩,⟨⟨(R u79 Z334 79),(R Z4960 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1413,(R Z5834 u112 112),Z1413,Z1413⟩,⟨(R u102 Z2394 102),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z621 15),Z5087,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z7709,Z2684,Z2684⟩,Z3524⟩,⟨⟨(R u15 Z765 15),Z5292,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2001 u40 40),Z6615,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z2884 u24 24) u40 40),Z3774⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4852,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1126 u88 88),(R Z5639 u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u44 Z2249 44),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u104 Z394 104),(R Z4997 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1502,(R Z5859 u112 112),Z1502,Z1502⟩,⟨(R u113 Z2526 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z689,Z5141,Z689,Z689⟩,⟨(R Z1813 u100 100),(R (R Z6350 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2732 113),Z3595⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5323 u112 112),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2104,Z6713,Z2104,Z2104⟩,(R u113 Z2952 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4100 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z5402,Z978,Z978⟩,⟨Z2141,(R (R Z6803 u24 24) u88 88),Z2141,Z2141⟩,Z3003⟩,⟨⟨Z258,(R Z4918 u76 76),Z258,Z258⟩,⟨Z1277,(R Z5702 u112 112),Z1277,Z1277⟩,⟨Z2328,(R (R Z7318 u24 24) u88 88),Z2328,Z2328⟩,Z3202⟩,⟨⟨(R Z482 u26 26),(R (R Z5038 u76 76) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1541,Z6020,Z1541,Z1541⟩,⟨(R u113 Z2572 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3326⟩,⟨⟨Z723,Z5190,Z723,Z723⟩,⟨(R u102 Z1899 102),Z6440,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u102 Z2791 102),Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4736 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,Z5486,Z1051,Z1051⟩,⟨Z2167,Z6879,Z2167,Z2167⟩,(R u127 Z3049 127)⟩,⟨⟨(R u102 Z291 102),(R Z4940 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1389 u92 92),(R Z5743 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2364,(R Z7432 u92 92),Z2364,Z2364⟩,Z3226⟩,⟨⟨(R u79 Z550 79),(R Z5056 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1628 u24 24),Z6092,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R Z7663 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3434⟩,⟨⟨(R u79 Z749 79),Z5247,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6547,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u127 Z2840 127),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,Z5601,Z1086,Z1086⟩,⟨Z2229,(R (R Z6957 u24 24) u88 88),Z2229,Z2229⟩,Z3099⟩,⟨⟨(R u79 Z344 79),(R Z4979 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,(R Z5843 u112 112),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z645 79),Z5115,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R (R Z6238 u24 24) u88 88),Z1712,Z1712⟩,⟨(R Z2694 u100 100),Z7765,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3531⟩,⟨⟨(R u79 Z786 79),Z5297,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2009 104),Z6624,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2896,Z3816⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4885 u112 112),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1154 u24 24),(R Z5648 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z7087 u24 24) u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z415 1),(R Z5001 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1509,Z5867,Z1509,Z1509⟩,⟨(R u113 Z2531 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z694,Z5147,Z694,Z694⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z6363 u24 24) u88 88),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u113 Z2744 113),Z3615⟩,⟨⟨Z924,Z5345,Z924,Z924⟩,⟨Z2110,(R Z6736 u92 92),Z2110,Z2110⟩,(R u113 Z2958 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4119 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z995 u24 24),Z5411,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2145,Z6815,Z2145,Z2145⟩,(R u90 Z3007 90)⟩,⟨⟨(R Z272 u38 38),(R Z4922 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5706,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2344,(R (R Z7398 u24 24) u88 88),Z2344,Z2344⟩,Z3210⟩,⟨⟨(R u90 Z491 90),(R (R Z5043 u76 76) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1546,Z6043,Z1546,Z1546⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7565 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3378⟩,⟨⟨(R u15 Z732 15),Z5197,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1906 102),Z6496,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z2797,Z3697⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4743 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1058,(R Z5495 u112 112),Z1058,Z1058⟩,⟨Z2171,(R Z6889 u92 92),Z2171,Z2171⟩,(R u127 Z3057 127)⟩,⟨⟨Z300,(R (R Z4948 u76 76) u112 112),Z300,Z300⟩,⟨Z1399,Z5750,Z1399,Z1399⟩,⟨(R Z2372 u38 38),(R (R Z7491 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z557 79),(R Z5069 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z6115 u24 24) u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2660,(R Z7685 u92 92),Z2660,Z2660⟩,Z3460⟩,⟨⟨(R u79 Z757 79),Z5257,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6563,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u127 Z2849 127),Z3761⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4784,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1101 u18 18),Z5606,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2238 u108 108),(R Z6978 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4985 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1482,(R Z5849 u112 112),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7512 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z656 79),Z5125,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u100 100),(R (R Z6294 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2698 u100 100),Z7839,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5303 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6668,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,Z2912,Z3827⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4901,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),Z5655,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z7093 u24 24) u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z441 65),(R Z5007 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1516,(R Z5871 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z704,Z5173,Z704,Z704⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z6371 u24 24) u88 88),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2755,Z3619⟩,⟨⟨Z950,Z5356,Z950,Z950⟩,⟨Z2116,(R (R Z6779 u24 24) u88 88),Z2116,Z2116⟩,Z2986,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4657 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z5416,Z1006,Z1006⟩,⟨(R u44 Z2149 44),(R Z6825 u92 92),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u90 Z3011 90)⟩,⟨⟨(R u102 Z282 102),(R Z4930 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5731,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2349,(R (R Z7403 u24 24) u88 88),Z2349,Z2349⟩,Z3215⟩,⟨⟨Z503,(R (R Z5047 u76 76) u112 112),Z503,Z503⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6059,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7639 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3397⟩,⟨⟨(R u15 Z741 15),(R Z5218 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6512,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z2806,Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4747 u76 76) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1070 u81 81),(R Z5505 u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2183 u108 108),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3071⟩,⟨⟨(R u15 Z309 15),(R Z4953 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,(R Z5824 u112 112),Z1403,Z1403⟩,⟨(R u102 Z2383 102),(R (R Z7498 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u44 Z581 44),Z5081,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6139,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2667 36),Z7697,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3501⟩,⟨⟨(R u15 Z761 15),Z5266,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1969 102),Z6592,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2859,Z3765⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4809 u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1111,(R Z5634 u112 112),Z1111,Z1111⟩,⟨(R u44 Z2245 44),(R (R Z7054 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3124⟩,⟨⟨(R u104 Z383 104),(R Z4989 u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1496,Z5855,Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z660 79),Z5135,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,Z6311,Z1809,Z1809⟩,(R u49 Z2707 49),Z3575⟩,⟨⟨(R u82 Z903 82),(R Z5309 u112 112),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2084,Z6695,Z2084,Z2084⟩,(R u49 Z2932 49),Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4908 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨(R u44 Z2261 44),(R Z7116 u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3186⟩,⟨⟨(R u65 Z450 65),(R Z5011 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1529,Z5970,Z1529,Z1529⟩,⟨(R u49 Z2544 49),(R (R Z7542 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z710,(R Z5179 u112 112),Z710,Z710⟩,⟨(R u36 Z1834 36),(R (R Z6388 u24 24) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2776 u38 38),Z3637⟩,⟨⟨Z962,Z5365,Z962,Z962⟩,⟨Z2133,(R (R Z6793 u24 24) u88 88),Z2133,Z2133⟩,(R Z2991 u26 26),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23387 ok23387)
