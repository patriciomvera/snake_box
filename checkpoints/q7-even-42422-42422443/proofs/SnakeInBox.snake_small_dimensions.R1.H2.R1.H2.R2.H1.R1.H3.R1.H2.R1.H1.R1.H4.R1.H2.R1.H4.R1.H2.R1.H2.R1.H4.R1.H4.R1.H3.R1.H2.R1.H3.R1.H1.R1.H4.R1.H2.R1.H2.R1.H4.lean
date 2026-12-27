import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s21378 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7600923328666862616592) (lf 90117) (lf 90117)) (node (lf 8633913991695749628042) (lf 9298276037806919712880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 9002902897670079692812) (lf 48933972369429) (lf 48933972369429)) (lf 9445854497302006923448)) (node (node (lf 1155085) (lf 927827290783072284) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 105014769303588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 990883183660941348) (lf 778327) (lf 778327)) (lf 2105597)) (node (node (lf 810733704834072708) (lf 9150395804158429397038) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311931) (lf 1044953867785855064) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117024664621465828) (lf 9002839868166017318962) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3547567)) (node (node (lf 270359) (lf 7896134310629814681664) (lf 270359) (lf 270359)) (node (lf 860249) (lf 8560090965708674318344) (lf 860249) (lf 860249)) (node (lf 16309182643) (lf 8560235117180634153034) (lf 16309182643) (lf 16309182643)) (lf 3441021))) (node (node (node (lf 1204363) (lf 981863889644453904) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 909832137216704520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 6789149498030877360148) (lf 119311441748119) (lf 119311441748119)) (lf 70926889558125)) (node (node (lf 112710479126669) (lf 9298275991627431346204) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 860280998456541222) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1044936275599491108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 14563860617) (lf 7527136372163099492404) (lf 14563860617) (lf 14563860617)) (node (lf 139101174472885) (lf 6936606350433440595976) (lf 139101174472885) (lf 139101174472885)) (node (lf 1941613) (lf 8707709980683172020280) (lf 1941613) (lf 1941613)) (lf 3342675)) (node (node (lf 4362346525) (lf 9298239982621621616704) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 8560136001704948105224) (lf 1679437) (lf 1679437)) (lf 139104933028083) (lf 112155823800355))) (node (node (node (lf 2617319431) (lf 927827290380107804) (lf 2617319431) (lf 2617319431)) (node (lf 100617462112403) (lf 105012755988492) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 7453313349478921994260) (lf 1794139) (lf 1794139)) (lf 9445872513900345131196)) (node (node (lf 7600842263877932630150) (lf 102260219002920) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136309) (lf 1098976173398679602) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564517) (lf 1044953867785797668) (lf 7852564517) (lf 7852564517)) (lf 3473695)) (node (node (lf 10537361555) (lf 9150548929844295155764) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 8559955857719852957704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 8560262128882793775160) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 56628003282983) (lf 981897974504915022) (lf 56628003282983) (lf 56628003282983)) (node (lf 1062970472097464460) (lf 8560280116893024223240) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16712130775) (lf 9150287701274697891856))) (node (node (node (lf 9731907719) (lf 9150404801462079504412) (lf 9731907719) (lf 9731907719)) (node (lf 33538661834773) (lf 105013292859412) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718556749) (lf 9002902902068126203924) (lf 68725718556749) (lf 68725718556749)) (lf 2056439)) (node (node (lf 12013723795) (lf 1117005965339246632) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1098987173548294214) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 8560235097389424853030) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 51131384569869) (lf 9298276005921082507318) (lf 51131384569869) (lf 51131384569869)) (node (lf 5839118407) (lf 6272640657369000624136) (lf 5839118407) (lf 5839118407)) (node (lf 16175194345) (lf 8117540273311982485564) (lf 16175194345) (lf 16175194345)) (lf 3178869)) (node (node (lf 57727112224777) (lf 1135024762163740756) (lf 57727112224777) (lf 57727112224777)) (node (lf 630801) (lf 9002812825677532119052) (lf 630801) (lf 630801)) (lf 113643749955258445950812216) (lf 783705505637187600)))) (node (node (node (node (lf 90119) (lf 8855301925681393827856) (lf 90119) (lf 90119)) (node (lf 15906349227) (lf 860264503768612872) (lf 15906349227) (lf 15906349227)) (node (lf 64327672078421) (lf 8707809035685718540300) (lf 64327672078421) (lf 64327672078421)) (lf 8389615675)) (node (node (lf 42333143965709) (lf 9298086840443081441308) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996995733) (lf 108864469516324) (lf 103915996995733) (lf 103915996995733)) (node (lf 1802456) (lf 828755793682972708) (lf 1802456) (lf 1802456)) (lf 17249018049)) (node (node (lf 5838921751) (lf 963865983540953134) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977629) (lf 1044956066809110620) (lf 35738221977629) (lf 35738221977629)) (node (lf 136355549880548) (lf 9002902918560800620594) (lf 136355549880548) (lf 136355549880548)) (lf 3195211)) (node (node (lf 778267) (lf 9298086860234290741312) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 7453313342881852227592) (lf 1663051) (lf 1663051)) (node (lf 68727329415253) (lf 8707854110164899299410) (lf 68727329415253) (lf 68727329415253)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 8043744265628499492880) (lf 1409359877) (lf 1409359877)) (node (lf 1581201) (lf 972852292678778888) (lf 1581201) (lf 1581201)) (node (lf 118211661586583) (lf 9002758786880050085908) (lf 118211661586583) (lf 118211661586583)) (lf 68726792364093)) (node (node (lf 7526974222789667537028) (lf 864790088797028392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 909832139229970470) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 945859281344233508) (lf 1876131) (lf 1876131)) (lf 3260685)) (node (node (lf 14564139157) (lf 9150449850652492824628) (lf 14564139157) (lf 14564139157)) (node (lf 16980091061) (lf 8559919828922833928200) (lf 16980091061) (lf 16980091061)) (node (lf 13429788193594314408012) (lf 8117459206319666413624) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3490135)) (node (node (lf 352291) (lf 9150512914241415659596) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 8117459179931387346952) (lf 59928551710733) (lf 59928551710733)) (lf 1135043461982863588) (lf 702640709391581200))) (node (node (node (lf 9597689991) (lf 1080949679992406044) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 891817738975625228) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 8707691946493453205524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872510601273245884)) (node (node (lf 10035172900632860393480) (lf 927847081589604392) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953542185) (lf 1044940129259290680) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443613413) (lf 9002812839971183280166) (lf 16443613413) (lf 16443613413)) (lf 3195173)) (node (node (lf 12550627475) (lf 9298239976024551850036) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 765686706262540296) (lf 17248559289) (lf 17248559289)) (node (lf 7449960495) (lf 9003002001051137835064) (lf 7449960495) (lf 7449960495)) (lf 3342691)) (node (node (lf 1035927981531652258) (lf 8043744299713359953998) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532717255) (lf 9003074032256896827400) (lf 131405532717255) (lf 131405532717255)) (lf 16577781975) (lf 819734300642836496))) (node (node (node (lf 2885787659) (lf 9150422815860589019164) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 860288693830090772) (lf 64324987412501) (lf 64324987412501)) (node (lf 12839492372788973043788) (lf 8560262109091584475156) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 2023615)) (node (node (lf 14161436819) (lf 131948912214056) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 1044946177043005514) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 9003056034351061729318) (lf 15503777959) (lf 15503777959)) (lf 3473719)) (node (node (lf 86322065875085) (lf 9150449853951027707962) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 7969741112153366380552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990771) (lf 9003002003250161090620) (lf 1990771) (lf 1990771)) (lf 3252619)) (node (node (lf 10920940896786378440712) (lf 1117024657037197396) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728595) (lf 7969822179145682452492) (lf 1728595) (lf 1728595)) (lf 136905775554793) (lf 7600869285471334072336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896125277042280857616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906349197) (lf 105012487553032) (lf 15906349197) (lf 15906349197)) (node (lf 12544308438262711230546) (lf 9003056020057410568204) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16980599003)) (node (node (lf 9887797112474035109892) (lf 1134992876326518812) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702859493557) (lf 115461539381284) (lf 134702859493557) (lf 134702859493557)) (node (lf 876645) (lf 891810587452260388) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 1761431) (lf 6863008549512073887796) (lf 1761431) (lf 1761431)) (node (lf 106115557187765) (lf 1062977062656868447) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315742795) (lf 9003056040948131495986) (lf 7315742795) (lf 7315742795)) (lf 3342667)) (node (node (lf 1269911) (lf 1116998268757901376) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 8560117987306438590472) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867061) (lf 9003056061838852423768) (lf 68727597867061) (lf 68727597867061)) (lf 702640711203520528))) (node (node (node (lf 2483200005) (lf 9298140877041540218896) (lf 2483200005) (lf 2483200005)) (node (lf 131954281660560) (lf 1044940126038065160) (lf 131954281660560) (lf 131954281660560)) (node (lf 1777753) (lf 9002776801278559600660) (lf 1777753) (lf 1777753)) (lf 139105067245789)) (node (node (lf 9731956871) (lf 1135006070465789992) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 1044940128051331110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 1062952873400696868) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 118759605059732) (lf 9150503893848021368884) (lf 118759605059732) (lf 118759605059732)) (node (lf 516151) (lf 6272559592575707807752) (lf 516151) (lf 516151)) (node (lf 15906726093) (lf 7748542339243313807416) (lf 15906726093) (lf 15906726093)) (lf 3473755)) (node (node (lf 1466531) (lf 1080976068271833164) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 9002920909869565952008) (lf 59929625468941) (lf 59929625468941)) (lf 1135043461982748852) (lf 6862891436130552741904))) (node (node (node (lf 11208351879) (lf 783712102706954268) (lf 11208351879) (lf 11208351879)) (node (lf 8929061900174174208146) (lf 945832893937762316) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1126020867820241098) (lf 7748479269057321205780) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1007711)) (node (node (lf 1204243) (lf 1135012667535654952) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 990895278490615868) (lf 12416639157) (lf 12416639157)) (node (lf 7047274567) (lf 8117396146029278461990) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 14698373275) (lf 7896134305132256542774) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 891787497707962376) (lf 680003) (lf 680003)) (node (lf 16175194287) (lf 8707755018878469062716) (lf 16175194287) (lf 16175194287)) (lf 3244397)) (node (node (lf 31338833174565) (lf 9150566958536455831630) (lf 31338833174565) (lf 31338833174565)) (node (lf 130855776895118) (lf 8559955859918876213260) (lf 130855776895118) (lf 130855776895118)) (lf 66528440295481) (lf 927820693310341136))) (node (node (node (lf 10403029131) (lf 864776895999770652) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 972858889748545556) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853149) (lf 9003056024455457079316) (lf 14832853149) (lf 14832853149)) (lf 8658067577)) (node (node (lf 10182981046450943836164) (lf 1080981565829988392) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 1098989367538212938) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8121098345) (lf 8560136020396645777450) (lf 8121098345) (lf 8121098345)) (lf 3440955)) (node (node (lf 121506572181645) (lf 8043744288718243676218) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457663250566) (lf 9002758780282980319240) (lf 126457663250566) (lf 126457663250566)) (node (lf 16577896691) (lf 9002920943954426413126) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 58827831894059) (lf 9150566962934502342742) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 7305757406889440149516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905641238713) (lf 8855247882485865283600)))) (node (node (node (node (lf 1335429) (lf 8043708236831480463376) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 860285394489851912) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 846758097832935444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16846119099)) (node (node (lf 10537246859) (lf 8855419025868775440412) (lf 10537246859) (lf 10537246859)) (node (lf 1098981675520925874) (lf 127556167467044) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 843811) (lf 891813885987192868) (lf 843811) (lf 843811)) (lf 3285391)) (node (node (lf 10134659209) (lf 9297978767246163886132) (lf 10134659209) (lf 10134659209)) (node (lf 12685107357) (lf 5460866824533992112136) (lf 12685107357) (lf 12685107357)) (node (lf 16040943819) (lf 7748479288848530505784) (lf 16040943819) (lf 16040943819)) (lf 3195219)) (node (node (lf 1564823) (lf 9150548936441364922432) (lf 1564823) (lf 1564823)) (node (lf 981897982156300426) (lf 7453331357280361742344) (lf 981897982156300426) (lf 981897982156300426)) (lf 112434676557187077582258228) (lf 1116991674574110772))) (node (node (node (lf 10000375941) (lf 819740897712603164) (lf 10000375941) (lf 10000375941)) (node (lf 63225878454323) (lf 1098953083654234120) (lf 63225878454323) (lf 63225878454323)) (node (lf 8120901717) (lf 8560090972305744085012) (lf 8120901717) (lf 8120901717)) (lf 141304224719037)) (node (node (lf 13892706443) (lf 1080963973643681832) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1044940128856637490) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 1044943972181000228) (lf 7852597349) (lf 7852597349)) (lf 3440925)) (node (node (lf 3959660571) (lf 1080962874132299828) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 7305577260705321746440) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 7969939296925250109496) (lf 16980484325) (lf 16980484325)) (lf 3277149)) (node (node (lf 88255274414891845003001860) (lf 9298122895628379537484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793849485) (lf 8707809033486695284744) (lf 121509793849485) (lf 121509793849485)) (lf 8121147447) (lf 702640712344371216))) (node (node (node (lf 13356032135) (lf 8855247889082935050268) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579237) (lf 1062954524816015372) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 8707709960891962720276) (lf 1810525) (lf 1810525)) (lf 2105595)) (node (node (lf 10134659219) (lf 1135019264605519912) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 972886377539240006) (lf 16711622837) (lf 16711622837)) (node (lf 16040927463) (lf 8560136018197622521894) (lf 16040927463) (lf 16040927463)) (lf 3309867)) (node (node (lf 18143888187405) (lf 8043744286519220420662) (lf 18143888187405) (lf 18143888187405)) (node (lf 15302492292) (lf 990866690986508296) (lf 15302492292) (lf 15302492292)) (node (lf 8855513644349823500462) (lf 7969939299124273365052) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391)) (node (node (lf 57728185999399) (lf 9298276019115222040654) (lf 57728185999399) (lf 57728185999399)) (node (lf 925775) (lf 846753699786424332) (lf 925775) (lf 925775)) (lf 70926621024313) (lf 1080943082922639376))) (node (node (node (lf 11476885643) (lf 918820091528314908) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299813) (lf 1062930883168428052) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353181) (lf 846767993437601828) (lf 16980353181) (lf 16980353181)) (lf 8658034753)) (node (node (lf 12147925139) (lf 1117024657037197352) (lf 12147925139) (lf 12147925139)) (node (lf 9224227823600260169882) (lf 1044950569250971730) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205487820840) (lf 9003056036550084984874) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408193)) (node (node (lf 990878240020267148) (lf 9298276008120105762874) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581641) (lf 8560054936911655288840) (lf 581641) (lf 581641)) (node (lf 16577880275) (lf 8560280150977884684358) (lf 16577880275) (lf 16577880275)) (lf 3219847)) (node (node (lf 12550791339) (lf 9298276023513268551766) (lf 12550791339) (lf 12550791339)) (node (lf 119861130453138) (lf 8707709956493916209164) (lf 119861130453138) (lf 119861130453138)) (lf 9445854497302812360920) (lf 9297978747454954586128))))) (node (node (node (node (node (lf 155653) (lf 864770298930003984) (lf 155653) (lf 155653)) (node (lf 1548459) (lf 105015306608690) (lf 1548459) (lf 1548459)) (node (lf 64327672045651) (lf 8560199054298754662412) (lf 64327672045651) (lf 64327672045651)) (lf 9445854496202495295672)) (node (node (lf 15944059559947) (lf 7896134290838605381660) (lf 15944059559947) (lf 15944059559947)) (node (lf 103916265447603) (lf 105015306240036) (lf 103916265447603) (lf 103916265447603)) (node (lf 778319) (lf 1044926379994693668) (lf 778319) (lf 778319)) (lf 17249050817)) (node (node (lf 1237015) (lf 864786791604420654) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 1062968266563772504) (lf 33539064504349) (lf 33539064504349)) (node (lf 131957033582820) (lf 8117414167024857743410) (lf 131957033582820) (lf 131957033582820)) (lf 3162439)) (node (node (lf 778273) (lf 8043708263219759530048) (lf 778273) (lf 778273)) (node (lf 729097) (lf 9002812823478508863496) (lf 729097) (lf 729097)) (node (lf 2007157) (lf 8707908148962381332554) (lf 2007157) (lf 2007157)) (lf 3506557))) (node (node (node (lf 729663413244969092) (lf 1080943082922999824) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1581231) (lf 909801897895477256) (lf 1581231) (lf 1581231)) (node (lf 135804250415303) (lf 6936723450620822208532) (lf 135804250415303) (lf 135804250415303)) (lf 68727329366109)) (node (node (lf 13758505101) (lf 95663149137960) (lf 13758505101) (lf 13758505101)) (node (lf 31339772796967) (lf 860285396503117862) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 1098979471933243428) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 14564139159) (lf 7600923348458071916596) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 7305541231908302716936) (lf 12953559197) (lf 12953559197)) (node (lf 68727060930637) (lf 9002857885863061717048) (lf 68727060930637) (lf 68727060930637)) (lf 3424597)) (node (node (lf 4362346513) (lf 9298276011418640646208) (lf 4362346513) (lf 4362346513)) (node (lf 7315497035) (lf 8707709954294892953608) (lf 7315497035) (lf 7315497035)) (lf 139104933028069) (lf 117653516222499))) (node (node (node (lf 4764803079) (lf 85767544438812) (lf 4764803079) (lf 4764803079)) (node (lf 133602945179827) (lf 860278797688422412) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278219) (lf 7969822183543728963604) (lf 51133398278219) (lf 51133398278219)) (lf 9445872513900345000124)) (node (node (lf 1187857) (lf 1080966172666970152) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 945860937456959544) (lf 35737953558569) (lf 35737953558569)) (node (lf 15906709733) (lf 1062977062656868388) (lf 15906709733) (lf 15906709733)) (lf 3490079)) (node (node (lf 10537361547) (lf 8855419039062914973748) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 8707529810309797806088) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211047) (lf 8707836081472738623544) (lf 7584211047) (lf 7584211047)) (lf 3228003)) (node (node (lf 56628003266567) (lf 1080977167783460942) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 9003001974662858768392) (lf 1695823) (lf 1695823)) (lf 16712130743) (lf 9297861653864642740240))) (node (node (node (lf 9731907717) (lf 7084387479601361141788) (lf 9731907717) (lf 9731907717)) (node (lf 64325524299827) (lf 81370236092436) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995575837) (lf 8560199058696801173524) (lf 51132995575837) (lf 51132995575837)) (lf 2056431)) (node (node (lf 14161207443) (lf 1135020364117164072) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 1098987168514957382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 8560262118987189125158) (lf 16040911015) (lf 16040911015)) (lf 3375413)) (node (node (lf 85837127537679366701088780) (lf 7600923351756606799930) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6912925767) (lf 6789149491433807593480) (lf 6912925767) (lf 6912925767)) (node (lf 16175177961) (lf 8560262131081817030716) (lf 16175177961) (lf 16175177961)) (lf 3277173)) (node (node (lf 57728185999369) (lf 1080983764853276756) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583932433) (lf 6936804511016068513804) (lf 7583932433) (lf 7583932433)) (lf 113643491687329514818043960) (lf 9297942718657935556624)))) (node (node (node (node (lf 155655) (lf 9150449830861283524624) (lf 155655) (lf 155655)) (node (lf 1548429) (lf 630578720997998600) (lf 1548429) (lf 1548429)) (node (lf 51133264076821) (lf 9002956940865608237068) (lf 51133264076821) (lf 51133264076821)) (lf 8255135803)) (node (node (lf 81000833945388945089052676) (lf 963856087936303132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702859460787) (lf 108858027065380) (lf 134702859460787) (lf 134702859460787)) (node (lf 17181671640) (lf 1044928579017981988) (lf 17181671640) (lf 17181671640)) (lf 2105585)) (node (node (lf 1237139) (lf 1080959575597416494) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 1062970465587028060) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925227) (lf 9002920932959310135346) (lf 1925227) (lf 1925227)) (lf 3244363)) (node (node (lf 778263) (lf 963875879145603136) (lf 778263) (lf 778263)) (node (lf 99740291233317385855918146) (lf 7748461248061741924360) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727329415221) (lf 8707908153360427843666) (lf 68727329415221) (lf 68727329415221)) (lf 3408255))) (node (node (node (lf 2483101701) (lf 9150548910053085855760) (lf 2483101701) (lf 2483101701)) (node (lf 1974465) (lf 990896930509520904) (lf 1974465) (lf 1974465)) (node (lf 972895731106496662) (lf 6789167512429386874900) (lf 972895731106496662) (lf 972895731106496662)) (lf 114852675792889672658419772)) (node (node (lf 3154255887) (lf 963869282075574312) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 945860936248999974) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 972880879511109668) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 14564139145) (lf 9298023803242437673012) (lf 14564139145) (lf 14564139145)) (node (lf 9298023808194401697948) (lf 9002641686692668473352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788191944845590604) (lf 8560181064089500958776) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359067)) (node (node (lf 417827) (lf 9298086866831360507980) (lf 417827) (lf 417827)) (node (lf 7315628109) (lf 8707754990291166740488) (lf 7315628109) (lf 7315628109)) (lf 1135043461982863540) (lf 6420169578360718196752))) (node (node (node (lf 10134560903) (lf 1116978477548240924) (lf 10134560903) (lf 10134560903)) (node (lf 6863008549520194945170) (lf 891789698409218060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439179) (lf 9002839851673342902292) (lf 121510733439179) (lf 121510733439179)) (lf 1056887)) (node (node (lf 9731956873) (lf 105558753935400) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023605) (lf 1044936275599810616) (lf 66524816023605) (lf 66524816023605)) (node (lf 1941733) (lf 6936804525309719674918) (lf 1941733) (lf 1941733)) (lf 3227941)) (node (node (lf 14698111123) (lf 9298276004821570879540) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151800) (lf 801715503818375176) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927727) (lf 8707908139066776682552) (lf 7449927727) (lf 7449927727)) (lf 3211625)) (node (node (lf 1035923583015338118) (lf 8855401038958056620110) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813078204559) (lf 666609713080860684) (lf 113813078204559) (lf 113813078204559)) (lf 16577781943) (lf 837748699420753936))) (node (node (node (lf 5033271307) (lf 9297996768450533867548) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286629) (lf 891794096455729172) (lf 33538930286629) (lf 33538930286629)) (node (lf 12839352759550854397980) (lf 9002983966861419020308) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 1958079)) (node (node (lf 1220629) (lf 136347495596072) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1044946171204460618) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908841) (lf 9002812842170206535722) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 103914386186389) (lf 9298023806540972556346) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 8117315064743311228936) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679251) (lf 8707908141265799938108) (lf 7852679251) (lf 7852679251)) (lf 3375481)) (node (node (lf 10920940896786378424328) (lf 1135039055815114836) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 50033618231379) (lf 8117396131735627300876) (lf 50033618231379) (lf 50033618231379)) (lf 136905775456441) (lf 810727103401459728)))) (node (node (node (node (lf 1106053) (lf 9150503874056812068880) (lf 1106053) (lf 1106053)) (node (lf 129754989936780) (lf 74773166325768) (lf 129754989936780) (lf 129754989936780)) (node (lf 12544308438262711230484) (lf 747678904554389524) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 16980598971)) (node (node (lf 9887797112474236461060) (lf 8043744272225569259548) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 134702591025301) (lf 115455096930340) (lf 134702591025301) (lf 134702591025301)) (node (lf 942181) (lf 1044932977064558628) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 12282159251) (lf 7084369478396991160372) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 1099005865245966440) (lf 12953559227) (lf 12953559227)) (node (lf 7315742763) (lf 9003074055346641010738) (lf 7315742763) (lf 7315742763)) (lf 3211601)) (node (node (lf 1269903) (lf 1135012667535818816) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 8707691939896383438856) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528305913909) (lf 9003074085033454960744) (lf 66528305913909) (lf 66528305913909)) (lf 98960543219752))) (node (node (node (lf 9463472261) (lf 9150666003643397701648) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 1044909887320743944) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 6789203541226405904404) (lf 5973401685) (lf 5973401685)) (lf 139105067245757)) (node (node (lf 11745239183) (lf 864791188308672552) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 1062954526560845862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089999768121016482) (lf 1098981670956531748) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3277077)) (node (node (lf 118759605059720) (lf 8855364995867386429492) (lf 118759605059720) (lf 118759605059720)) (node (lf 516143) (lf 6567707497755597504520) (lf 516143) (lf 516143)) (node (lf 16175177957) (lf 7969903268128231079992) (lf 16175177957) (lf 16175177957)) (lf 3490139)) (node (node (lf 10773132748219717271556) (lf 1117004865827668044) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14832738507) (lf 7969939270536971042824) (lf 14832738507) (lf 14832738507)) (lf 2023543) (lf 7084252365015470014480))) (node (node (node (lf 13355835527) (lf 6715425576528734748700) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 990868890211549196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020867820241050) (lf 7969840197942238478356) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 974943)) (node (node (lf 3422724115) (lf 112155823800360) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 1044938474623066172) (lf 12953526455) (lf 12953526455)) (node (lf 7047274535) (lf 8560118003799113007142) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 8043618171440365453450) (lf 9298086854736732602422) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369609349) (lf 909801896485879816) (lf 15369609349) (lf 15369609349)) (node (lf 16040943823) (lf 8117477222917199183932) (lf 16040943823) (lf 16040943823)) (lf 3260781)) (node (node (lf 22542605918217) (lf 9298140911126400680014) (lf 22542605918217) (lf 22542605918217)) (node (lf 130855776862350) (lf 9002677717688710758412) (lf 130855776862350) (lf 130855776862350)) (lf 66528306077785) (lf 79170474672144))) (node (node (node (lf 13624254603) (lf 8855301932278463594524) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 1044940126843371540) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053766813) (lf 9003074038853966594068) (lf 139103053766813) (lf 139103053766813)) (lf 8658067569)) (node (node (lf 10182981059645083369476) (lf 1117010363385823272) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029098) (lf 972892974609006674) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642281) (lf 7969885246033140170794) (lf 66528037642281) (lf 66528037642281)) (lf 3506491)) (node (node (lf 121508719730837) (lf 9298122885732774887482) (lf 121508719730837) (lf 121508719730837)) (node (lf 126458200121478) (lf 6789167505832317108232) (lf 126458200121478) (lf 126458200121478)) (node (lf 16846332147) (lf 7969939304621831503942) (lf 16846332147) (lf 16846332147)) (lf 3506553)) (node (node (lf 10994736881380318601250) (lf 9298140915524447191126) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020455122562727954) (lf 7748479264659274694668) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905641107641) (lf 9150395787665754980368)))) (node (node (node (node (lf 1138823) (lf 9150512881256066826256) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 801715506838388744) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151126) (lf 891794094777729044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9298289549712696230074)) (node (node (lf 86321394720901) (lf 9150566931048665137180) (lf 86321394720901) (lf 86321394720901)) (node (lf 1098979476296319124) (lf 127550328922148) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942187) (lf 945857082320945188) (lf 942187) (lf 942187)) (lf 3293443)) (node (node (lf 12416376981) (lf 7084387492795500675124) (lf 12416376981) (lf 12416376981)) (node (lf 16980091067) (lf 630578717038575624) (lf 16980091067) (lf 16980091067)) (node (lf 16846250187) (lf 7969840217733447778360) (lf 16846250187) (lf 16846250187)) (lf 3227987)) (node (node (lf 1564815) (lf 9298122889031309770816) (lf 1564815) (lf 1564815)) (node (lf 1053955576194228362) (lf 7748479262460251439112) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 112434528969722038816768052) (lf 1116991671687995444))) (node (node (node (lf 1155205) (lf 837755296490520604) (lf 1155205) (lf 1155205)) (node (lf 92487031301390908245950482) (lf 1098983321566609416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777879) (lf 9002812830075578630164) (lf 1777879) (lf 1777879)) (lf 139104664527037)) (node (node (lf 11745222791) (lf 1116992771199516712) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1044932977064927282) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 1098987168514752548) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 6107144219) (lf 1116991671688134708) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 7453151213295266594824) (lf 1564847) (lf 1564847)) (node (lf 15906676941) (lf 8117513249515194957880) (lf 15906676941) (lf 15906676941)) (lf 3293533)) (node (node (lf 10773348927598900822020) (lf 9150666036628746534988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906611405) (lf 9002956938666584981512) (lf 15906611405) (lf 15906611405)) (lf 7986667575) (lf 7895909104260166680592))) (node (node (node (lf 1122313) (lf 9150395794262824747036) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 1062926485121916940) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605909) (lf 9002857866071852417044) (lf 68725718605909) (lf 68725718605909)) (lf 2105591)) (node (node (lf 10403094675) (lf 113255335444520) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 990900776048754758) (lf 16711688377) (lf 16711688377)) (node (lf 16577798375) (lf 9002857875967457067046) (lf 16577798375) (lf 16577798375)) (lf 3326251)) (node (node (lf 33537050976269) (lf 9150548930943806783542) (lf 33537050976269) (lf 33537050976269)) (node (lf 1867908) (lf 1044909887320260616) (lf 1867908) (lf 1867908)) (node (lf 1974385) (lf 8117513251714218213436) (lf 1974385) (lf 1974385)) (lf 3441009)) (node (node (lf 57727112241161) (lf 981902372551442516) (lf 57727112241161) (lf 57727112241161)) (node (lf 647185) (lf 1044912086343516172) (lf 647185) (lf 647185)) (lf 66527500640313) (lf 1116971880478474256))) (node (node (node (lf 13624369291) (lf 7896125283639350624284) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299797) (lf 1098983322371915796) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053652125) (lf 891803990382395428) (lf 139103053652125) (lf 139103053652125)) (lf 8657969217)) (node (node (lf 10537312389) (lf 1135039055815114792) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 1062964968028889170) (lf 1548349) (lf 1548349)) (node (lf 136905372803303) (lf 6936804531906789441586) (lf 136905372803303) (lf 136905372803303)) (lf 3440961)) (node (node (lf 990895282651873428) (lf 918839882737614912) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047159879) (lf 9002776794681489833992) (lf 7047159879) (lf 7047159879)) (node (lf 16577880243) (lf 8707908146763358076998) (lf 16577880243) (lf 16577880243)) (lf 3375485)) (node (node (lf 12550758539) (lf 9150666044325327929434) (lf 12550758539) (lf 12550758539)) (node (lf 133055269986450) (lf 9002857861673805905932) (lf 133055269986450) (lf 133055269986450)) (lf 9445854497302812360888) (lf 7084387473004291375120))))) (node (node (node (node (node (lf 286725) (lf 7896071233846752313360) (lf 286725) (lf 286725)) (node (lf 1400973) (lf 105015709261880) (lf 1400973) (lf 1400973)) (node (lf 51132995624981) (lf 9002920912068589207564) (lf 51132995624981) (lf 51132995624981)) (lf 2056315)) (node (node (lf 42333143932939) (lf 8855364982673246896156) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716973740181) (lf 105015708942372) (lf 101716973740181) (lf 101716973740181)) (node (lf 17248788697) (lf 1062940778772611108) (lf 17248788697) (lf 17248788697)) (lf 17249018097)) (node (node (lf 5838659603) (lf 9150512897748741242926) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860085) (lf 1098997064119607384) (lf 68723570860085) (lf 68723570860085)) (node (lf 136355080093924) (lf 8560136024794692288562) (lf 136355080093924) (lf 136355080093924)) (lf 3211591)) (node (node (lf 221207) (lf 8855365002464456196160) (lf 221207) (lf 221207)) (node (lf 860169) (lf 6936804508817045258248) (lf 860169) (lf 860169)) (node (lf 68727597867123) (lf 8560262143176444936274) (lf 68727597867123) (lf 68727597867123)) (lf 3539325))) (node (node (node (lf 1089541) (lf 1116971880478834704) (lf 1089541) (lf 1089541)) (node (lf 1433745) (lf 945860934235734024) (lf 1433745) (lf 1433745)) (node (lf 119311441649815) (lf 7969741118750436147220) (lf 119311441649815) (lf 119311441649815)) (lf 68727329366077)) (node (node (lf 10537246853) (lf 1080959575597105192) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 860288695038050342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 891816085010481188) (lf 1925349) (lf 1925349)) (lf 3195149)) (node (node (lf 12416360585) (lf 7896071253637961613364) (lf 12416360585) (lf 12416360585)) (node (lf 16980123837) (lf 7748263089678137262088) (lf 16980123837) (lf 16980123837)) (node (lf 110016824881924623630630988) (lf 7748524324844804292664) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359063)) (node (node (lf 303139) (lf 927853679062138956) (lf 303139) (lf 303139)) (node (lf 5167996941) (lf 9002857859474782650376) (lf 5167996941) (lf 5167996941)) (lf 136905641205941) (lf 131948912214051))) (node (node (node (lf 4765048839) (lf 963856087935942684) (lf 4765048839) (lf 4765048839)) (node (lf 102816485367955) (lf 860280996711710732) (lf 102816485367955) (lf 102816485367955)) (node (lf 104575551798932480008470554) (lf 8117396136133673811988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 9445872513899808129212)) (node (node (lf 1140973581) (lf 1116994970222805032) (lf 1140973581) (lf 1140973581)) (node (lf 66524816023607) (lf 945857083193573432) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443580645) (lf 1099005860212703268) (lf 16443580645) (lf 16443580645)) (lf 3522847)) (node (node (lf 12550643867) (lf 9150566944242804670516) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 9002677715489687502856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211023) (lf 9002983986652628320312) (lf 7584211023) (lf 7584211023)) (lf 3260771)) (node (node (lf 88859811120682653817520134) (lf 1117005965339295822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 8707908112678497615880) (lf 5302214727) (lf 5302214727)) (lf 16577880279) (lf 783705503087001616))) (node (node (node (lf 79174032212100) (lf 837755298235498524) (lf 79174032212100) (lf 79174032212100)) (node (lf 29140480991253) (lf 860278798225293332) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718556701) (lf 8560235087493820203028) (lf 68725718556701) (lf 68725718556701)) (lf 2056383)) (node (node (lf 12013756563) (lf 117653516222504) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 945866978798223434) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 9002983976757023670310) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 85837127663781805736280084) (lf 864793388674187322) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5839052807) (lf 6936723444023752441864) (lf 5839052807) (lf 5839052807)) (node (lf 17248952553) (lf 9002983988851651575868) (lf 17248952553) (lf 17248952553)) (lf 3309941)) (node (node (lf 10920724715757726105608) (lf 1117012562409111636) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 925713) (lf 7305739392490930634764) (lf 925713) (lf 925713)) (lf 113643749955258445145505848) (lf 7084360451406527102992)))) (node (node (node (node (lf 155659) (lf 9298023783451228373008) (lf 155659) (lf 155659)) (node (lf 1941693) (lf 860268901815189512) (lf 1941693) (lf 1941693)) (node (lf 64327403610133) (lf 8560280119092047478796) (lf 64327403610133) (lf 64327403610133)) (lf 16980599027)) (node (node (lf 9887797105876965343236) (lf 1080949679992766492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322573461) (lf 111063492804644) (lf 134702322573461) (lf 134702322573461)) (node (lf 2097372) (lf 828760191729549348) (lf 2097372) (lf 2097372)) (lf 2105537)) (node (node (lf 1237127) (lf 1116988373153251374) (lf 1237127) (lf 1237127)) (node (lf 68723839311901) (lf 1098999263142862940) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449976939) (lf 9002983983354093436978) (lf 7449976939) (lf 7449976939)) (lf 3260747)) (node (node (lf 778255) (lf 981890277923520576) (lf 778255) (lf 778255)) (node (lf 99739700883462732043010058) (lf 7969822176946659196936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727597867109) (lf 9003056058540317540434) (lf 68727597867109) (lf 68727597867109)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 9298122862643030704144) (lf 1409392645) (lf 1409392645)) (node (lf 1974417) (lf 990866691188293640) (lf 1974417) (lf 1974417)) (node (lf 1108004270019068054) (lf 6936741465019331723284) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 114852675792889672658288700)) (node (node (lf 3154239495) (lf 1080962874132037672) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669479) (lf 972882534013272102) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 990895278289027108) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 101165137297544) (lf 918833285667848244) (lf 101165137297544) (lf 101165137297544)) (node (lf 532543) (lf 666607514057605128) (lf 532543) (lf 532543)) (node (lf 13429788193594314358860) (lf 8707755016679445807160) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3391835)) (node (node (lf 1368227) (lf 963882476215369804) (lf 1368227) (lf 1368227)) (node (lf 6241755149) (lf 9002902895471056437256) (lf 6241755149) (lf 6241755149)) (lf 1117027414004498612) (lf 6641530507245635469328))) (node (node (node (lf 11208302727) (lf 1134992876326158364) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273753084066) (lf 909832137485139980) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 7305757411287486660628) (lf 121510733439131) (lf 121510733439131)) (lf 1056863)) (node (node (lf 9731940489) (lf 1080969471201902632) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119913) (lf 1062950674377728056) (lf 66524279119913) (lf 66524279119913)) (node (lf 2007269) (lf 7305739406784581795878) (lf 2007269) (lf 2007269)) (lf 3260709)) (node (node (lf 12550627467) (lf 864791189650931766) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 828737101985251336) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 9003056044246666379320) (lf 16175194347) (lf 16175194347)) (lf 3178861)) (node (node (lf 1035927981061849222) (lf 9150548944137946316878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130855776895174) (lf 6789068428839538032652) (lf 130855776895174) (lf 130855776895174)) (lf 16577650871) (lf 864770297587630096))) (node (node (node (lf 5033517067) (lf 7527136358968959959068) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286613) (lf 909808494965243924) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832853197) (lf 9003001981259928535060) (lf 14832853197) (lf 14832853197)) (lf 1153058960071049406)) (node (node (lf 46732801187861) (lf 138546787287080) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109995) (lf 1062960575552520266) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274537) (lf 7969822195638356869162) (lf 7047274537) (lf 7047274537)) (lf 3359035)) (node (node (lf 121506572230805) (lf 9298086856935755857978) (lf 121506572230805) (lf 121506572230805)) (node (lf 126458200178887) (lf 8560036922513145774088) (lf 126458200178887) (lf 126458200178887)) (node (lf 7852679219) (lf 9003056046445689634876) (lf 7852679219) (lf 7852679219)) (lf 3408249)) (node (node (lf 1400875) (lf 1135043453861691476) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 8560117989505461846028) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 141303956283625) (lf 7896017190651223769104)))) (node (node (node (node (lf 1138821) (lf 9298077826646756917264) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 860278797419986952) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 801722100888141844) (lf 1761367) (lf 1761367)) (lf 16846315707)) (node (node (lf 86321394720907) (lf 9150548916650155622428) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702859460757) (lf 118753631862820) (lf 134702859460757) (lf 134702859460757)) (node (lf 876647) (lf 1098976173398310948) (lf 876647) (lf 876647)) (lf 3227907)) (node (node (lf 12282159239) (lf 7896026217641687826484) (lf 12282159239) (lf 12282159239)) (node (lf 12685107381) (lf 1099005860212703327) (lf 12685107381) (lf 12685107381)) (node (lf 7181262891) (lf 7305757431078695960632) (lf 7181262891) (lf 7181262891)) (lf 3260753)) (node (node (lf 1564827) (lf 8043744292016778559552) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 9002839845076273135624) (lf 129206509478091) (lf 129206509478091)) (lf 68727329169461) (lf 5637472291))) (node (node (node (lf 10000343173) (lf 9298239956233342550032) (lf 10000343173) (lf 10000343173)) (node (lf 32439284441139) (lf 1062954524547579912) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882133) (lf 6936777493816350752788) (lf 66526426882133) (lf 66526426882133)) (lf 139105067049149)) (node (node (lf 13892722831) (lf 927841584031383592) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 1098983323579875366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 945864778902454308) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 118759605043336) (lf 9150512901047276126260) (lf 118759605043336) (lf 118759605043336)) (node (lf 1581247) (lf 6789068426640514777096) (lf 1581247) (lf 1581247)) (node (lf 139104396091597) (lf 8560199078488010473528) (lf 139104396091597) (lf 139104396091597)) (lf 3539291)) (node (node (lf 10773348927599102173218) (lf 8043744298613848326220) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15906480331) (lf 8117513223126915891208) (lf 15906480331) (lf 15906480331)) (lf 8121147495) (lf 7526974222785304559632))) (node (node (node (lf 11208417415) (lf 6862999529118679597084) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 1044940126306500620) (lf 1482805) (lf 1482805)) (node (lf 1126020867820175514) (lf 8117414150532183326740) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 909407)) (node (node (lf 5570207763) (lf 1080976068271767592) (lf 5570207763) (lf 5570207763)) (node (lf 16711622839) (lf 909835989198389318) (lf 16711622839) (lf 16711622839)) (node (lf 7986798663) (lf 9002839861568947552294) (lf 7986798663) (lf 7986798663)) (lf 3424553)) (node (node (lf 1286173) (lf 1080963973643927606) (lf 1286173) (lf 1286173)) (node (lf 1867980) (lf 945830694041714696) (lf 1867980) (lf 1867980)) (node (lf 16040911055) (lf 8560199080687033729084) (lf 16040911055) (lf 16040911055)) (lf 3309933)) (node (node (lf 57727112241189) (lf 9150666037728258162766) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071970524325265550) (lf 747674506507878412) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 66528306077753) (lf 963849490866176016))) (node (node (node (lf 11476787339) (lf 9150449837458353291292) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 1044916484390510612) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353229) (lf 765703198936973348) (lf 16980353229) (lf 16980353229)) (lf 8658067521)) (node (node (lf 83418980840616371454885892) (lf 1080983764853276712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029082) (lf 990907373118521426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7584161833) (lf 8560181056392919564330) (lf 7584161833) (lf 7584161833)) (lf 3350935)) (node (node (lf 121508719730829) (lf 9150666026733141884986) (lf 121508719730829) (lf 121508719730829)) (node (lf 729159) (lf 6936741458422261956616) (lf 729159) (lf 729159)) (node (lf 16443662547) (lf 8560235114981610897478) (lf 16443662547) (lf 16443662547)) (lf 3539321)) (node (node (lf 10994736874783047434250) (lf 9150666042126304673878) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222074355730) (lf 8117414146134136815628) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 141303956185273) (lf 9297969740255699828752)))) (node (node (node (node (lf 1204359) (lf 9298086833846011674640) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 860290892048072712) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 1044916484390027284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2072701)) (node (node (lf 9731940485) (lf 9150666010240467468316) (lf 9731940485) (lf 9731940485)) (node (lf 1098981675319574676) (lf 129755190755364) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 942147) (lf 972878680487821348) (lf 942147) (lf 942147)) (lf 3318163)) (node (node (lf 14563860629) (lf 9150422829054728552500) (lf 14563860629) (lf 14563860629)) (node (lf 139100906021021) (lf 6124949611188743929864) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 8117414170323392626744) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 104463940632718) (lf 8855419045659984740416) (lf 104463940632718) (lf 104463940632718)) (node (lf 1053962173263995018) (lf 7969840191345168711688) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 112434676543674628493180980) (lf 105558753935395))) (node (node (node (lf 1220741) (lf 864776894657396764) (lf 1220741) (lf 1220741)) (node (lf 92487031319405306755432466) (lf 1098953083654496264) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711885015) (lf 6936804515414115024916) (lf 16711885015) (lf 16711885015)) (lf 139104664395965)) (node (node (lf 13892706439) (lf 1135007169977434152) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 1098976173398417458) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 1044950569250865188) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 3959644179) (lf 1135006070466052148) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 7748299118475156291592) (lf 1581121) (lf 1581121)) (node (lf 16980484301) (lf 8560235107285029503032) (lf 16980484301) (lf 16980484301)) (lf 3318163)) (node (node (lf 1368103) (lf 9298239989218691383372) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 8560262102494514708488) (lf 14832738445) (lf 14832738445)) (lf 16712130803) (lf 8043483056850111528976))) (node (node (node (lf 2751602697) (lf 9297969746852769595420) (lf 2751602697) (lf 2751602697)) (node (lf 64325255864371) (lf 1098983321835044876) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294557) (lf 8560181044298291658772) (lf 51133398294557) (lf 51133398294557)) (lf 2105583)) (node (node (lf 12013707411) (lf 963883575726948392) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 1044943972181205062) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15638257863) (lf 9002902911963730853926) (lf 15638257863) (lf 15638257863)) (lf 3359023)) (node (node (lf 51129237020685) (lf 9298122883533751631926) (lf 51129237020685) (lf 51129237020685)) (node (lf 15302492292) (lf 1062924286098178056) (lf 15302492292) (lf 15302492292)) (node (lf 7584194665) (lf 8560235109484052758588) (lf 7584194665) (lf 7584194665)) (lf 3482023)) (node (node (lf 31338833158153) (lf 1080981565829988436) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583948817) (lf 6936723446222775697420) (lf 7583948817) (lf 7583948817)) (lf 113643749955258445950943320) (lf 1134986279256391696))) (node (node (node (lf 13624500363) (lf 8855355975473992138780) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 1098959680724262932) (lf 64324987297813) (lf 64324987297813)) (node (lf 1135028616763637916) (lf 945847186716147748) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249050873)) (node (node (lf 12147990677) (lf 1135043453861691432) (lf 12147990677) (lf 12147990677)) (node (lf 35738222026805) (lf 1098993765584724050) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803301) (lf 7969822200036403380274) (lf 136905372803301) (lf 136905372803301)) (lf 3506497)) (node (node (lf 990895282651873420) (lf 8855355995265201438784) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5973270537) (lf 6789203534629336137736) (lf 5973270537) (lf 5973270537)) (node (lf 16846315731) (lf 9003056051943247773766) (lf 16846315731) (lf 16846315731)) (lf 3391869)) (node (node (lf 15772115115) (lf 9298239996915272777818) (lf 15772115115) (lf 15772115115)) (node (lf 133055538421906) (lf 7969885229540465754124) (lf 133055538421906) (lf 133055538421906)) (lf 9445854497302812229816) (lf 9297996761853464100880))))) (node (node (node (node (node (lf 548869) (lf 8043645186436697161744) (lf 548869) (lf 548869)) (node (lf 1941675) (lf 105015977697340) (lf 1941675) (lf 1941675)) (node (lf 64327135158293) (lf 8560235083095773691916) (lf 64327135158293) (lf 64327135158293)) (lf 8389615707)) (node (node (lf 15944059559941) (lf 9150512887853136592924) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702591025331) (lf 105015977410596) (lf 134702591025331) (lf 134702591025331)) (node (lf 17181671640) (lf 1098969576328445988) (lf 17181671640) (lf 17181671640)) (lf 2105593)) (node (node (lf 5838659591) (lf 9298086850338686091310) (lf 5838659591) (lf 5838659591)) (node (lf 68723570860061) (lf 1044956072647655516) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880550) (lf 9002857882564526833714) (lf 136355549880550) (lf 136355549880550)) (lf 3162443)) (node (node (lf 221199) (lf 9150512907644345892928) (lf 221199) (lf 221199)) (node (lf 7047159817) (lf 7305739390291907379208) (lf 7047159817) (lf 7047159817)) (node (lf 66528306159669) (lf 8560280157574954451026) (lf 66528306159669) (lf 66528306159669)) (lf 3359103))) (node (node (node (lf 872488965) (lf 1134986279256752144) (lf 872488965) (lf 872488965)) (node (lf 1974447) (lf 945830694914506760) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 8560036929110215540756) (lf 135804116164807) (lf 135804116164807)) (lf 68727329235005)) (node (node (lf 13758603405) (lf 819754091852234792) (lf 13758603405) (lf 13758603405)) (node (lf 93696104730989123407757334) (lf 860290894061338662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 909830483788398628) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 14563844233) (lf 8855301945472603127860) (lf 14563844233) (lf 14563844233)) (node (lf 12685058205) (lf 8117197971152999383048) (lf 12685058205) (lf 12685058205)) (node (lf 13429734148749317144652) (lf 7969885253729721565240) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408215)) (node (node (lf 319523) (lf 7896134317226884448332) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 7748524298456525225992) (lf 59929625469003) (lf 59929625469003)) (lf 139104664461493) (lf 136347495596067))) (node (node (node (lf 79187223900077411688054791) (lf 981870486713860124) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 133603213615283) (lf 860285394758287372) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 8560117993903508357140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9335178535360133824700)) (node (node (lf 1140957193) (lf 1135009369000722472) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136297) (lf 972882535221231672) (lf 66524279136297) (lf 66524279136297)) (node (lf 1908965) (lf 8560054953404329705510) (lf 1908965) (lf 1908965)) (lf 3178789)) (node (node (lf 14698127515) (lf 9150666023434607001652) (lf 14698127515) (lf 14698127515)) (node (lf 12953559225) (lf 747672307484622856) (lf 12953559225) (lf 12953559225)) (node (lf 7584210991) (lf 8560280143281303289912) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 819750800901554310) (lf 1135020364117213262) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 9003056017858387312648) (lf 7449731147) (lf 7449731147)) (lf 16577880247) (lf 810727101253877776))) (node (node (node (lf 1138699) (lf 8855274910680699322396) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 828743699524943892) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718491165) (lf 8707809040083765051412) (lf 68725718491165) (lf 68725718491165)) (lf 2023663)) (node (node (lf 14161240211) (lf 119852807913512) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 972888576562495562) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 8707908129171172032550) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 85837127663781805736280076) (lf 8855301948771138011194) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687883271) (lf 7748380183268449107976) (lf 56630687883271) (lf 56630687883271)) (node (lf 1153054011731837160) (lf 8560280145480326545468) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342709)) (node (node (lf 10920940888539839889416) (lf 1135026961187029076) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1513271052682756112) (lf 7748461250260765179916) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 113643749955257345633878072) (lf 7527082309176361648144)))) (node (node (node (node (lf 286739) (lf 918813494458548240) (lf 286739) (lf 286739)) (node (lf 1941645) (lf 666607518017028104) (lf 1941645) (lf 1941645)) (node (lf 64327672045589) (lf 8707908114877520871436) (lf 64327672045589) (lf 64327672045589)) (lf 16980599019)) (node (node (lf 9887797112474236461066) (lf 1116978477548601372) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 103916265447573) (lf 111057050353700) (lf 103916265447573) (lf 103916265447573)) (node (lf 2097368) (lf 846774590507466788) (lf 2097368) (lf 2097368)) (lf 3162371)) (node (node (lf 1499287) (lf 1135002771931168814) (lf 1499287) (lf 1499287)) (node (lf 68723570810909) (lf 1062977068226936936) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255283307) (lf 9003001997752602951730) (lf 8255283307) (lf 8255283307)) (lf 3293515)) (node (node (lf 86441664369572614215221262) (lf 1080969471202066496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 8117396129536604045320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867093) (lf 9003074072938827055186) (lf 68727597867093) (lf 68727597867093)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 9150566924451595370512) (lf 2483134469) (lf 2483134469)) (node (lf 16174817425) (lf 1044909887320481800) (lf 16174817425) (lf 16174817425)) (node (lf 1108004270018969750) (lf 8560054943508725055508) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 114852675792889672121417788)) (node (node (lf 9731956875) (lf 1116991671687872552) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 990896932522786854) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 1044938474622779428) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 118757323341960) (lf 8855355988668131672116) (lf 118757323341960) (lf 118757323341960)) (node (lf 516155) (lf 6124985639985762959368) (lf 516155) (lf 516155)) (node (lf 16980484331) (lf 9002902921859335503928) (lf 16980484331) (lf 16980484331)) (lf 3440987)) (node (node (lf 1400995) (lf 981896874993287244) (lf 1400995) (lf 1400995)) (node (lf 7315496973) (lf 7748542312855034740744) (lf 7315496973) (lf 7315496973)) (lf 1135041812513980596) (lf 6715317483540607893520))) (node (node (node (lf 13355786375) (lf 7600842270470639566876) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 945860934504169484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 7453331363877431509012) (lf 138003542139083) (lf 138003542139083)) (lf 1007735)) (node (node (lf 79724123619464) (lf 1116998268757737512) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524816023593) (lf 1098983324787834936) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892455) (lf 7969822193439333613606) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 14698111115) (lf 9150449851752004452406) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 846751500763168776) (lf 614467) (lf 614467)) (node (lf 16175194319) (lf 8560181066288524214332) (lf 16175194319) (lf 16175194319)) (lf 3195245)) (node (node (lf 8486322024707295297670) (lf 9298122896727891165262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813011087502) (lf 6936642381429482881036) (lf 113813011087502) (lf 113813011087502)) (lf 2039929) (lf 918813493921382416))) (node (node (node (lf 9597722763) (lf 7600923335263932383260) (lf 9597722763) (lf 9597722763)) (node (lf 64325524332597) (lf 945837291984273428) (lf 64325524332597) (lf 64325524332597)) (node (lf 16980353243) (lf 8707908119275567382548) (lf 16980353243) (lf 16980353243)) (lf 2105473)) (node (node (lf 10182836931262867980292) (lf 981902372551442472) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 1062960569982378058) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258153) (lf 8560118005998136262698) (lf 7047258153) (lf 7047258153)) (lf 3391803)) (node (node (lf 121508719730843) (lf 1135009369000935482) (lf 121508719730843) (lf 121508719730843)) (node (lf 117661570228358) (lf 8707610875103090622472) (lf 117661570228358) (lf 117661570228358)) (node (lf 7718199347) (lf 9003074060844199149628) (lf 7718199347) (lf 7718199347)) (lf 3424633)) (node (node (lf 32438747488267) (lf 8855419057754612645974) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 9002839847275296391180) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 136905641238745) (lf 8043591143241168617488)))) (node (node (node (node (lf 1204357) (lf 927820693713305616) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 860280996443275272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 828743699055018004) (lf 47834326425623) (lf 47834326425623)) (lf 16846250171)) (node (node (lf 9731940491) (lf 9298122869240100470812) (lf 9731940491) (lf 9731940491)) (node (lf 846777897163571348) (lf 120959097602084) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 942183) (lf 846777889042399268) (lf 942183) (lf 942183)) (lf 3252619)) (node (node (lf 14429905047) (lf 9150404814656219037748) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021045) (lf 1099008059235991647) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906726091) (lf 7453331383668640809016) (lf 15906726091) (lf 15906726091)) (lf 3162451)) (node (node (lf 1237135) (lf 8855401031261475225664) (lf 1237135) (lf 1237135)) (node (lf 113813212455051) (lf 7305757404690416893960) (lf 113813212455051) (lf 113813212455051)) (lf 112434676557187077582389332) (lf 1116991671687872547))) (node (node (node (lf 1122437) (lf 9298275985030361579536) (lf 1122437) (lf 1122437)) (node (lf 32439150206995) (lf 1062924286098661384) (lf 32439150206995) (lf 32439150206995)) (node (lf 8120901719) (lf 7305712375291212873748) (lf 8120901719) (lf 8120901719)) (lf 141304224719069)) (node (node (lf 11745222795) (lf 100061195714600) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 972875382422962226) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 972886377069330468) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 1269787) (lf 9298086853637220974644) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 6936642379230459625480) (lf 1564859) (lf 1564859)) (node (lf 16175177933) (lf 9002920936257845018680) (lf 16175177933) (lf 16175177933)) (lf 3244381)) (node (node (lf 10773348921001831055364) (lf 9150548943038434689100) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980237) (lf 8560235080896750436360) (lf 13758980237) (lf 13758980237)) (lf 8121147479) (lf 7600761199080276983824))) (node (node (node (lf 13355901063) (lf 7084360458003596869660) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286643) (lf 1044912086343999500) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126020317460381850) (lf 8560136008302017871892) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 115457138689183988937637950)) (node (node (lf 5570453523) (lf 1117004865827602472) (lf 5570453523) (lf 5570453523)) (node (lf 12953526453) (lf 909835982755938374) (lf 12953526453) (lf 12953526453)) (node (lf 6912794663) (lf 8117414160427787976742) (lf 6912794663) (lf 6912794663)) (lf 3162411)) (node (node (lf 15944730714125) (lf 1116992771199762486) (lf 15944730714125) (lf 15944730714125)) (node (lf 1671300) (lf 972852292208590856) (lf 1671300) (lf 1671300)) (node (lf 16040714415) (lf 9002920938456868274236) (lf 16040714415) (lf 16040714415)) (lf 3342701)) (node (node (lf 31338833174537) (lf 9298239990318203011150) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231057) (lf 828739301008506892) (lf 5302231057) (lf 5302231057)) (lf 66528305946681) (lf 981863889644093456))) (node (node (node (lf 13624270987) (lf 9298023790048298139676) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 1062954525352886292) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832738461) (lf 828753594659684388) (lf 14832738461) (lf 14832738461)) (lf 8658034801)) (node (node (lf 10537312403) (lf 1117012562409111592) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 1044950575089516626) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032745) (lf 8560235099588448108586) (lf 8121032745) (lf 8121032745)) (lf 3375425)) (node (node (lf 846763051944411276) (lf 9298239979323086733370) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 860231) (lf 7748398197666958622728) (lf 860231) (lf 860231)) (node (lf 16443662515) (lf 8707809067571555745862) (lf 16443662515) (lf 16443662515)) (lf 3187075)) (node (node (lf 10994736881380117200906) (lf 9298239994716249522262) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133055538446547) (lf 8560136003903971360780) (lf 133055538446547) (lf 133055538446547)) (lf 136904835801273) (lf 7600878292670588829712)))) (node (node (node (node (lf 1335431) (lf 963849490866536464) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 891787499385962504) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 1098959680723779604) (lf 119311441748167) (lf 119311441748167)) (lf 68727732084845)) (node (node (lf 10537279629) (lf 9298239962830412316700) (lf 10537279629) (lf 10537279629)) (node (lf 1098981675520925844) (lf 129749620613156) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 942115) (lf 990893079265738788) (lf 942115) (lf 942115)) (lf 3457287)) (node (node (lf 12416376969) (lf 9297996781644673400884) (lf 12416376969) (lf 12416376969)) (node (lf 12953559221) (lf 6789032397843495747592) (lf 12953559221) (lf 12953559221)) (node (lf 15772246187) (lf 8560136028093227171896) (lf 15772246187) (lf 15772246187)) (lf 3293523)) (node (node (lf 2214830097) (lf 9150666030031676768320) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212746) (lf 8117414143935113560072) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 112434676557187076642734132) (lf 105558753960000))) (node (node (node (lf 1105927) (lf 918820090991149084) (lf 1105927) (lf 1105927)) (node (lf 102816619602099) (lf 860268902083624972) (lf 102816619602099) (lf 102816619602099)) (node (lf 2040025) (lf 7305739396888977145876) (lf 2040025) (lf 2040025)) (lf 9445872513900345131228)) (node (node (lf 13892968591) (lf 864793387331960872) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813353) (lf 1098983324385181746) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315693605) (lf 1062964968028782628) (lf 7315693605) (lf 7315693605)) (lf 3359007)) (node (node (lf 6107389979) (lf 8855401024664405458996) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 8117233999950018412552) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9298240007368016167116) (lf 8117540271112959230008) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795)) (node (node (lf 30239724216359) (lf 963883575726997582) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480269) (lf 9002983960264349253640) (lf 15906480269) (lf 15906480269)) (lf 16712130791) (lf 8855139796094808195088))) (node (node (node (lf 9740061023700435124228) (lf 7084369465202851627036) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538661834789) (lf 1098955282677751820) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605853) (lf 8707754996888236507156) (lf 68725718605853) (lf 68725718605853)) (lf 2105535)) (node (node (lf 14161191059) (lf 981897974504865832) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1062958370959122502) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 7969939287029645459494) (lf 15638257831) (lf 15638257831)) (lf 3457327)) (node (node (lf 51131384569877) (lf 9150666024534118629430) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1098953083654012936) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323242088) (lf 9002956967253887303740) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539313)) (node (node (lf 57728185999397) (lf 1117010363385823316) (lf 57728185999397) (lf 57728185999397)) (node (lf 925773) (lf 8560036924712169029644) (lf 925773) (lf 925773)) (lf 113643749955258445950943288) (lf 6641611572038928285712))) (node (node (node (lf 7453250302387237781643) (lf 9150503880653881835548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 105014500835364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778331) (lf 972868784883023908) (lf 778331) (lf 778331)) (lf 17249050865)) (node (node (lf 12147925125) (lf 6715425586424339398702) (lf 12147925125) (lf 12147925125)) (node (lf 35738222026781) (lf 990910671653404760) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117024664621465828) (lf 8560118010396182773810) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881)) (node (node (lf 990895282651824268) (lf 927847081992372288) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7047012361) (lf 6936777487219280986120) (lf 7047012361) (lf 7047012361)) (node (lf 16846315699) (lf 9003074066341757288518) (lf 16846315699) (lf 16846315699)) (lf 3416479)) (node (node (lf 102816082649227) (lf 9298276025712291807322) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610195) (lf 8560181039900245147660) (lf 64327403610195) (lf 64327403610195)) (lf 9187586568371679461560) (lf 7527136352371890192400))))))
set_option maxRecDepth 524288 in
private def p21378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x384e088842c8db30d3c28a86d91c1d38460c8812e9c1f06a403681f69c1b0354018827d080e372c383c70701e51ad639e86b49c1715942b0866c9c1318f415f4e079c0e103c2028bba9c0f2ed42038bc28c3712ac256861a8b5713a42d54e05816a0f42701c3350d1a0d2a700c68d091937fe2a383330156085a6fec675068137ee03481ba9bf312f4312852a9be712fc28981a900d237dc0fa8def9b6a1b1a6ebc56d081a034c079823b0dc21ac26eac68d091d370603681f48dc31ddc3704d45816a033a152c3310549072e0d68059043a072a69fc2a90b550e660a3814307311b763c486dc9a73066c0674cfd822204ca307c60f0c1a12ca563c1ad039516ae0d685aa8ea313142f885008daf04ec22446d3817e3702350c07307391a6619b86190cd90d6601e83588d2f1604074824e8d23128434c852a8c0712ec0dc45ff8d92127e3bc86a0836f06dc2638d40893b0e8c29544978c06196c2ff41b7836e0e145c643b19bca1b2a157c1e11b35086e31183b10a5506ee01383af018e02320dbc4cd1a8a12a425384a3158e06dc00d802100ce06ec24b849b093e15ac2b68d3919fa132c64e8d43093a34cc03e807319da2fa401782af0d8e1a4436986d703ee086c16f8ccf04a6075415081c5008a349c1b98429084e0ada24ec1b70996350c2668d45037615ac69c849d0936019c01084b5094e0ff422083a30aba0e446d78526837706ec2658d42837732740db869703751c7625086998e9a1ddc3a046978a220e8c6ea41bb899a06dc6a284b51a6601cc5f4802f0376333c10d86d70d221b1c1578df704ce33f210dc1b71a6601f46768513034a019c00d84a9094607d410a81ca837706dc0398be9005e01f46768513034a006c00a84b50946134c0ea8d9b0d8e1a443a084a1069a349c1b8839706ad06de2668d45096a12a42528de3193a06946f784cb006e350c011821b188600c43a881bb199e134c0db86c70d9a1a4434c87410ec637d469f871d069e144425041bb899a35146f184a9193a37bc01b80230ea2086c62180310996350c0d284b5094a128c34b8dd7039633b410a851303761b1c36686910d321b5c3b181f51bea01b469f871d9a660ecc38e47518ad615b469c80e919f91a5e64e821b188600c42668d451bc637bc0d284b503721b3434c87630d961a5c3a884cb1a8637741d08df51be634fa6fac623081e16726eec03706ad1c7638e839c8437378c25484cd1a8a32746f78037004603440d284b5094a037467e856d043606d436386910dc208f416f8ddd19da08046fa8219199d37d62668d451bc632746f784a9006e008c06e8cfd01a206942b684b50996350c10d81b50d8e1a4406f8d391bea100c69f874106a2134c25085111a660ecc1ab4ddd993a06942668d451bc612a46f780370046037467e856d01a212d42658d43043606d436386910dc208ec15080df1a721d041a884a30a26128426981cd199d06d60d281b4843732746f184a909462b1c0ea8ccf0396086c6ee4df7834a00bc0dd4df586a21b1c36586cd0d221a5c34c87170ea21d8c1f9859d1bc2110430e86231a3634fc0b9847d074237ce1d98d330aba37c628885269bdf12a413e8267188633f401a8ded81ba008a6f5c1a51bd309e40dd4de78a26149a6f2c7690ea106de0d384b5193a07540db4de3809e0ddc6934de184f2377e312859c9bbb12a401a80d90045375e25484a303aa375a6e3c74d0a4d1c7638e840f080e34fc2258d388e3b1c743b18dc70b3a188c69f4ddb8d321d8c2ce42af898e35040d284b50952129c2518ac71b96366c0dd8c4303c2075412a8279007a03745c68ccf04a2093c68d804d055e072c1748023016e06726ecc1a50375375e6678219039537562658d43098e350425a84a300ce0d3c2ae8dd50a4e36bc1c74dd580360f0c1e283711a4d374e00d801500c9374608c819c9b9f0ef41ae4dcd880e035407a4dcb898209f40dd4dc98b9a045c2164dc78882112c69c83510ad603541f94dc581ea1c1e36686b38eb21aca2f6c7070eee1a8a2f4c5e90bda19b26e1c03b06b136fe0ae83b1012514b62f286e50f121daa294c61108a50aae26f82ab00aa0732248c52d092214a206dc511074e14aa002c005000636fa06cc0db01b206726e0c55707a119262ab83d48c8f191c32c86489b4f06c41468da69b7f15b411d4dbd821e0b440964dbb8a4e36e62ad85029b5b36b436b4db78eee1c1a381c6910e0536d63bb86d69b671a6438e474b87760d72349c6930e951c1634987048db30e3c34e86d89b6314ac6d7c7071b5b1ddc3a64dab899a0d72387c0dd02011a7634e870e9b53131c5ed494f8eee1b4a45dc59308251abe06f8100822b1d743574113822a044c01145b1821a042c01145ab80b207321a1c32d06850a1614280dd049d0afe2d884a70b550af615f82cb057a0b2445d42bf9b52253c15f88ce9b530b0416688b29b4f03742bb824e9b4b043c0994da38286051c1ce4da1897217542cb4d9d832605f26cdc1a5036d36666cd8d991b3a32cc12c8d069b37366c137825704d632526cfc65f0cb2051417a4d9d84ba09cc6474d999b32366e6cd826304f232326cdcca304be34026cccc9719f6099c6914d9780a201540ce4d95807636525e5cd971b32009c0158bca9b33365c596802f1631365e014802d00622c6a6cac3b706b9) (ReplayFast.packedGroup 6 0x7960f2868b045e396c72f8930845f07943458e5f1262383472f8931045e252c494867503ca1a2c17d885b03420d0c37e86f90dea1aec3ac848d09df11642368945127604ec303844702ca101c316422f83ca08bc2774e5f83ca0f846eb479989d20dca0f2cdfd1cbe11dc0f2865d128e1e6424483d907ca24d43f98e05016a0f4c0508d45072e013c0938179028200dc0114e618326033a72fc94703ca1a34340894b1bfa197417d8df59bea0f943f94df590b624a46fa86fd0dea0f6449a8e0507120e4c4a28e5d8276117c224c607089107960f28dfd1cb711d42464e59897e395c1d8852a83cb37f40f28e0d88ee12320f2c85b03ca251c6fe894b05f60f943f9848d08b211b44a2813b0c0e08a449481a11bea1bf437c86f50d761d6422381650e7a38526fecdeb128d37d60d08de18cf60d0a4a0c471091911e623c848c8f1f131428241e583ca1e3c3f9848d115f11d448b478f891a079423a8931045a0f7c4a3475f8dfe1d7a0f2c1e508b212320f2c1e50b1222bc49482fb0632082c48e894b0cea37d43f9805d03460d0c37e86f51bc2122c5ac843b024e250449d8179027e1e3a6fac22d128e123423b8deb87be24c26f0c477122d079e025806483cb252c42d81eb03ca216c4a588af05f61624494832b0cea06841a186fb0dfa1b5437a81e69baf08b43f941e783ce1fcc247848d0876250449d879b128a11b448bc3e112611e6e09d86070f2f0fac22341e784161e5c19b822d044a375c4a389010196123c27a812103ce06740de81bf05d20ac448b479780b601746eb87f28b1308a4277c7f304560f944a341e590b60d1c0f2892883d7119449d41e585f6068415d894b0cea0d0437d86d5115e1e6c3cb848f02560afc49d820d0406082c6eb87f300ba07ac0f28b1b16922d745af84d309de13d404485130a4e162438e4dd7845a251c1ec8d451269372e26e85049b83181c2234dbf832e04ca602c51303ee1b6c361478f828e2512025c049009606723c6c0110d811e2e2a785668f13181c36b4787965a101c5af477f81d21604128477d8026007408047798c5a12f431746b788ba1ada3bbc33918091dc60d58dd68b9306b42e4444588fe11123b4c02d1b7d1d8e25e8df48ebb13046f0421b897a086a09fc47f027d1b6603686d88e7f0cb46fe473d834a3832399c5151b811b5e23f86d68e0300c46e54603898237aa1a2c1a50c0506ce0d281b286630cb41a242178666085a0f9c1a903e507d60d481f4854f0cc415341c5834e07121c7c34f071d06e60d281b8847b06ac11e4341865a0d0219fc32d067d0fc61a883f086d30d341b443ed86a20fb21fac35107e90fbe1a883ee889311fc224469f8e021a7a37fc7010dfd063e39f818e8d771cfc35d46f58e7e1cca368c6f50da11ab637a86ac80231cf4008473b8e7a1cea355c73d0d551c7e39e871e808f1d7402346df8eba1b7a391c7710e451d663bf877c8e5b1dfc39646ef8efe1bba3a1c7890e851a6e3c4869a8e571e2439547258f121c92376c7890dd91b963c486e48e931d643b147398eb21ce239bc7690e6d1c2e3b4870a8d4f1da435347138ef21c4a362c7770d891a3e3bb868e8e2f1ddc38b46578f16195a3a3c78f0cad1d163c686568e871e1c32b44a18e8a12823a0c74309411b163a084a08d871d2425046c18e8e12820c7c6c3031d1afe360818e8d3f1b140c7469b8d7e063a023c69f008d004634d80108d2b1a54008468f8d1e00426f4c1a5097a37a2171c32f05c50b9619782e4888f11fc22344198902106220dc48108351076240841c871b0d3c1c64391869e0e421c5c34f07150fce1a883f29c8b0cdc7224e37835e38da714c3371c510c8616b83209a7f13a469f4e0f8a2a383a72bc4bf1bed3956263835a84430cec110428583620a12159c33905650ade19c82b685730ce415c42f9866e0be2179c33705e50bc619b82f0839b06b40e641c9835a07220e7c1ad039d092e0d8824a849f06c412741c7835a071a158c33905610ad619c82b484a706c4129424d83620932128c1b104a108060d7820086970cd41a54e4985aa392234bc1b10d2d0aae0d682aa9ca700f46d54e5180a22b1a0e5c4e90395393e0b5819c8dab1dc436a46eb8dd61ca639f87288dcf1dc43734e4d8c322512725c14502ed1d2e35a87648177132c3a540b7817602dc0114e498672170c08782b49c8f053c057819c8d6f04e4240813f07d61cac39687890efe1adc39381650302106a35ec4c30a09182e38086bc827f04fc30583eb088d391630982f29c8700dc1ad4e4189be141271fc339021e0ac23b7c7710edd38e671c898e9c7b2e84594815b168138e64cb83eb13392c9e71c8b2702be058458c4b27967e056c5934e3b89be140271ccb37164205745cf4e2f8b0238e22e4c5ab1c5e17242174e3981d20fea222c13b07d6111271bc51f0965373e01d8dce85eb0cdc17a4e35832204b236dc6f50db538ce1d9835c9c63037c1fe4e2f809a0732716c4e709c619b211dc1ab047538ae06f83fa9c53184c17a4c05821e0ada600cc01078a3012713c1ad09be0722190c33506420d2a17bc33705ed389619b861305ed388e0a2817c9c4319c42c8862c9c3f385c0fbc1a900d207da70ec68b091d386e03483a90db1386628981a900d237ec0fb8e179b6a1a8a300c6610cb2180270ac6730c59)) (q (ReplayFast.packedGroup 6 0x1ac0dd42119d7a29fc01881ef04aa08445578707154125be17f830d12dd2a8653f8031034a07bc12a8dd90e0212d425f8ab515662a941dd8eac842329fc0d28ecd156a1c047668ab5154229fc75e803103de095436786cd0d6a1d2407a876304213b3675e8a7f006207bc12a8ebb0e0e2a9650a8a7f006207bc12a8ecd097612fc5588ab31d46077455285f10ac6141a766ca7f03de09546ec421184222aca765c5d3081a166a764c55d0a4d3b1e1068aa69d8b13346e7421182ba057c1084ec38cbe1232760c5750b512a8e256850484232a9c1088a42954315b45508aa29d7f131c7588dcf07760ecc5218ab315523ad403581bb14293af606a80d315563abc5514eb387423ac626383549d5f0cdc19c80e90b02094a29fc5170a7d3ab601b835c9d57131c6e14aa1866e0ce42b4856b04a603a455548578a26215c5504e2b8d4e0232556c3bf06b9247e079874b0b35246617f891e92233a2c04848ff80d2024242bc3370676142c288820100fa2aa242ac51303ed1a9e35386ca90a7215c42a830110b91dc624a84f88dd7132c1dd83548d7b107c715441d883e07c626e837283df0cdc19c8a7f03de2a8c1268697115e15dc5558a650e7a2ad20f7ca7f083a0ce40f78ab504ce229c0f88aa503ba077c7568a1483e30ce420e833514fe07bc55a8267114e0b740f885f7155a1af40928a6500621dc235ec1991d7204ba0f8c65f0cd22ac42fc81e1025628520f7ca7f1d56133419c841d067623fc19b891114fe1af43758aa7041608341018a4315662a840178e5703e207bc36786cb0d5637941d78337066a14ac048861d02aa0caa375c339066a244c19b89110cca197c0ca82fb05c20c0417f8aa11232214c10382050c8a05dc23d83588d7b1af455a84c114fd1af625a8a7f0d7a22ac53246bd9d5e1bac55884b5097e2acc7588aad0bde16b425686bc9d6303ac0cc8431025d3abe3758ead9d6a2ac2375c4bb14fd10767578a7f1d66107455686eb024a299475e8eb1097613047564ebd881a2ad475dc4cd1c853ac675986eb024a299475d8a7f00623ac407986b30d9a376275dc33706720344069824b15451bae20e8199142a04bc3758ab11d73131c455c03d06b51bae20e83871559107675982bb14fe3abc75884310bee04ac21e8ab1142a07841bf88ab0b76042415386eb08393ace757865f0cd23acc21f85fc9d6b131c7214eb39d66197c75a848e9d6f15d47184eb59d5e17bc0938ab1070a2852759ceaf033210fc0984eaf9d620ce419a81e505ba2a9416282c711513aae7558aa306720cd47574eb19d562a8c19c833514fe3abe12c826504ce097c5528a65156a2a9c16e85f30cbe3abc31e848a9d5f0cdc32f8335065605cc2454eab866e0ce47554ead956217c455a4eab849a22bc2bb8a65156a09f453f4ea986720cec753c04d038d3a9619786090e853a262bf8e889d4700c40d94ea18222122c32d842e9d3f16dc21b85dc9d3b1a3c35880f29d33064422b4e83822204ba229c1510c32114a73fc6870bf9393605780b1004538a60a181411bff018c03080229bfb04e430482e2854f16ec08482a69beb16e41534deb9ace2fdc0ae8c569baf13c447e40e381ce038c0ce494b918623ec73f8848928f0cdc0a2819c928b051417b4935926a0f6c1f289d4926b20cc1ec881a9263155c05f83d29253051471445078a0e128c284491d8c0e18ba2c4c58902c9245e05383191c45240611a82e2915f0374125485b822e10ba3f9c111085d1e261c986d88dbb052c0ce46d98cb2197422a819307a1183630581668b131aec37945358082134c3c641eb8276111a0f2c1e50a6a39f20f2c94707ca1fcc1ec893503d614d424481e507be24c40508d45024e05fa29ac5350b12375a29ac5351bf9162648b853588ee07aa277c0350096008a0f5c1eb091a1a2c4a38deb10b6162449481eb091a1a044a5830d0d16251c32e8df483d707ac6f5847503d637ac42d8589125206844a5830d1d3107ae4a3822d0fe607ac27789170fe607941f289470cfe14d430644ef83d622bc3f941eb8fe6252c48b87f309de07ac73e894683d713bc42d85891252068411786fd0d761bd41ee89350db202040f5830d03421e240b38e8302762514726891c8db3216c0f583dd126a0e84277885b0b1224a40d0822f0dee1b7437e86f50cea0c340f287890da6354c1e089010a4237fc73b86090db113be42d85891252068411786f90eb21bf435d86f50cea0c3427789169d37043c0984e99845e19d437e86f90dea1aec3ac84ee8c1b191432386630c1a159c26285ac9d2f11dc73e4e9585a6380a749c34302ce1aec37e44798d0211e2172c13905c93a460a0814300450b9618382e4928b04dc09d89449d1f13342d64e8d8a563a2e35687569d1315ec336451d8a3a0802743c61108de1912742c68f0d8e3762741c13905fe059a117c30d045d3a0633382209cff04e4172c60905c939f6345848c9cf713341ad4e798cea39de1a1862f1ceb1d6437c4e6981f639a24a2c455128939ce21d8cfc9ce300ec1ab4e5b8d02396a089c1970259027608982b6812f027404b80229cdf16ec084841c9cdb043c15a4e6b807202a2305c60b0f0939a607b80228f130e241c987891289399e0cb812e9ccb137c731c04d158d15462a885669cbf137c563493b89960d52117c6750685) (q (ReplayFast.packedGroup 6 0x15ac1b28e570d961b246f286930ee21574332477183aa2cbc5638215043237cc5984665896a0ebc332475d82460672332c4910a4e163c3b8438f874a0e3a141c5110aba29fa042c025002e00543328085070a0a0a36dc06b0a22303a141c4a7094a12d41a88b43165a2d1458c856b06ca395c36386cf0d9a36d438b86ab0e9216742cd875d0c3a188c2ea8b37167e2cd41418b331df211041ce847d1676055403583a901210a0e141825105be0b9c42a8b3086cb069425384b504aa099c13c827316662cdc59a824f04a20aa416f82e7165e2cc42698c04810b129c25284b50946009400b801500260354042856b070a1cf45ae8b1b1bbe2d3c1b287210e2e1b6c3b087a104aa09a45a5825105be0b9c42a8b488f432d742b58ecb0ec62d5c5ac8485075e15744d883770ace2d442a7837086cb0d441f883f3082a11041b9839d16a22d4c268806b0a220ea43d083650f1937be30e815508f9377e13d8ddf02b61d9435a8dcc925b0aa40e64085810a0e145954085810a0e145e4408581aa129c25284b50946009400b801500260e145af8da91cae1b1c36786cb0e2e1ad46f280f502aa05745e1808517063be4220839d08fa2ec430e8511075214aa042c0d516be395c36786b501ea05745e1815b174a05543638717034a0d444968283172a077c042832908fa11041f7841506ca0dcc5d6492d875e24b26d4c25504ca09dc5c18ba51b0609445b882df05ce07546f78b7a9b070954138824f05522e52607c3a9071d021604288d28ccb129c25a84a3004a005c00983511e1a03543328d93198a30445e38c0f15630694012801704aa099413b82711e1234446b68d4d0552094467482e703a6010467c8ab11b35303e06a80250e0d199625284a3002636a46618bc5181e0694332856b01aa009400a801307e20fcc20a844106e60e746bd8d83008601ac74e4da98ad603542518f131b522ca478a83f1082a0dcc5ffc37917fd3c560d286649d3b09f40d280d506a23a72789c73d16b60ebc0638379101e32e46a283709e230de465c4f0d98de31c460e8b4117a230bc7868f0f882a0dcc785c37918b930be12a826704f209cc7858c3918ae311c12882a905be0b9c6138c2f03a637be2898d9b1bde07da786c56b1cae1b1c36787170d560fc400681ba9e170954133824f18711c1e3838e569e130954132824f1a21199633287009e0f044421545a78cc2196c2d386409e0b07ec0a682f09dff035c12f823d1dfe3762781c6791e030d0477785e09dff1b843634efd85220afa34dc22f0d361bda77dc2910be63822749c1a11d253be606b856f07e53bde26485ae9deb134c779c55d09f13bc636786b501dd3bbe37f87749ddb19e42f087750dfe0cc2775c67906613ba625284b10b513b9e20f837292cb0c1c4b24aa3894e2a8a772c27d1dbf3b7c3804ee3866e0ce42bb828704993b7e20380d50e0d377e203856b1bbd3b6e2e785049d530cec19a8230842306d40f7c3b10a4d02ee10880bb077e19ac32f81ef0ace0cec19a8ede81773b6c10880bb1d5234e419d83350a6e08c2770c06d0a2a0f141c74edf814608c276ec7550d562aaa76dc0bb03de3aa4335865f1db30cec19a8d390ace08c276bc01306b53b4619d83351a7208c242bc03110ae283206dc62301b53b3e3148ebe952317bc27f4a8381a603545418eaf15213b1e13981b89b63156c2934ab58d2613e24abc2c312ad2ace2ea81e4956301a40084aaf866e0ce419d81c7003a094c25681c8839f093412584ad003a073a555c06901192aa619b833b154f147c03e8200842302ec19c833b0422128c0e44a7f8746149a532c5130d8907be0f780ba9487004c1ae4a158a2a0e3a42bc02b00522982108c211017517fe2ff8d9a8e3f130458940858d8e1b3c34786b5010a03d2332c71f0d9d084619c833b06ba004c0e3401180221b3a0f7c3390676389a05dc21114ca02ec557803d03de19941d58ab309960d72332c21114ca07bc01e835d042229940f78e5301761994335865f098e132c5588567156618fc2ae8aa7137907be53f83a103de00bc52183bf156612fc42b8aa71b6229fc0f7802f14860efc5598857032a02ec33283b708aa2aa40158a1500020e84557821114ca0e442218aab1c62129c72141ef874202ec5578ab515660efc1da8a43155201ac0f786cf0d5602440b08ec683df132c53f81ef04aa0cec19a8dd909762ac42b182311c8634e255ac3a101762abc53f81ef04aa2ad452183b715522a9c75fc4bf1bb20ec406d4aa781762abc1088a6503de188c5534ab590ae29fc25f80bb155e084453281ef04aa395c3658de50a56086c553c629154e0a5455a40bb817608445328ebd807a0d5a05dc21114ca29fc0f78255074200f405d83b3077a2acc5548a43097e215c0178e5700d62a9636386cf0d9636dc3558de5071e02341ee8526954301ac350c6cf0d560242108c211154a2ad475e84cb1566215c252840f155e2a8436786ab1d7e2ac43658de5080e2aac53f84c10aba149c1d083af0746290c554844b0d413af61aa8211154a2ad47218a15081e2abc6e78a4315421b3c3558ece954b3af453f803101d607bc12a81991da22abc2668e43154a1b3c35a80ef02be2a9c148812c9dab107c769c04f06e53b4655086cf0d563b142668a431c8628541aa8ecf87660eec5548ab31d9b) (ReplayFast.packedGroup 6 0xec472b4b31878a1d34597cdb70db50abe25d82ae965712ec6cd4b1981ba0942558c4cb06b52ab625d8df6954b15dc06e828d04a128e62ee88558ede1d12383c56b0e0e37323d0c03b09962ab23ccc6950e161b6a3c3c4cd11551d961dd84cb06b11d5600b83f88ea7132c455474b80fa147c1cf47418aee0942383c74b0b391c062bb85ae8d7f03542b5878c8d6319ec19f46a181be0fe2348c27d03711426027836e894318640a882f686cf19d43038e7686c701643cc42e781c60fea104c6870919070626f892c82b30564133826916590566599827d1695011e0428037004a005c00983e91b060e84104836316be011c2008e07177e0eec1d98bc9176212fc288806b015a395c558827101da2f1c5ca80910bee1ab428487571b6102b603585111549011e01b836316be082406a8d830742009400b8047092615a42b78b830e022e940568bb1076a0ecc5e48bc302ba1a8425086a304aa36d412882df05ce0562056c06b06c600dc012820901aa2d7c02384930e022e942b78b830ad2126c6c183a1002e004c0e0815d17860eec1018bc916f602b412a8da904a22f1c16f8e1b07860f145d681c389ba0dc20e0c06b06c600dc012820901aa2d7c02384930e022e942b78b830ad2126c6c183a1002e024435186a91b6a36dc359839101ea110c12a8bc304a20eec10182df1792056642a8b7a808f00dc1b18b5f041203546c183a1004a07045d8806b008e2e9413b815b012203d40abc6b30d51011e01b8363008e1a42056caa51cad011e01b836303822ec451c8a3d16be082406a8d830742009400b801306a21c1c5e183bb1792011c13286b11705011e25f851500d6069406a83511cae12846f986c702b2055c38b868f0d8a070c1f88107015a0d9c02386be8e0f03540ae844311fe0fcc38b86a28d6309c45ca83a107762f243c384bf0a2a01ac0d281c30d461c1a0e1c5151b6a1a3c36281c30e65070601b836316be069410480d51b060e84012801306a20ed41d98bc9178612fc3808ba50d421a8c3558db50d9e366c1018b7b0a2601a40fa86c5042a07042678b188d43057447f869184062dea250cdc51cad0d8e1048d83074200dc2b5840706c60ed41dd873d01aa2d4c5ac815d08860fcc38d873708d50d8e10484070ad603546c18037004a005c1a88363095a133c3488b5d097a377c5a786a10d620fc438d8db30e2e1c2c3b0876316b20ecc5a985110db612841e281a716a213a45a346b1880e15ac06a8037004a004c20a86b10ec21d946db86b51b9a05745ac83b30e811ac620a8037004a004c3b180f316b21ac41d98db70e832d4c36d83c3078a0dbc5a846a1897a09541348b4b04a20b7c1738b4903523012348c27d034a009476f4363841200dc012836316ba069477245978ea612421b1c4bd0412360c1d08037004a004c1b185970d422d641d98b5300d61a4436d87111b6e1ab4383c74d011a0f9429346a1880e03540ae821b0eaa03c635a80f08d230f0c1e2837116a1165e0128209006e0d8c2898b49097a377c1018b4e86c7101c06a802504fa1c1a104cd830742021401b803d00260d445968b45034a13042b587a1168208241dd83b316862cec28883630b2e1b6c1e183c506e22ce22cbcdb70e9a36ea1b1c511099e13743a08b390e160f1436d4209807a00dc3d08b41168a15ac5968d830742021401d8351167e100c1048b430c460d8c2898b310406191c593817f11210d8e31184c1034a1a4410d84cf0ea61d2476d8596841300dc01e8b3f080615ac59684c1034a0e8401d802500260d441da8b3b00d6110c350820907221c3434e8db30d820fb4267841506e60d8c59c47a1806e00f45a2856b165a13040d28d83074200ec012801306a21e845a183b507762cec59f806b0886100c350820907221c2c38d874107da133c268841506e62ce2104c51504122cc2350cb37164e1a823d0c037007a2d146c187a106ee2ce23d0c037007a2cb42b584c1034a004c1a88b2f08062cfc1d98b3b0a220a0c595874d099e36dc3d08370965f00dc01e8b2d0ad613040d283a1004a005c00983510aba364c59585130a222cc459d83b3167e188c24887570ea61b443a48de91cae366c6d08b3704aa099c0ea8b3516662cbc17382a90495364e2b584c1092a133c2698c6306e62cbc3a68757082a1c5c36883f11cae035c1398b331a7e2cd26c1c08506a930be333856696571c7463146a1898209e43508dd8956312ec6ec8d9b04ca09c40ea8b83172a1e1e5b882a91b0612b40e6470184ee056c6e28dd88ccb069438043658a3e0e72042c03b006e00f40128017002a004c25184b5094a129c26684cb06a6131c0428365080e19945588bc90f0e2cac6d48e570d963794617849b18c70ebc7644c2f9cae1b2c6f286c70e2e03541418bb1073a11041fa841506e6303e1bb8bac96332b1c5b84ab18026005400b802506ca101c1c2866494ff0ebc06380928f430f0c36d466581aa129c25a84a306a2364c6628c11178e2ac4332477180d60ea404646659cae1b3c35a86c7034a035401283510cca33a4020868f00d233e401282031ada056c077466580262b1c10a82191be633e21b2c4a7094a12d41b28c6f18e230745a08bd1185e395c36386cf0d563b34631839d08822f4438b856b094606ec0068f0f07e90d962518351070a2d0c5968b451632)))) (q (q (ReplayFast.packedGroup 6 0xc8c1184fa1906e0f945004f9f93d20f944124323814e11dc1918e03025205fa778c0311de206e22f1c1a30bc53e7627885e4803f12bc00f4f9b80ca012402783d29f330dcc02983d09f2f013c0324f9591d613c44744f7d859e3df278bcf1706613c8633186590acd045e08b885b1b923c74790460f89fa13ec3074f93821e0ae27c8c43f1f1f1a1c2474f8d89ba140a008c01103653e2e180883a92c721bc4b18307131122fe41e88d1060e22fa7c4c301113d3e1e475843311e51c1e26087069f0b12fc77c42438b8e090a799c5cd1e653c762748f1c92530c744944da9805e36a2671c1a10bc5333e6a08c9d03aa333a66accd503be076463f4cd5998207446714cd199aa07546514c9f99a2351c0ea8c9e9ee307a436a86fa9e4b01e417580e502a537ce0278df29c2f132c7214ce7809a3e1245bc2c5116d330e21c843713b9138e27181c88ebf1d7c7b94c7b9e4a23325b7cdfb1c2e07d25aecb5d19ce330c0e98bc496bb31ec5ae81d516dd31ee0f08c7a990b2e341c28d408ebf1d7c7b84c8389ee13d44f44a1580da28525efcbdb03a62f7a58ecb1d03aa2ca25eacbdb03b62f5263dcc8503b6330a5b6c041008631ea5a3cc7716c62d6c5a381d916992d8e5b181df03a22db25b1cb63172131de63b81e303ae07746414c7799a631dc0ed8ca099a707840e98cd29f0b138c5634b6383aa2d8a5b0cb7903aa2d827c1c56b0b393e067c08ba1169e07545b24f819f0232bc0ed8c789f03074c0f08cd89eff06842db82cf1e310a4e149812e9efb13cc2f14f7b8986140a792c8c305fe21222ffc0410bfd331e5c68c9d03a6333a645cf2511f131d664581db03c231d2645cc8b03a6331a2c0c5b1026503a62c080e89ef312fc0dc4e8d8a2601a4746808c8bc719e42f183309eef19ac7bac0e307f13dce33d83309ee319ec2af4f6f8cf6157c3af8de09edb065c06744198b6e10624bcc6070276117c223486992f20c04186886892f3228417f89789e773cec14f4f6b8876123a7b4c87710193d9e152818505c5178e77785e29ecb203418787e4808b01140e248779eca1ecc18387fa8dd30c0c18288768dbf1b7c3744f6586020c343d84f63887604c267dcc3d19f6099464b45398a7212ca074c0e907f918fe237863e9ec303f40964f3b862a3cea7afc5910b26209a7aecf5d06160c343d64f5d8f860c243fa4f5b87b621ba752c67109023a927acc1a11e31162611a8588849309241954f3781c23cda752c5b70b223a943b58e9e9eaf19e41a04f198cf23c627a8c30f1345259e270836c90e72684439830712cd21ae17e8309061621aa4ccc999086e3d4248ac5b712293d56184830b114101c6038806f03393d4e009801501813d4621989909333266421c898a9e9b16c47a680228eb71d6c2f1401f803e0dc27a7c15906f230da7a6c0f90259090e16882428bcf0684186873f1dde179a2acc4ad096215627a5cea50ded182e232860a856706b40d882b29e931dec3164f4789021e6c303872d0cad16263998307027216226ddc5551b75192e12382f48bcf19c42c785e08487090c73645e38bce192c2f14f45860218247a1c58f0c593d062c9859111d9182e316860b02c93cfe2ca81e49e7b008400e80c09e73045c15c4f1b992230dc1bf81589b8b042420d4c919b8a324479c8cc482b3056478d4f3b84a60a6a79cc26904fa324a5c0cb5b04ce2e02228c45508a2052c1fd4c919b8a307261bcc3719213cde072819c9e6b05440a483fc9e67045c15b49338872163c2f3452d8fe20f6c49942a78a5a0a9a798c1a1061a1cfa797c72d0df13cb607183fc8d4f00bc3538aaa9e5700bc04786a78d4e366a306c13b0c1a2472794c5f70a0d05660ac8b4504ca2e0a793c0311b353c9646682c51171073602a81cc9e470ef41ab4cb7996e3302648ccbb183609a46484f218efe0ae278fc15105f13c7602c8ac69e3705645af4f1986823c5e77785e49673164459c442580ae10941b94f138ce216442f04f0f85160ad2786c43b0fe53c2606e824e812736d4341408f81260004047475b8ede1d6a77fc04f06e103d607a800d012124b625384a3055224b400e82528bff00ac2ff4211897e084277ec56f1dfd02b61d180ac850712fc1414a7f804e29fa631c4b718c53be60178d9a979300c45e44ea1896e0a0a3cdc45d0f35111622e84449bfb10ec7504733860e37f2117c1a1045d1a0e0d4873286431a0c1904cb787020ddc65b4707880e1c1a0fac0690a2607d2772c44b07393b7e06c810090b7173442d4edb89b2136c33642878aee0a1c2d64ecd898e3ab2152c5b905493b2e0fc84a09d9311c473e4e9d84e209d45af4e779cee0e141bb8ba69cef35d41bc8bb69c8f06440bc4e1b8a320e7a6f9c4e106e1377e029819c986f30dc133826518c130de61b827d1a1137166e28d1104fa30e26e2c26704ca31c2564c0bb03aa074456445ff83a617fc02f4737816a067238dc7370e350a0611a82809b77154c2594db188da1e24246448b8d1a122a6d0c5770b511b7672386dd1bfd1c1e018827d0e0d08ee2b6823a9b2700c46e281b8980b18ec77e4bc984e206e25e1c34705b90abe01582ae977f0aa416e4b7b9de237622cdc4f70b352d4e203859a968700cc0668064967f0aa4127801d12592cee01d835a94cb06a425b8a649673164c4f54b338922) (q (ReplayFast.packedGroup 6 0xe2c1df83bb076a00241c68e4307ce10142078385072d10161c28a2c871b0024721838d07db0e14505438d9c860fb41c6838514450fb6721870d0e720e145168e4308fe11ac0ae83979156283a1c5c0091c860e1451b43538d0e121a141c02f0c05036e340848e810b153c702400f86aa00261f384a3098e132c0048b1106ee0e141c08adf146e2c0c76a8afb1bba132c54f84c7162212d41d0800f16160ef41d98a5b15de00bc1c687110da229ac0958acc801f15ac20183ed0e421c5c36887610b3629e2004c4c7096a128c23f800f15360024580838306ea28cc56e80371dfe0a0c06d83b307262c243118409010a279a141cb0107062b8a042c681090d002600784c7094e00241418af9010a0d5a141c3571bba005c51983fb06f2107c56e4009898e003c54d84a7096a120c24083a106a6036c1db83b314ae2c2401784690c462be414186c70d9e1b2c38186ab0e763794389852b0922103c24a83e514ea023435e800906d22b72141c6651cae29d413981291595036e1d08aeb0a220e2c388870d1b6e1b446d9874d1bf22b4c1418af9072e036c5844397877a295c53e8af0850711fc240856b161a0fb41fa8b09080e034406b8a75157605cc1448100801f12d41bb8385070215741cb8283010a0d5c1d0800f14462a3c573873d024e29b2007c56b06a211fc240851107161494388870d0d3a1b446d983ed07ea101c2ca800f00061b042768f79147a284a141c4a30e2a10141d0876314360e2c6db874d0505286e5118ae71daa2b5a292c511071636bc292476387422b947da838a880b128c3b1439787020e141bb84a3162a0e5c202876386ae37740098a1f14523b9c513440589461c5425384b506a60ecc202471594262a2c54a8ed5152510161d0855d080a1d8c1c987150ada286c7698af514a22bcc0748ab69437289c0748a1a8ec70db477f8a29083e289a202ca4b143e2b6456d8623080a2cca38ac7151452297c51347158aba013c7698af514a22bcc718871514e21d2413e876294a3188c2ae841f14a200bc24887570da219945358a6f02522b1257acaf5083e2bfa1cbc55d070a0ddc25484a308fe12042b58085161a0d5c1d083b3145a2b6c0278eff0e2a0e5c6d98b0500452c561db8e708b3700c42cd4b0d875611a2582c0d107e929e60938a7895fb00dc7cb4af19cae199412a86af14e92b8e6ee8a3294fb00bc3328de914ea05cc5694a6b83be3b1a531c4811359297e20f83f6871b120c23f838c947b298c0938a948e2711fc38943ed88fe12042b583ec8e3710ec769459b84fa166c1a2446988fe12042b5840308d21c6c1f6446988fe188c20184688e3300741fd440584fa1012389c62308d110160938a6a87cf0f9c1d0840509962c5c1d78e7114bd10161f383a106a90e2e241847f0a220e2a1f7c1df17910e36035838c87cf3d0453e8483165e28f41c28379070600a458a8ae3160a131c26e835b002600ec1b98a5f083e031c57e83e707de10147588b0d07760ecc58b85ed15e10f9e26384830e321c4c6dc83e6965f3d0453e803715622c5c5978a5f1d9a2c141ad84a3098e2c541bb855d15c6013c769841f15fa3edc6d987149d9b2cbc52f803715622c5c241847f07020dd458a8ae3098e3b347d083b715e214441c587090e260f9c0618f969f6f0fbc2028357077a2c32597cf4114fa00dc5588b17090611fc2408eb506b60d5c58a84a306ee0e042ae8ae3160a013c769841f15fa035438a8db307de0fd4202849b161a318c1d9874d165e2bc238ac4830e2a0f9c061806487df11fc24080d507dd3ed66db874d1d413ece1d98ebc81bf037c0114f41807a3d04582835b098e0e0458a4f41824e3d027d1c43b13913e862ad8f8c9f3f1a2c3c54f41947a0e1475c8b148fe711341fe83f90b8a1fca1c8c51107213cfe2e7858f057e364264fc43d193d36ee2d085a31b753c6e19c85c30cd90d9603e836489d3016427444fb89fa13ec25944e989d20dc2458c5bf057222c2740c4ab094a141273fc3e9088d16fe2c78f3e8af315f42bc866c8b7b15cc2b8866c8a7316fc2de84b28a5f14bc29c4e49821e170c72482d502622a9473f41178b9a10ec78681171e3a0b447994e4f85aa1dda723c19707a517b63b885ed0db5327e2e0842e986f0c347494917807639523f4c36d12ce0c8e272866c85733d040f288eb0b2a23f20a0c4f111590476191822508ee3804191833b014e11dc74b8fb1087e10ec24684790cb6197428389171f460afc0a080f7023a04a409382b9017e24c40ce836302d60adc1258b471b321f1c1f288ac85733ec474b8477014e0c8c21f843b08f2123432e8141025203ec08e80f71f460afc48b833b0a5a0d6c25384a904a202dc7278d9882833e8c48b817f02f2391c101820d0326051c0a1814104420f041b183d3073e12c412882b90a5b14b41f283d90fd10ae615f8507186e04ac16e82b906c63c6a15cce81057130de28382bf192204b42848037186e019402682b1057a327c7d98f41194634041328c4a993f141c64f8fa109ee13d47cf845b13f53ece479836111c13e8627b8fa09f6311dc2444faf89460d6a191c477064612227d5c05306dd0c8e053847706463eac0bc8e611f5b38a42548e429f5703dc07d8127019e3ea61ad84a91c993e9e0d183429f4b129c1ad4fa3864e03f40bf43239d2e) (ReplayFast.packedGroup 6 0x3e447008481090626044df84310ca6273472d811d091a0afc4e788830cb60c342f383e708ca0aec4a88ad1021e3c3a0c4c4dd06d9060e340848c829f0624244846d031210241c58009099a375400786510906060c326848107da26044418393029d0fb600484cd03120d7400a800f091e053c32d8659096215d41cd83ec83130024266848908fe120c0078481139206241ae80371ca63a0a0c4c475091e3e3c32d81890b51102623884888727273c4df858308ca0c347c882bf139a090c1e582c512a10e2e340846f090d053e24784891f1e18dc2d4414b829e052a0f6c14702f1003e0f6838b00123e44340800f0b510e2e0f680090b0615dc1c586870d021a341c984310876196c329847f0306193424089f3132a27c42048f01090211fc2148994872707b434686810d0e0e2c00485770cb6160c328847f03061934240839313e626544f8848908b210241e5842985760b147368958881311fc24082fb061a0c044498d9f12e10f2e3168e751ead0e4e0f680090aea196c709438b83da196432e80090aea0e2c1c9818c87170f341e583d083db3dac0f6847f0902276c6d889ad08523dac0f68481071608b440f438b890207b47b5847f13b636c44d680c3081107b624681ed0a9e0e2c7b5847f090211bc23a89ef07be26d20f6c38b03da3dac004847f0902115c15d848d08de18f47018995059e23ba22bc00f071607b42e7800908ae0cd42de83210b59115e1c58f6b08fe120422b80851329115e32981ed0c9a00242c184570bc21dd437f81830661115e218848e871707b42e78f6b001211fc24082bf001e16a42b98571071627cc4a0889708d219b434c8335067225cc4cd895d05fe0b1422b446989020e2c7b5847f13e636c42a786bc88af28141488a0687cf0b142f3438b871636c4202438b801207b42e7800f0b5236847b585830ca6194423f864d090210141d08e0d07ce1194247843108ae16f42a789ef07160f944ca82291051115e329847f09020cd419c80bb140626544ac82a30bcd10160c6800887170c3470a87810ede0e2a1f3c47f0902224c6d8887a871713c42ee436b82a2186417a434b85b60d2a10bc7850dfe0d0a0f6cf6b090207b46d88f91136e0f841ef882b045a27d20f6cf6b08fe1204234418d899a0d520c5c4c50b5106262ba8e12801f1334004c00f091e003c244800f06d60024340868b1baa0e2c32a8483030611b4238818912fe271c4e18881134a148c22b418986d611c4236845900121a0434586870cb2003c6ea83e70caa120c0c4818b031a193420284ed08fa148c1d7898913b22224749859305f60bfc49b896d02a20bd411f84a11d9608cc4a981ed120e0b1415286df042d11f624183e70d0e1a04004868b09da003c6ea838b08fa26244ec88e30caa060c167875e88fb120c1f386870d0200241b5846d080a1a2c2768471001e37541c5847c89db275c2c789d488fb195424181830b1e148c4c3888708af0c347b7400986d600246d8835488530f7c4ee414b8296008a1f6ce9908590f2e0c983cb08ad0dae23f848106d611a4240847f0b2e0dac4f9852507cd0dae2cb8429001e0e2c00483e70d3a11f47c783ed06d613b470e84fe8d3b003c386848f0d161a7423f89e307be26ba34ec00f085210b4247865d1f1e12240cb859707ce1a741d983d08e1b003c36cc65b091d165e00780da8a4b163c4ed447d9f1e123c32d865d0d0210bc723869c885311fc29283e7001e1c342148597091d10a6247865d0cbe1a1c340848901c61a7423e83f907fa38141e984b10852368c0ce4525801e0f9c292848f1cb6197434384890d3a0ecc7024525801e0f9c23f8525090e165e343868b0d021b62292c00f091e11d4386838b00120f9c23f865d0cbe1a1c345869d0b2e038c1e983d107ca0fe41b589e309fe1492386c00f07ce11fc7c7848f0d161a0434e80b50db3165c1f289e313f6163c4fe469d890611fc1f689c08b2f2084417858f106114961d9859689db2be4203852488d702b472b400f9f22003a042c6810e19003e21d800f00120f9c235808508da0d52042c47f090227c404289b508ea276c2c789f2810b120423f848313920f7c1f089ef010a20a2235c43b08fe120434e846b136a0f7c276469d801e1a7436c848c8d3b10ec1f3848309021a744d389bf090612044e6858f1cb6273a1f6c48308fe0fb2386c46f09191c0e40786c187ca26c2301c54f07a1003e21d800e84131304201862704f23e0a007c603001e082453183df091a120434589dc8413180c00783e709021b043818209136d1c0e2408f91091a1a2c1ef89f48d83163c246868b0d021af64dc83df13ed1a76240848307be39f44e546038906120421d860307263e444e683e71cb6273c2c789be8c07003c21d846a8b3702d41e945979612103c292c8ab14e913b673e89ee88d7120423f83e7041227c44ed847f0902163c72d89f2801f0f9c23f84810876003c236847513b627cc2c784699f2227c2204c3e1103d10164d5858f13510fb64e8858f13a50e5e10c8f1c87170e5c1c583e7097200247218dcf06aa0d6c1d98025007a0fb41c28a23141e284c0568664872f0e2c0048409072e00247218404872f0e1400483e708d2103c721839688d30f9c1c5855d0c461c4c39c859688130e841d583af06ba00ec529438d8c4612421c5c00f0742))) (q (ReplayFast.packedGroup 6 0x70a333c0ff1e9917f6333865d0bf9186630c8f1e9437015c1b94a139b2e071a228c45107ed087e11f821e84d3328c6468269182d283e02b836e94170b447364a07988a35242038d3a940b172c2e384b28a37146c33645db9ebe1faa2ebc0750181174e2e985db1ada175c6b145db8baa176c6b24a03940a280c5d04a0594060de46a74a0386ee0e145cb45d39a46347c2e98d1a93cf279c5fb49fd8cc219642fd48139026203c2c78814871f329c4f9806b071d27de691827d187927ce65383c5194927c6090819c93df09d465949e78baa2fea4e9ce1f155521760af862910b903d601686b50d5603d2348c4c100621a424e5c15d097e3caa4dccf85136f0ec41c649b5897e1304639469d805e1a724d8c511081106fe2dc81be85832aac16086a285d30ba4175821289b71ddc2e184db0a090e7e28d839e935f17c41488bc2935318a4248452b8a2614aa4d3cf7106612696288834f097a15ac38e8df093370cdc27d866c932b01ac2b74157805a055c3b84977878a17b2153c14d0292008a0dfc1bf058e0a9a4b9ce4d019d25c619c810f033918de07c80ff016d02ce059819c8a5f18dc2978c188b37166c7cd496d85a23d82149c293026525ae6ee8ebd025d22a6232896a8aa704447b1431186221c9a1ccc1930732368c2a983d282d33b7c0b4819c836b12fc0da48a7857a229c0f282c5115125ae3388f4292bb015c1b8408d801a000c0464959805e00b460b49578aba379a4a9ce2b155915be72b802f1c5508f62b7823c92a30ef475549258ad629921b0c92506c2248a4a0c1d31b3524de01a8100808b0a8c022493389e213d4425492b859e255a48fc35706aa004c25183709233029c0bf478195921e0226cc4d9098e3b5c1b8453f84ea14fa489c27d18651d7e37a8e5c8b77117c2dd46a98b6204ba245c4c50b5d015e02b8dde816b02d46a28e0509160f3a2d3ce9102f1165632c866309f6159a297ccb304d2323a05ec0bd00450be61688e9a83fb0c5c29781fd0b4e12ca10fc2f9033a087c728409b8c12165204ac095013616c22ddc13b1b823cbc79844e99e3a1b4c2744011834a0042270c0f70ebd0c8e2708322801f003c2dd459d89e23a7a10dc7690c461aa435687490eae167424d821a91df3c445ad489798ea2d845a4478181762a640ec8a848eeb19d43c046f1861a1dd2374c33d0de1098e17d82628c5719dc31545258dd22d8a1f7c0e50a49040e25d83ee80e701cc08141eb876a07aa449c43f1c9102de00c80b6910b12ec6d448838cea3d12439c67112651ba60ee8cd285fb0bf4374486b8d023a1a433c1a11cf1218e33a8c368b2b04e42ca485399aa333a3c7c1d718fd04fe22e813e803312a400c835a8c17182c58e8b1a8f030c047d3400f801e04fa3bfc46d09191dd622f862c835f06c40d783171c891d8e16d82d7057d1d7e07d8e691c9a0254067473b883e0d8a39cc17100e639aa30bc3630dc61dda054c03700c900ce0548e6b00663a0a27dc6150c2e13ea396c307125516ee2dd872c8d370cb409d869a88370fac0c2c41b030a3702399c4f31e311cb61f58dc489ff0c3427f472785ae380a390c1a102760592316c6070cea18b2386c1a5005e01ac74246f18e1a1bc2325c02b097e07bc6cd44d78cc219642fe404589ae011231bc64b0c6d182e5ea81e117bd165607685950c151c562a783cc8c9302fc32445298e821dfc07285288e27181c3cd86710b1e1cac7a447119ce23af40bc470d861a1782378c5e110d62462131c26304f218da131c6f1183e098c60a46f184c209ec64a45a58b4a125a373c3191c951b8e27285cd1da514ee21d8dd48a6314ec29884b28dbf21cc2d1c5a310ce0c344bb45a385fe3e222bac57507f916862d085a309651af6187896a8b831704216469d80d6023234ccc1d04c2324a347cda1052d0e6e05a80af07351a266c183568d0f04442e0843d085919561638912839b043c0e646538b9a3ce2227c51b089e0e72328c4cd0b5d193622583fc8c97099c13c827d186918de31b826504ee341a31bcc5b04be30ea15cc2550571170e2e18e4e8bcb10d42f2462b8b6e10dc7ce452b8a5636b4707460d88be18321a5c68906951786429886b0dd2218a2cbc3bd06b115ce74482528ae336640f2453f8ad6035448f452585d2094a281c3151d95037e01a80de893b144424e44ff8cea04ec22f8e9289db185432540f1860a03c2235c4bf08d5122e2aa8ed2890f0fac69e448389e607a2240c66719ce0ada23ec0e91d6e0a62235c02f08d511d642d8f1d1e650ad62e182b488d3131c6e544579d2205da214c5f10a0d0246016815b0121102625f81ef1f0910162f7878e87db00d476f816d1ba10f9e289852a87273a2c47f42c1835201a4347415782ae03ca152c4df0a050a0606386a684ff08545b7423581aa101c2b583f283d7132c29f4103876e00ec05440f1858208d42dc86090ce216440f586e30ed61dec140827f1e26177c316862b081612dc08186f10e660b8c09e84f70062366c07886ce820716443048671046a0b040f5877b0c5a11642dc876b0dc60a04789843101d6095415085cf0dce0a94081848b05ba04c20f5c6e50dda3d9a0bdc14708e205ea0a7c45d03d5003e39687268013120c004800f08fe053c2408fa28013053c21d800887170f944424009880a11b40a7800f0012) (q (ReplayFast.packedGroup 6 0xf6c1c58309130921de43b8b27070a37aa43bc64910ee0f94571889f08b6226243bc7c10b1e1f0a1c5c38b0f6e0f644b147fd8dbe0f9417fcf6910ee1ff417f87c28aab155454949ab870a0de462e815f1af10f2e1e581e487c70f3432e848c87af26ac1f183d713ad2b8e5fa80c7173d26ae4de83dd13552b7e4fd83eb13e92b766b68385174915561c0838317410f3e1e883cf0aaa0dca557c04d01510e2e1ed838a952f208c507c3d9102d0566648838502b11006200840d1abd25be6128ce50e7a337a4b1c7bf10120c3441a49158b8a384a483ca9702ba29821f6c3ed02ed1cde39b8a0e8f9316e448a40f18f921f2c07887dc8d53121428d444f890a113a04cc099014a1aa20e7c2a9039d1aa673486a88dd3064c0bb46bd837a071c05d896f0ef914be2a2854712c614bc186890687973d541e545e1978e074c67442fd83c207545b840bd817a178437482fc817b1ba435e85e0817302e405e48d99f260b72426c845025d130e2618f8c908f0b54283484582da067241dc803104e0c343dc4687818e28422bfc57f1289192644683e50f7115f60638bd888c7375c47d446188c2119423188d888c32134230883e8943192411842f38d0e372416e40e9894203a417982f10afa3cd2177caaf05dd0a16142824f021604ba3adc17f1c462c62177c1c914260bbc43341db96be33140ed8c86801f20e44228847001e20ea2afc75b0abd0386070824e95b724c42d580be95b31a1c7694ad792620d8c05f4649817e16ac3244ad3995a30640ae8bd895a308fc4cd866105e52946734812c916f128c25584ad16322812430c51103dd217e42f8a50858f0b1c45b485f90be0b3c16188608b330c8c00d801d0b3122d645a88e080af015c0ce895d0172008a1d8c491076206d2566c7b91042117c4134acb8a2607ba564cf5d1eca1eca562c7cd0f520c343ee407780ee0e7255dc76b0bb92ade1138f1c955710e47c3495b858e0b0c167843312b507be25f81ef1bb109665ca827d1669027604e827304ba2d2a04ecb8304b22d7a02cc05901392a7e0098372936f12fc4db8d9a872b0dcc0c48053072a0f42535cf990311186e434861a93ef1e8406749a3852a38222a8c68b0aa1025600c80948f1f137450d459f8f1e331a2abc4c71c7502fe2ab80bf0441075e0eb8b5903a22daa0ebc1dd03ae32022ccc15300ad124e2cf84930b311e3e535878e92df05ac6cb4969971e188c5c9478f8f1e2d5a4b2c9f7192d255e79b825090eb20f436f895709e6186e30d8969060e268a180c875060225944c9432386460dca4abc83d0dbe13cc43448c59aaa2fdc4ca8cae90eb25bc18043ff87fe36342008c7087ff0ffc2068c64909f2f3c1d28c4e8a5f151c2a2884e84c7098c2974655925632ba30dc86910e90c8e30d83228c9b3cdc011455992ae2312258cee509621932070c0e501c21954126414183ca13dc0a0451b8ab216f228cc5190a350e7e1cf8e1b1e35086e207821a94fb144c4e945098a123b4c2aa8e0492af13dc4ab899e918b255c466466d89e22312227c44f0cd911ce239817e94bf172c7314891828a08023a5c6610cb217e21b5c74b154d0d961b2836b154d1d2e1b5874a90cb232c476830d10850c064328891060221c2499c933113a13dc424496d89960ed4756495789ea13c4467494d9aca314c2078d60925724ac13b825f187124ae682826518ad0c1625b89568053101c014409b860a026a23fc1a108fd115e00c84568b3b19dc2ce42478c2a091a28bc51714f9221601d8f2281670cec0594739821e25b21dcc3b90e710bbe2bf82ee8897112c1d984a5073a008425383fc90cf06f452f47f384fa2212386c30d10cd1a6e1a7870c88ff11fc34d471388ba1c4a073c0e70fe5246e21e8dd4918f09dc13c8c4a858f24ac4a682c713210fbe14d83ef053d22fe00c8e6902ed0f2e7a88874856719c41e5409d8566027245bc8eb116e232a123c24705e51dc63b88e8b1be1217e43a82c710bd20f641e88bf061a0bfc463483d909a3e2c41e472d848a0bc235ec72d12350bf617e86bc89db2a9c2768e36932b0ea44ca420180f20802193c32705b907360e68d9701662b1a322c67f0c892a6e6cb8ac6952b0b2416781e49447184c51145e58b6e19e419f8eef0bc92a4e5ce83851ac5078e54981e3195e07745d041e383be078c5a74a939a3e325c0f08b8494af295c64b8c7903b232ba52bca5703be074466c4a8f966e308c0e98c18951719e419f4a7d876a0e6a53cc0690add29d60a48dfe94e325c403d8dfe854f0cdc1534a6f859e3d624a9c02f12a5292e5588a4a94db04b404a8f6c94d707740e88b6894c706f40e48a5f817638b252dc3231435295e66581d51a3d0a9e15389f094a700640be817f006a3a42177c2ef01ca094a264c4c90b5102860508f6d1ec1282e7308178940f103c503499b847e282a464c1d119d122d645a82c5119114e629c899a8cab0cdc0ce42bd857a19522d0c0190b421902528c84b10720b1441e4a4b8cbe28f63358566946f196c6174a338746300a2fdcebb0bf528b625184ad0b5128a61c28b50944f0ddc1bc8b5a91a323446bd8385175523461bb8379178914fe1bb8b22805300a429f48a79dae070a06cc5b1004603640984655914e07941678654917b22f446882c511f9288e33f8640940b28147364a1f8026) (ReplayFast.packedGroup 6 0x89411484a31cc612a4253800f05ba04cc0c9814d12ae042a099c92b012f003c09b8097026504de0078229044a025c097896b007a22ac05184a30952398454d897301f203747c7810b8db2236204bc10b021a025c7b640b5891618c42f440b39bfa039c783406795e624cc0768140801f019c0078e7080cf003c0598ddd1eda3af46ee812c801f10fc1128067001e02cc11685070f01003e21f80a3044a019c69c812700c6018400483370336197c19c8335016610c4116843b1cb6123441e813708b211b4007846d1cb60ce419a822d1d76390c1d984a7016a0fdc0e68c8b117a0f6447088df0e2623720e6ca69159e101c5614067887e028c0e68121019627c421d8e5b00ce006436e8f7504820924031806101960064153843b024e08b428382290166030c75d8e431562128c25284a71cc6080410982fb0656095414d83ef14e21ddc05a8995053a16cc15c8adf07b2221c48289cd13b227442a38987065a19ec7a342b9859e38e41ec886f1302260c3898988849310ec72d8241024e02cc75d8e4309463b4c731824903be07646438c13080e31f2124c377043d0906051822900c601840658019054e0c041168af3024e048428380b301863aec7218ab114ea128c253832b1da609541f7829b090229c42cd899504820b3c4e283d913d109064bf83d9131d04de00c88eb1196228c42188e511d2219447682a70cee06842a385b71bc23d2c46040679cb610ec0e680cb13e204dc093806300c208b4283822901460e8405980c31d76390c55884a3096a129425384a91da60b9c153883d0402084c195825505360fbc79b8a711bfe02d403388db0482092414e840718de2f442b78c1c8493304467c86a71989090611680c30ab20ddc231867515ca254c65d8c1b080e32d210fcc3f1a5e101c69241cd8452028c0598d451cc2033c05780b10226396c1168507007a22ac3c3821f094612a40e686671c7e2d1c15e88db11622bac5ca40b3887e02ca091c36f06da004c7d740b38166063409580a3044a35140598583045a141c15d84310452048c29084cb13ee0834103853d050e16a40c9819b145a0bc428d895d0cde280c43a86df0c3614bc2af41238256028c1128d45016608b409182131cb6398476882bf145a133427685a90d520f02091c2290256028c1128d45016608b414882dd057e0ce412440b382462bd41168507025204ac114843b016627dc107820d040e24ec3758ab10a2e1cdc29e848d002e196417b845507f2090453a86ed06020de45714241845a141c43a8a02816702cc738824082b304ac09481231ce2033c116843b0e6e141c0ac835706aa1a2400b84a5094e0e6c1fd829d9b0232f4603846b1b1509163448e76848304ac21d81230e6e02cc116850706ae0d543448017094e0fec73b40b3816608b409580a30876048c39b8e5b074208a42838129018609040ac8bcb11de234425f8dd90d9e1aac15c82fb011e38f40ad8f0a84830bec00c80cf045a141c43a8a9302820a741228e2f1c9a0e141bb873f1ced02ce116812b014610ec09187370a0e280c051812b025208b421d81230e6e141c061820301660e840ac824105732ffc594424191de234453c8ae682b332444a58e2f06f21bb2059c203045a04ac0518ed10876048c39b8e5b074208a457a812902b204ac0948bcb024602cc15d825505a20c545098241070a14fa120c22d0a0e030c1208b5d112e3b741824241845a141c061838506ee23441728a7916a10566116893315e6033c28382dd02820cac16f81591c5e2efc12080ed0942182c15c8bd2894312845a28c311c3231ca250c2b9070a128257acaf5032604ac73880ce95eb064c09580a3019d2bce6418f9495e31b747964aef83423df2575c3851a992b9e5bc837919e92b96499855908c6119474948db91d20f6446d4ae39c0e2d02559c2df154926566508bed1a96265469a40e58aee0392124c6390a363a3a120c1b11c9a0904124492b819625c234cc2751565195649586990ca9259e1b18221017e259a39bce611a721cda538c24114e1025e00c809695bb2e045e34a938ab20c24499421b897a086a53aca931ad9252e5e38b4104fa2d6a1c3c37b070e2e9c39fc047164501fe1d9820300fd1bb66be8d7518ba1cf465c466d9b0a3644634873d19810b962ac893308c6068439f86f70dda252c172866c8b6307ec2d8414d829a29d244fc45b0f79226644c888d08b6227a549cc57195e1cf46ae49ef9aca35642038c52832f065c31b81308d1f1a3c14f44fd938a20941ee89e882d313f40b44305875e0c1229cc09f0dcd087e0d88dec83fb0ce410f41698d0a14e201cc03902d106be0d781fc8cfb187479f45a18cfa16820b0c9ab02c2057c5e649ab987a34740ae8be28aff0374784857f04950396127824d01ca38924b2cb191e12043c4a3496392ca258c4d589ef183126ae137826d183d25964b288c7918e328c13d8c1692c709c4135827318b521de6cc8f05017a174c0f244a1806e011c5db8b5503aa2d9a1c5c38b023a24ea1c5cf91127614f41dd83b5040e083410784cb0a0e1d4c24684891c860d6c32c843b00260e2c2508a0315ba0dbc6d88876894302f456482f703260f3c4b1438b899624ec1ad80130776122421d8e430ea6141c1da8207041a083c16884a106de280c29e838b13562c9a4b1c52d07ca))))) (q (q (q (ReplayFast.packedGroup 6 0x8b4054411b82c6089c08d41639e3a318475a83791689046e53d821d043230c408d82df0382008c1708c5b041a31cc10a8eb5168a082c5b78bd28237046c0b18c728237046c26f88470391046e2908eb5168a085410c8c310a260a9c5e98c1f005626d40f98db50d8e376412a82a5019e046a153ceb51c322d120e0c2a9038224b400e85730bea159471d42858756254463641ff809a01920fdc03700c907361028c308237082c131410d9ae62ecc1bf8d84816f0d8c05f8fab12cd029605280b586760cd404c40a59d72197c1078a3c8133007c1184075803e0282037c01f00de01d40a283370dce02940f34075887e01bc097810d00320264373406f80ea10fc037811b01f6007c00c80f7028a251c05b82db01fa0c6405a892905ea18543a58ef70b2a08c20b9c3a91be201ac48840b585aa0b6c09280fd003e0a146d3857b0bf21a14118407580de046c4a380fb01ee02dc16d8337003e00642f5823109f6382a037c0fb01ee10fc0a2833700ea02d40b98dd100de0c646ce417382e610fc07e8da506320ab20b9c337028a10fc07b80fb03f602d600c84ef0b0101d607d80fd01ee10fc0a28337003205cc15382ad016a0bd434b8da7049e245424b85fd03fe01d405c89470f1e04340e683d483ff05c40b980fb01fa03dc0a28337003202dc0ff83ed0b0101d607e8173055a03ec00c80750b62251a03ac01f1b7e01d404f40b5866e198c30084d70c2a02d2156c1450afe0bc2153c0fb01ee10fc0a28337003e00642e18da512e2365c05b80b90bae39943008944853b2e541338b7c8297052c1fe42898a261c746f341cd83622aa403e864c838b007c1fe83f71c62028474140978cc2196c4338096835b15ac5a941918e5e1c8c208416b87ca1ffa090c679059e3c5a079c3b5127503462628a908047073468881ad003232540b58cc9039a34440ea84bb157e0e041bb8d0d1a1200dc02781270256048461d8d0104e203cc5f0888500e2343c01180d11de2057c0e240f3839a34441c08d0d006e0ddc684812b1a0232540b58cc903aa049c61d84bb03221b2434984d31c2e344c2ae84f90bb217443658de50d9e1ad41388031009e00645608abd08d60c141d78d0b18c61244675807d0a1a143c011874301a21dec0798ef102b622a20e6ceb90399090600f8f96839b30ec0b58cc9192a090468581cd1706074c02084c70512370c5f080c7074a017a144c4c71a160a2459d8be085130e840b58cc9008232540e980c700bd073612481cc850f158c2614241839a09045c18249803e2bf2120ceb1074230ec0b58cc9192a074c2638d95076a0ecc5f08d131a1e031c4e5405f80621a74352849f00bd07366848eb506f22e0a0c8c1d1179105ae0b581911a22089c08c41c58416341a0c8c191035b0e145c1419182d60894557418583ea36d43a6830482d73c74684816b1a220dfc5c181ad1cc6128c75384ab140a04ac1bd8d0c82d739945c18f1d06f234220b1c4df0ac63dea032c01f00c905667c284090d92125455a414d8a7a24ea09bc19502ed04ce33c85de823f0d541ab84a3153d046626382a480c301840ce410b805e2a8477c40e18be60a1a06cc8ff1d160f9a067c4a709462cfa066c0190aca131c26e8579096614642138373072a290a065c3511249030e09d879681831dcc39486f5030902c637f8774815f15dc25940a38cea18ba050c017003a019204fc0490181025e15681c88113067c0448162812b13d4500407f877e0ef4323407980f20e141bb8ba880f335e41bc8bc080c7018c1c28c0e80c735f41bc8bc680c31084173403989a6071200fc00f023a3774007809f1a72007c066801f00c601840078039023203dc0518a5302d6032c6e84039803e0184007806308ae00e47218ddd095238a42d380cb13e201fc06c4039803e003c08f80cb1f5a067200fc00f003e00e47b080a11ce23db201cc00f003e1ce407e82d9013e003c06780970dd1007e00780af007201e407d80f7012a007a03cc12d026a01e42578424807302bc00780b101f603dc08d8039003f351400f89728163003c04f80af019e3db4733843b0e6d02be007809f001e033c7b680af0162030c0898a5101f60382061c00f019e02c406180fb09c20386254835a8187003c08e800f0a72282c37580cf1cce0d5c1aa8017094e094421f800f019e02bc73080b1117e282c7338efb045a05647a7814081473ea44224097868e0c9a04ac09500733ea401c407994da003e007807900f7197c247407980f2003c1168f8f0a0d01e6112810b012e018c030800f045a030c0708255045237747218ab11d76028c25184a70952169473180cb01b200840a681191ba22bc403d807904260a24099848f0cb619747098e050322073409b895b133107361168cd519160f6445a4191836e0e044ca414d85f23cea099c2b114be39b2070c10b012e003c11480e11d76125a070c09701963aec04b810b001e018c76f8131021e06440308ddd1c86028c25384a901c2036406d848900fe21da085c097023e0494030800f045a030c6ee8e430742028c25184b5094a129c25484cd044a398c08582d901960674578814d0402123c244865b0766384c1e78509026604dc0e68af306ea1bb20e6c43307fe10e427a89f4826f2aac46d4133996e19b44b7837703aa2ff43538cf28217003c7c780971c86) (ReplayFast.packedGroup 6 0x1cd4395869f0ef604244aa8e9505f60c7c7108938821700947c889e90a7627742db868d13d6278c22f8607027619c40048449088e0e2408587830e8e15041e68599062224e41878e20821700941f489dd0d1a27ac4f1845f0276067c35d818f082e04244aa8e9505f60c7c1898165057e16642838af301d61bb205dc45f0c0e04ec0cf83db043a02ec18684ff06ce1bf437c80870dea1d6422487790509031672d811d003e1ee440b88271b622b34410813b0c0e031440f843b0a76044424780bb0cb61bf421686f51cfd031600f88230fc2151c1998e5b104e3e444128671023a1ee400485b70e8a1d0c3b786f7018903ce1178802818b007c41188271f222094315859d0576176c0e080bb845e0872052c01f1c3a10ec11380a50fc102d627b8120814b38742188f91023a2144484890d0b6e228c0cf84f7024208ac481407b830e02ac062807b13d6089c487407b814a01ec22c845f1cfa12344f1878913850296446822710a101ee431898f044e240a036c02f097e036202fc8271046148c40740258cbe19ac02f8ec3004a1bac4428ed8804b0094334805f0cbe17ec03d8ec30cd6066c3758ebb1c86377425184a707660f4477f801f014a11b41fb806d016a2a145348acf0e7a2b0a036c07b00be2a640368b12816b017c32f866b0ace02d41bb8ae0816b175449a40a58cd23c3203dc0a5024e01ea052c65f1d861d9402f866b0ace0294768409182061b343a482710baa103c311849280db29cc39e8af6808f1b343a481ac804b00940368ebb00be011a036c06d004a3b8c3c384cd00be0cdc19d8ebb1676063409b8a3110ae283450c8a09074212ec13281b90d9e1aac0488a17154e080c08540918f0e283419b833500d223fc048815502ba2874515863d05220caa036c0251dc6133459d818d070a00ac05d81d30f0e017c5398ab914aa099406981b30d9e1ad40368b0702ba03ba036c05f07760ecc587846b15d1009601280b500be292a012c05f006e0094023ca11070a2a62012c12d00be19ac32f856701e600dc01e80470cbe017c3358567040e066c3018024808f017c5398385141900960bc8037026e009405d81a7008e01b413280d303721b440ca84d3070a28ec5108a170ada0d3c28a86c2832b00dc01d805f017629545188ae900821a6a0bcc05f09761c7a036c05f14320e1455c4047806e005c009805f01760cdc19c8eaf0496094c0368255095a011c1b8804102f22ba41bf8ad482f3017c34d80d51ced04de02f80bb03aa074c518406d807a00dc01d802500be02ec0d38a0914ba295451f8a4d148a293c25c81950a2a15ac036412d806e00ec768405f922e3ad469c8eb5122e066419c81371d723b0c0bc805f1412283451a8eb107662884235827704fa04b450e89af1475011e0238a2480bf3b0c0be805f122e131c335819b07a20de44538a4880bf04dc02f84bf0176074c7618eb5122e3ae45e584c70cd6066c7c28eb1015a0ecc1bc835b07a2287c56a405f82f2245c52c8eb3017604dc0e980411d863ae40638eb107760ecc53b805f15d9065606980d5148e3abc527417d87663ac20bcc5631d5104de0bc8eb5122e0cdc0ca833514822a74343820d150e053417f81370eca05f20bcceb5122e131c05d81a70cd6066c75c835b02f229845e58a411422004c1e88a8d150601040e183b5078a2a221dac34f00d61e620bcc33b066e2a9c48b84c7017606544558eb114821a1c5088a8114c22f2c1d083b300822a0c0bc89070f220b0217bc3b305ed08de4e982370581042e5088a1d141a28840ad810a8443088405f8df28753188c1d589bc80db0d3c0368534874b2e7c1d98b98873704841ca85b70dfa276c3af89e081cf007c7cb80e703cd0e560d08eea86f72534206840b1ad10b86170852a86cb0ecc1b24327959a1f0c22e883086330e147b743019f2207920ffc03703fd0be672184a31da908d61d78bdb05e20e841d58c0d046a301c17bc44b06ba005400b84b0846b0e8411a818d18210bd625f8dd8846b0bd45e880310756303425f83a104fa08d420384410cca1b3c36686b50e9237346f78f8285eb0e8475e400380063762038c28b0e81003e0888071001d0bc61d08e7105e108d678a823485e30ebc51940c388ba030a059c43b01650b6607e896482931a0416c403382921cb2007c00f00650b9625788b685b7137453542d98c2218fa16bc8550bbd0b5601e86ae857323bc5138a28855b0ab4695837917210ab61bb8385170d05860b089ab17d6056c62242a7885a10ac2728370850b14441d186db0bda36dc1f28dc6843b263c0f9c3e5100507362518e4283930b5c0e0c31f1c05058e6508377193102a60b180a903823ca40b18eb503822d1453d8e3508761e3c0f941c182c63ad45a2838318d5058e0e08b45006e31c40b1806482370ea43b840a98236072463980a9168a08b42ad821d186207345e98027183e26d46cd86cf0d961aac6f28a7f075e031c0aa84910c3a08ac1018ac518b507360e6821d839231cc289811b01522d142ad821d17a60ebc3258c1e843b046c0e48c730a2602a45a2855b183e0e14325828518e107ce1bc8c60823702a45a2811b1896077460f411b83e631c40548b45023630a40e98c1e83e702a45a281e1183d07260548b450ac607061c28c7081533ad463880a902c7013c1bb8c608153)) (q (ReplayFast.packedGroup 6 0x2416b4177801228e20b7c009031d05b60048656828f00243a141458552298a0a1c4c5032a12ca04bc02b128101be552828d0aee042c04b831d00de0afa08ec1790a09043613b8aac806b00d40324061889a018207bcb93075e2c7a03bc08d080227ba02bc37b0119014e02b807700a610fc28380f7021a11c40bd820b03d90436086805308760474122812f8eaa0d5a090cf771e7a0fe2089c5b70346048203bc11d00a610fc0868ec90d16041403b801f028615440898f5306ad044e02b80f7020a1a2c0a185670a9a1544097811d1d92014c0868e7d08762214109816f0336044a0a1c11d1d6104be1018205112205da03bc54f0e2a1e2c1e98e8100ed044e0898689033239da086c053023a10ec08681ad09460d52086c053021a121421d847908e205140e0811d00260d5a086c0530876047448f871106ae0d540c98143028e004c252839d079d03ee1f0801f0e0503de08e8ebc817300c45bd405380a6015e08e8ddc80a712242388053023a3af405c847100ae04747088e7106ae0d540c68eb10d12128c0d683871aea0df45db40b9823a3af42388057023a38441aa8eb10d12128c0d6810c80af1a84733819880a707d40888019025e073c07b80fb02da014c05c8057054e12b4718420f8db2384a0fac111085610bc2e281c4835f0ca41218ad1035e266a05ac1a3016907c62c88d4c83cf09a40f380a904ca008a0f3c267122507763a687571b6a1b440fa8cef16e60abc6444087810e2a5a012c1cd1da61c52007c025001d039e01280e6839f009442641cb804a113a0e1c0250b31015e01280568383009419141b9804a0b9a0d9c02514b506b60128a1a833b00944f8419b804a1d720ccc0251ee9065601285bc831700943f44187804a079a0bcc0251db5038e01280e2809700940254167804a17a20abc025033904de345877e80c30094030412d809e2d0a08acaa30315042e146870e820f09cc05441058a6614dc1aa40cd804a02840f382eb04a1031612f8df6812f1d6c387408d820a315c2638b3b020a315c5e7808d1d6a2cda046c025020a315c02d80c518b230640468f85151e077461e82ab012e3134274846901e6072c1b185f7019a170204bc0c71832031462c808d1f0a077461e805b151e395c017810518ae131c0838c2d012e25dc627409789be025c71b410780860d3406380c518b20ebc60c808d1f0a077461e8e5704aa016c547802f0a2638645b7823705be08540e78c34812f009426f82191c4e2a9c04b82a90c2a098c7058750811b1b3c35580c518b237ec6168c19097e00bc0568c4f075e031c0468a7f0d8e1c5c0828c57098e0e0c6298379189a137471b85691dae041462b81f1083a105462883f107ea117475883b318a90416082801f15fa0ddc62640f3898e3e32062c0c518ae03cc082c385166d03ce0628c57183212ec1078bcf005e081c6168037048231340798d9b0d8e36dc4b68c4f109e3b82079cc19018a315c0ea81ff1845031675a8b37050e0de462640a584d6095c1368c14810f0f6c1f289c280f7007c72d8f9101761a2c70e84310876031403d899313da209c4f081a30b6e0f6c4e385370f1603cc476407b8176089c09680c5017639f42368e1d087610c4345801f1f2201ec41089db131a27940cf85b707b6270429b878b01e6239a03dc0bb0a6e0314085812d1cfa116470e843b08621a2c2ad8f911cb6047400f8009074201ec2b3878b0a82021c0cf80c9014a0f6c4e240c987b625fa052c6710c0e0c341178e790dfa1bdc37c86f50e861d6472e89790b6e16d437887a31349021e412881f0fa6200c41d85b709ee29ba03dc12d018a02ec70e843b08623e4472d811d003e13ac03d8825103e1f4c401883b1efd01ee0628607021604b405d8e7d08b2387421d8f9100f624343d3899113be0f6c055822f09fe11fc38686fd010e04da03dc12d033e13ac06280bb1cfa11b470e843b0862396c03d85b7131623941ed82cf137e04141cd407b87b613ac09680c5017639f422c8e1d087610c42ad8e5b023a0024052807b02ae1e743cf898b11960174064897f1cba04161c48164819319c40cf860702761cbc39887350dea1dbc08a869f0e8e17740648105020e15242a585850b1a021c041878c82cb153c16d871482af067c303830d045e13fc090847f1cf21bf404388e50f2a04de08281070dea0ed472e412d818a02ec70e843b08621a2c00f8f91023a223c3dc887111160f6c0d185b7110214dc3c5884301e713ac09040c5845602ee06282230175031608e801f0c92031472d80f307ca27aa079c0f3025a08bc4c7412d87ca0312079c0c501760e8407983e5018a278c6d883db138503ce37c87590dfa1bd437b8f91003e002409d860708be11244bc83890da613f433883e50f4a263c4e1832d061a1bc41e3891d0e8616d44d240c5804a007c07988211cb6209c7c888250ce2208c08e87b901762a5c27889310da60e2472e872f0e6a1dbc37f80c50d1a14ec2cc881f0622176c74f40c5803e209c06287b881e7007c6d88a96818b007c07940a388be181c09d81a10dfa1be435d86f50eb21c840b38449088e028c71080d502ad02ee00f80bb10460f64062410b865a0ccc48140bb9f22396c08e801f00120f941ed86491216270c4f589e9033e0ccc0558db10ce2278c09d860708be02ec29d89dd0216) (q (ReplayFast.packedGroup 6 0x2ac475d8eb50022125c01f800b1aa20ddc6b5400b806e0d6c25180111d6a3aec24b803f06ae002c1d98eb5007232bc1bb8ca4807f0be456c40399d6a3aec24b888501f2258c01f803917ee11ac6aa403f97c611ac68b4039910a00dc1ab85cf07420d6c25a81df0aba0ddc0ac816117e1002e07c808d1d76258c14f8eb5002227f401b835b094a128c55885a1096a173c01c803f1ace34740058cac807f188c207893c801703e404680311d6a3aec01b8ab106b612d400885cf00720a7c4b181df068a024402386c71ab62abc66b81930016340a01ccd6f1a4635b4659810303be1b243498aaf1dea336a008c0f91d760a7c4b1808d006e0d5c1ad84b515623ad400883b7077a01fc0f283a1014e00e407e8045007e1d5c3688665195e1a6464b40458ab613c41f2852d1ace36c404b403f9be20e346a940399ade35b46598d570aba00c443040119d763ad407c829f12c6023401b835b094e2ac40328aaf007e295c3c987c70072084c02280cd1966008c0698010808b03e475d829f011a00dc5588eb5008a03f66b586991a41011675d8eb501f20a7c4b181e50ba602340228699192e1cf41bb8d1905f23452022c0f91d760a7c0468eb5195e347c66c873d1f0a357436382f90326253c6a780451a0903e675d803715623ad41ad84a501fa05a400f8127024a174c24b80f902020a640928037030e2abc52b87db04260ba4100822707ca23e207cc0f901ba15c20b4c03706ae0ef4093848881fb3aec01b835b094e3ad40328049024a049c07e82d90ba6125c2b841619d762fec17c8bf302c2011e023869082c3049c04640399d6a2fdc5fc821300723ad45fb8be317b2077c25d8ebb17f6279c13981b50d921a4c7794039899e134c5ee82191cc5002e370894f0546076411d800b007105260468cfb04e2096c647413d8222013c2174021851615dc01085ae823f17bc75884051cb628b207dc17f164e066a079c2bf0b7e02a2077c26f04da02a2068c0d1171a03bc6a080f31bc60192079c0d1006e2e32077c0d11d6a2e3206fc77d0069034602d8b8d003203445f48027190a0de40638d2701e611a42ad818f0ac6350c11383af1e3a32742cf84bf0d4e192c3b88ced0a1634cc0b48aa681a306dc59d408b898e3902043c29d1699020e33c867514010046016808701de020c00840878d661b34751405f9bba3ac4006818d06ae09141aa893b00c6005c25388d107f60ff421080871f3e327c0a4808b00be163c06883e107be20ca068c81307ca26ea02fc0fb00bd022e045881307ca26f2045c3e107be20d2043c01707f610841fe8c9f0292022c04389350b1e0f5c41a83df1029022e00b83fd0aa23d4c0308e7c80d32ec41e28bac801b39c475880d100d200346ee86890dd62ee41c28d8a801b24ec7588ebd01a201a40c680df0d12363c6c5800d1bba2ee2006ccbf03c232fc2608c09005e319c207815d04fa1a446c986cf001a1aac06383ad0115037e06880690d123622068c41f023d02be01882771d9d01a61ab801306aa128c1b9841f094e3af46ee8e7117963ac4344818d01a201a406f80ae80d3005c03481e10aba07545928b3d0fe62d9c1d7839715962dda034c235180e31945db8d8d018e09f40e9856f19c201a41cb8cf681bf1a247588ddd06ae004c1aa84a306e6107c0688423123e005425a8ebd1ce22f2c09e8235180e31945db80c705023cac67b820301bd04f61e18385164a0a145d783c9039503465aa8385197902be0578c0718ca361c5db8d8d018e09f410d40af870a15745928bb517760ebc4db4097959a0c9c232889e811f10f41fd40718726379a02ac1a500aa245c5e6405580e2311c02a816c80e3015475a8b3480ab03446248c17097e0ebc1c28c47018e009c02d808f040630ac53e80691bf62dbc35382df0ade1ab410a81d30eae30846f38e5f1c4e156c00e80550aae0ad4038813c811f03446248c17037631041d78385188e131c0638081003230f4109851f012e1b3c355808f02fa058204bc4bf004e025c6f480c5184202a461984df015d06ee0688c49182e0ebc1c28c47018e009c25f87710bda156c1e280f3187d03461c28c47182e158c263838306f20a946218c3f18421bac26e81d3188a03441d680a909820a041038c2a834b311c1c2816d86ee2cd41248c3e812f12fc04b413d815213041198b35027a0a041d7820d189104f603480a909822cd4063802f034a299c17d81d303c2308462381cf187e0d34021820d1892144c1d781bb1c323a3416086a30d5a162c30f8621027a1d5c36282e31bce150c26a86ef02d9073e55b80f28383070406a825883832d3474e8b2c83631bac70041ad844a01ca0cdc19b0362070441f81ad10f616dc11687b5039e02d443641cf8456066a0e0c1ad10f606c421a887883633e4443f41ad887638740cdc87d003e0f943da419996623a820caccd11a99064e7178f330d2d04c60ec8c868217080c05f40df9aba056c60340599ca600f42bb810b051a11ec328400384f213042b5820908861d843b387170da2000c1f9404f803e00640888cfd1c2604c40278dd301bd006e00d8058831f153c26c417b8f8220dc2dd882e820f1b3424d8dda81ab09c408340218c76082c145863d0aee06c4266831b04a209342948017004216b46d583c10c7218cc78d8dbb073d02e606a80b88013) (ReplayFast.packedGroup 6 0x2fdc1d7809f19e20a040058ba0813f027c10c800b01433c74501409f97ee32bc6b584bf19b2002c5d080c70bfd024e01e80931cf635b2049cba100563e040f18d6b013e3c741cb8d3f042a33c46828b6f04ce2fdc02982f5035a1b1c0498d54813f002c501406588820652012c1050f15008e01b80e704561a2c082822d1f223874246835b024e10ec1d984c7004a28dc2a88aaf013e08b401b8e1d06b6131c0738aaf020a28dc3bb843b0d1612341d9802509463b4c253813707ee12d41de81271d7610c403d8f911d2e08ac10f80650142061c0998f3b05be0ba401181e50f92058c1bb81491a7a3bf467f414986ee0d8403f8f18813f00dc6e98777013e123c15e835b1d7606d40ce41358c1222a2052c14d09961d4c72180a5016a04d421f820d0d1d02962658753014a1c042658e430ea61bac05a820d12c6060a052c1050dd6385c106801f016a052414d80a5030738043d0817f03d6148429686d303061fc43f287ad15921f7c03f8b270a8e0c620c1c17f0a420f9449d8949124e216409c8db10cea0c345938943018e18320b7cf5b0f65052610680b5052e24ec29e8f91057d029605a8753014a08340a440a5814a015413b826119190116498804482d735dc62f84071afd018603083fc82cf13c427a80fc81af035c11e4151898e14120a1c03d01b904fe00f80fe82770aa41a482ee814f029c73841338142061c6e9815282633e4409840778b7204ca018c031159500562f88507002a006403b413382663bbc77540778be213145168ee900ee140209cc1a303421efa098c507002a045208ec787023e04d2048cab316f9005648b8f91098e005433f811d0c6a123200ac5610122005400c860f02cd005626285630cfe047430980148123158c33f86411446005672a8015044e0242007c43b001d04260de80aa8203007c411807b07c2028a07fc231068e084a079c05305a9038e20f8100816b0534082801f00a6132c05a80e3057e0d6c4558e43085213245168c050ec6004c028837301e6081c12340f38ffa280a071c0b50dd617cc1a940b5820a007c0d8838a8163187407940778aca01da055c1f9017d028e051897b003e203c4698f91136602ac1188e1d086210ec05a85b7135902ae00f880f044e1b02051c22904561c0a028c43b1d0501160e38051008902160b28f9e808f014c49b401b8036014c424401b8146230c00d88f11f2203f42db88e9086a055402388cd18f602ac1658c8b115a021447a86b70e2603ac47d8dbd0652002a042cf91008e03f446680a31186007c3ec88e9010a23ec232888301621e12055cf9101fa011c466867902aa028c63d88c3003623c42db88e9086a007c3ec819f0682179c37e88fb0dea021409f88f48147006c4788f9101fa16dc4748435003e1f640cf80a3115a164c02388cd06120b2c78140a3814623ec00d88f11f2203f42db88e9086a011c46685e7061a0aec6458713021e266c0b588f50cc2139c0a881fc81471a0419088cd062e184c00d88f11f2203f42db88e9086a007c3ec819f0286322c77685830261006e7c88047119a10ec088801901fa028c15d82cb1916154c45681d90486173423a8dc9003603fc31b80e28147007c3ec819f008e23340dd88fb11d211942c7830d0566193c21c8f0281130c540fc8ad0808f011c1a58089039222b2044c04704aa03f470188e90b2603b404482bf0152026e0948dd4811323a4023801f0fb2396c0a688d510d6060c47a813b01121ae439184390825011e00f87d9033e0c9418f831311f622b4461804701fa19c404d88e8808f0c9447d83131186182409c832f063e22b400f87d9033e246c449822311e222e44528109008e02ac0b786f2809f007c0e7804f104a283c029801f0f7206846d888211cb6209c41d80a31bc1013e15d82c7003e156c0e8804f0461076621d885a83a3073c2ad88db059e0f744e2404f9262185c371843b009d073e00f81f2839710ec36c8f0c81f30c3407c415786263a520a5c30d0e25038e0ab80e3029504061b6836f095a1c6206ec0dd00a604020ddc43b01b504c632086eb0c85008e0f3802304e604c20dbc5e103b506d625383ee8307014c1d0818308c2210c23388ec830711640c141af917a20e418688b2835309945bf41a584060a7a0cac3a7072102ee05d82b68287050c4cd40478606011a077c0ef118d020e33d80828037004c00d419383520a220c7c2cf0e6505b62188e1c82d708fc158413184ba09d460a4103832a040c0ef813082d301540b481df03b2304a0b4cc1d03a2309a0b0c055194209f46a640238152008c12d81e682b3007c29641039192331207ec0fd0206014c425410382aa056408188d682b308b41f087da8287172c0d74103909623ac09b8e5b1c3a23dc47e843b11e61e6c39a86ff045e08ac46740fd803e23e41f287da81f3163c02b40e79c3a08b402f408f9d623774073800d06aa0d5c2538017011e0912073ceb1031a125a070c4cd01c10336105800a817738fc2e38b18812f05ac4be40918a3a084a03fc1a103461eb203bc5610285019602a895900622f5a02bc675042e18b2023c1391201011678e84e307a500fe25f815880731a3c15f4011876e0e62005c01f001604ac07c803706ae3aec01c8057002100e601b800b025603e41ab8ebb01ce01dc008ce1d0175002e01b835b0946)))) (q (q (ReplayFast.packedGroup 6 0x39c04b40238256008a042c219020a07ac11389231c3a39f421d83e1010a0ecc490422787b607aa10dc439117504d610d8030823b0c1c09a4011802201ca00ac015023908960828550843f04142b3409d820a3c82043c09d010d000e2018002819303240b84107897e395c0838e58843b13dc2f1421b87d6033a10cc1eb07ca249a05dc0bb01a60f6c4eb40bb87ca0f640d440458b560112040c0810175003e029800e82df0f841ef8144803f007c0b74139803e04e204bc01f012d01fe00f807e80bf007c02f417b803e05ea090c01f024103c600f80f0842f007c41d4211803e2b12106c01f1591082600f82fe840f007c6e94201803e0ee200cc0190a6101ce00f807283fb007c7af41f5803e24d20f9c01f0fd507b600f87f483d7007c3f241e7803e1fb20f1c01f0fa9077e00f87c483b3007c3e741d1803e1ea20e7c01f0f99071e00f87fa836b007c3e541b1803e1eaa0d6c01f0fc506ae00f87d08353007c40e41a7803e1fda0cec01f1035065600f88188327007c4004187803e20aa0c2c01f102d060e00f87b882fb007c3e94171803e200a0a6c01f103d052600f8808828b007c3f84143803e204209dc01f105104ce00f87bc8263007c3f3411f803e1eb208dc01f0fb903fe00f87f881eb007c3d940e5803e1efa071c01f0f61038600f87ae81af007c41940d3803e20d2067c01f1009032e00f880a8173007c3dd40ad803e1eda053c01f1059029600f880c8143007c40a409f803e20c2046c01f0fdd010600f87d6807f007c4174031803e201a003c3af03dd00165a78007000a04c45d2803f000a00c4263835902622e94046866504fa0294367403f80622c841d784bf005e001401f808d0cca09f436780ad013e0e9201fceb9000900c60498ba3007600142638131174a0d7425f83bd076e2e7c5cc8623093a1d5c36886651d720232002c005040a0284018802b000a081c5d1855d09762c8401783af00821554501805f072e3e04053803f0d9602b42e78de51732124455383b30c3a2e7c4db8ba5099a1e1c7608919164e114c44c40a1814200c40028227040a02e40658f81072e280a065c20717462c841d7802f0056157425d80a7007e1b1c36580ad0aaa173c3708de51732038c2488aa70766187416f8b9f01ae26dc5d240b980be1552050cb8503c600c40158005040e2e8c2ae84bb00363c841028b21014e00bc1d7803f015a155402f85cf0baa2e641d98ba50c8a13343c38038806308b40158005040e2e8c2ae82250142006a002c005000f024c5d1400596ea00ac2ae851301c2001400381e3017204a40718031011902e601583811739001e01584bb0aba149c3ab86d11e4e1e1c046400580562dd4289855d01c22e9400280d30421001601584bb16ea157407080070a26149c3a68ba5019613445cb86e103c602e42d58d3f16420a845bf80cf000a2b2a065c02b01961554501873b1735001e01584bb0a26149c3a786930eae1b447c08b6504223c9c59584d3011a001c0c984f90b0e1e1c5d240e187420ebc7388b20819f2e9412a80e304ce09f45bf808d019e165c24440d7801613340708ec116fe035c5cd40e38016034c5d2812901c206a404640d384aa002c13e8267011a050c5bf40b99e3a0e5c10a818516e9029e25d82af1df22c82052c08d16420ebc2358b99013e05f45cf409f9642057407a840f02622e92040c77d05ca2b1a035c2c9059603f2021c58f0b6e10d4781404184323e0400d4027804e32ac0058383169d009e0138bd90082245c0154027804e00ac020c00b070a2d3a013ceb10126047c6598eb90102002c5a78cb1004e0ecc2be8cad02fe2b4c32386230053007c3e14027823e32cc65884bd1d720234263800b169e009c0408ca700820d3c0358511195200a4282808b08d2133c63c8b6d034e1afa014c11f1966173c2fb8029192d01066588ca70a222f6402086db0786038c1c7404180822f64653806b004e1c243858705013e034c6478e2f083e0de465240418082010c63c873b1949027e653834f0d2a069c0d5849918f2323c39d8e2f194a10544f983688127041400f80a48057002c00f811b005602946b5402b81263e0404f8b15195e12fc0498f811742046c00d809f1aaa0bc4657802b1b361b1c6db820507b22854678409f8a42027a049c521012604cc04f40938a42046c6578ba10056007c0f18093011a029c5fb80c70172359c0728cf104fe03fa072c01f043208c409d865506ca231205cc4bf0a421da410986ab04321b3c1188dd902761952053c093011a32bc0f184bf174200ac00f820519e203946ec86c71b6a36dc0a280a705e20eac0398d6702aa0bdc05c8d5c814f007c50a8d55014e01ca072c08d195e095432a827d0552033c6b680e50e01024e2908092828b2c546aa8683078a085478e8d4e8127024c657411b995e04146b584bf174200ac0a2811b042605241d08e708237089c0828d6b0ab608145fb80c7023635547cf836a829305140828d6b0ab632bc5d0802b19e2144c565864b012619520a2c1051ad63c845d08caf003e089c115814917ee00ec1028cf1028a0e8417883ab00e6359c0b882f71b5602346ae873d1ad90516289855b00562b2c325825503c63e045df8685028905261138105029202860508f808293020404f41338016280c73883b709d1027e6578d6b097e) (q (ReplayFast.packedGroup 6 0x15e1f2805700ff03e4098405788760f9400681ed0b9e07cc2df8fb11baa047c106808508ca01fc244846d00ae0232077c43f1ba9037679282ed0365036e05a80bf01b9036627b8066801b396c00680da80e703b4039400d8d0212342378ddd03761a24758800d025e39da03ccc1d04ea3312031c4f303e100ee105803b1caa39c41de83b7007639ec06c8e5b0f4201e4011843b0246018c46840799ce20edc03c809481b304ac005812701de0a7c07b83e3039a1c6a04ac6d3004901e673883bd1c01018e031862300f1007606c84f70129004e00e80131f4a093a07dc2bf1a99019e0b3801a802f005c03340f9802e05ba07bc01702b1039e00b813881cb005c08040dd802e04fa00dc0170035025600b80948107005c04140d9802e118a06bc0170231034e00b8af281a3005c2ac40cd802e0502063c0171265031600b85a28177005c79440af802e330a051c0171671027e00b81f4813b005c71c4099802e141a049c01710b1024600b8974811f005c4c2408b802e2752043c017029101f600b814480e7005c0724071802e24fa037c017133d01b600b899c80d3005c06b4065802e034a030c0171291016600b89fa80ab005c4af4043802e265a020c017113900fe00b892e807b005c4d04039802e275a017c0171401009e00b8942804b005c04c4023802e02ea00fc1db05fa06da00bc68b01ce005c0128e1d087612341d98164802f039c74b8e5b0d1605b47c8801f09d62a8c115807b026e387421d848d022a008c75c818907ee022c0a883b302f2181400b802f007a009c05280a70052027c0d08eeb07d63cbc0a7402781ce396c74b802f007a00e42c78026807b061c065803f07d605ea013c0e70742009c082855b00d230041bc8d7102d6337465d81d3136100e60c9819d015a0104671402f81ce3a5c72d802707b600bc021401781ce3e4400f8eb91cb604545518e55002e131c045822b0576136c79d82bc805f010401780390bc600f2020c58f00720102021c989139e276408988e28083163c4c388870b762742017cbbb018e302a00fc68b01ce08ac2468459013a387421d818b0046087c1128137024201ec2a08f9102da3a5c72d8e77003e00bc1ed81350342015404f803f008204ec18682cf008501560d083eb014e03e40c3402f807200bc01ec98307d62602017c2b9020a234407383a1004e156c1968679005e0ab41ca81290df61bf437b8bcb0e461bd401e81ef01da086a01ec5110a1e1b5c0a385b7139100be035802e807327441f589cc805f039c1d0855b059e0ec446e814b11bd007e00f803707b600bc42082cf110d00de09983eb017100be1ed88411112221c2c7821c805b2a2c19f86751141009e738868b077a1232008c027000a07840154007815a0654303870c8007000400180070021005675e855280230004068838104923ad41ba8d2a800f005401680371d6a0044650835707420edc1d98bed1a8e001c0938054800f188c13e8006802300b475a824903fe07ec02580110aba017c1bb816307420ecc66681d502c62f944dc8d28805b3aec01b8eb51a9a0ddc1208d2e802b3aec0938055002a328c69b802d17de22146a480af019900b675a8d4d033209246974015802a390c25382f9005a12340e5865908a100b672184a700ea07ec0248060802b049c02a8015110a37740168c9b080e01ea016c27d0e7a34c42358be680430a6c11f83ee802b3aec093801500f6377200aca0700a9000e0008e171d6a352c12483771a59000600182030001001e20781068007000c58f820b0001000e0498b93169a12fc5b98021171e01cc017800300aa0574036807112d215745ca80151721000e75c8b4d005e024c5c98b730a2601cc5c8855d060a001c204874d03ba09542928db5042a03cc78e81f717162e1c16f835109a229942b4823916322df2000c039172a024c5c9802d171214440108b8f000a18a40398b4d015e09e46fc805500063afc3a68b8b000236dc079806508f900e60498b93005a2e240108b8f000a00e402a80af169900e60498073004200b401c8b93002a2e4425b8b89171e0014314820516e60b84048852a80730f0472980fa805b00140108b8f00e6024c5c9802d00aa00f401c83b7163e3ae45c884b70aba26a43ab86d100b22e540378b7d018a2d3202cc093172600845c780730aba26a43ab86d105062d3201cc021171e024c5c980e71ca62e5432383a90aba3ae45c8402d80722e4400a8917000a2e5413d8093172612f40108647171e057c075862900e62c7c0bf802d10ba03640d28b72807300140108b8f02be024c5c9862900e6157401c83b7163e26a43ab86d1021a2d3201cc0e7033611e44de402180e6024c5c980871d8a00542668b1f172212dc2ae805900aa00b4010800502b601c40b98b73171201f428f83b3073a023c0cd847300710086043802117120ecc0c64021810e13340108b7d00b201547628b1f01262e4c5a6826508d501660438059000a3e444d14059810e133401e8e33171201645be8ec5163e024c5c98b4d04be11aa043c885014600f40438b4d01262e4c58f846b1f662e22043c25501ba021a051c885163e01545ca807301262e4c5a681c108d62e241d982f71716101c051407381262e4c1d583a301ee2e3c5c48ec505ee01cc1008b95171605540ba8055000a18943838b4c812f) (ReplayFast.packedGroup 6 0x4c00d88690796022428181f901d2009c014830d13f227b44b089ff0586121a014c895111e217c243889a804f007418680c680370014012800701fa0264015800906c6295a00bc06907b224c40ce4013800e00140128203001f02dc030400982ce01a41ed893101150016029800d001200740e4800501a6005c058400580a60024063800d003a0724013830f000e03f40b3806900ba03ac00780131c06049400240098012026c004800f000e03f404c8e030392088c00d86bd18ed006e701805700a607241898027115e037c56e401380a60034034802f0082015407281c9062611940cf80270b120242007c0531d2a072408782d304460c4c0404009801a026400482d30392009c15f807902c100266ea805f03921a34246800d1baa0afc013868d000e03f4029809908da027c022803b19221a5c00486ed00260de40fd894a801309240e18b4701ba036a003c053001a026403880070012006c0e4853b004e0b3405180e5015e0afc6c88d4d025604a45e380a900ba01ca004c0070012003c111853b00a60034014802d07ca06c2016c0530392009c33b80710a8e0f9405c84371d4a06fc071815701c1003e1f28009000e01c400680990392088c01382cd001e06b4016853b014d00b601382cd0cee003421b81bf01fe380474a82d31c1207f46a6400f800e07240138071001a0264187859100560d1c07d4009800e01c4006809900120f9408d81c90446009c0ef830f0a8e00ac18980f1036a045c75281e28013014c004400780a60264012800f006200cc003800987ca0742003c033013200940078031000201c4029800d059e001c015802d0df61b5401c83d9037a042c1f280ac800f00041678025006219e4196807100a6003401b830b004e0f9410480890a06038409985b90c0e001c0c0803d0bbe00243b585450dca02b40848df4807b163c10b40078b7200041678679065a269c7b98077037a1bdc31386250156051c2a28006806f014c006802987ca00a2019c099004a003c01880010cf201c4029800d034200cc1868037059e269c0de83d907ca082405581a8806f00041848027061a014c006811b107a0f740fc808915b6238a019c00103420264012800f006219e4038802b06861bec36a8037037a00e41f286f90eb200040388053001a026408d803d058a00cc0da811d02f900f6006811b0df61dbc038887302f900e61678482806f00040d0867906861bec3b7807107b2003408583e5035206ac1678873030900c6000867900e2014c006801b01ce0b3c19889a70df606f43b7803707b600f40188038807b0004055810b018a00aa01bc2cf001a00c4032400f800219e40388053001a003c00d80e700ba0b3c19880650df61dbc018c87301c9003e012809900620f941c18001006e016c038800d007a10ec03d8489001e008c1d986d2807b000401b8053001a01ec1bc83d9007a029c0f180b90b1e2bba01ec2bb000201c42f2862b041a08243b982d103f21ca456d8e6f034d00de02d8053001a3af4028838307be02840ec819b02860c340d085b7031d00c602d809907ca00c2019c00100d6009c0448315035e00aa018ce73000200940388053001a00c4167803d0d620e5417d820d041207e42818033048e0ff40c180371a7900f6739800d0df61dbc31580a710e60532018ce73004a01c4029800d042200ac1ec820315ae06aa010c02b0022019a000c07f001a00f4000805b00a613d402e80a502e203d42328f910132032c21c858f001e033c2ce87730eda1ca437a8759007e047401881c700860084013804d059a03b403181290161010e21c867d0043140c012400f8b1e10ec088867d05263642000c0010912008404c803d001e03441ef809700022ef402180c90872027a010c0011f1d003e0008f8f000201fc04c80d103f609240ff80490096390c75d80b3094e26640dc8853198236446c281250e7a31a2001c00f025a01f2000c03d00fe0004093812b087e10ec00180d10132014c03a82071bba390c75d81fb03fe013c25380790092012c0b481030372009c0108153080e103c2368d8680870ecc04a4001808610c401e800d00fe13d4036800108da11dc1ec83e5014a064c0b88031087e10ec33986070132032c0678085145e163c2db854102ed00065e080bb01ae075c000406d807a010c03683d907ca064c6d8803108b605c2036c03d001a0f940524043807a0f7c04b403d807a01b404383e107b6025c6d8808e807b03947c8800d007a116c220808700fe017403780d10ce2163c21c808d0086027474f85b70181023604c843b177a364403a8575041d021633980cf0062032c07a85b7086a0214279858f157502161f584350e4a1cac20c844506be0e241e6407f839e0f9400d407d887604442178dfd1e0e171423681c480f3035403c40718b9e0362030c931013d015e14a800d01de0afa026c00d087e0afa01ac04d006900fe2db84350835009e03e80851c0211646ea843101de003402b806101ca16fc07c803f08ee11b404980270a76181c03880c307d6064203ec057003601f47c88a9480fb3e4403e81a3067a079404c80cd1dd6014c37d86d500ba07a40de802501ee003408580ab017a00aa03ec07d00af0c0433b83e5001a07b402b81e700fe03dc2788db1011a07cc21b85b70b9e16fc22d83eb01823a7a03fc3e500fd))) (q (ReplayFast.packedGroup 3 0xd4110807c80030014001853b004a01d402d843b000e014c00682030002011c2a940018002020c17d80fd152a0cfc37d86d506560bcc16e83e900120aa4055809e801303f43298619037a07a40b3801d018e16ec02c40038006002c002800700a6003429d83ca80070014001843b000e014c0068727004a0004005886903f2091c10980b5002a006409e84e500f90016002800d00a6001c0048025000221a40fc800e8013001c07e80990012004c0084009801a0014000808300360aec19f86fb0daa009400380fd00b6002c10180b70012005c0f483db037a042c1f2808a803700140008025000e03f4029800d0132) (q (ReplayFast.packedGroup 2 0x1400080511d7a01f473980b5022210ec00380fd00a6003404c802500060a4c16880210b56186c00f8b5d015618940114003800a00040288e730876000a004c00500020144739843b0a760a3c001c0f305e5000600281110876001c001853b004a0004101800905a2172405f809e801310ec2a98ebd032e) (ReplayFast.packedGroup 0 0x3e44002853b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21378 : (runProg 6 (evenMask 217) (s21378,get4 s21378 0) p21378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h76 h82 h84 h86 h88 h98 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s21378 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4851,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1075,Z5872,Z1075,Z1075⟩,⟨Z2140,Z7008,Z2140,Z2140⟩,Z3122⟩,⟨⟨Z247,(R Z5165 u106 106),Z247,Z247⟩,⟨Z1311,(R Z6174 u82 82),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7184 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R Z510 u106 106),Z5429,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1504,Z6679,Z1504,Z1504⟩,⟨(R Z2695 u84 84),Z7577,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3620⟩,⟨⟨(R u15 Z727 15),Z5726,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z6815,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u113 Z2958 113),Z7805,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4884 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,Z5998,Z1181,Z1181⟩,⟨Z2219,Z7056,Z2219,Z2219⟩,Z3188⟩,⟨⟨Z288,Z5192,Z288,Z288⟩,⟨Z1341,Z6234,Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z7235 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨(R u76 Z600 76),Z5533,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1539,Z6720,Z1539,Z1539⟩,⟨Z2753,Z7641,Z2753,Z2753⟩,Z3706⟩,⟨⟨(R u15 Z761 15),Z5751,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1924,Z6836,Z1924,Z1924⟩,Z2992,(R Z4593 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5065 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1264,(R Z6034 u82 82),Z1264,Z1264⟩,⟨Z2295,Z7110,Z2295,Z2295⟩,Z3225⟩,⟨⟨Z349,(R (R Z5251 u84 84) u106 106),Z349,Z349⟩,⟨Z1398,Z6447,Z1398,Z1398⟩,⟨(R u49 Z2550 49),(R Z7284 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3464⟩,⟨⟨(R u79 Z645 79),Z5575,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z6745,Z1629,Z1629⟩,⟨Z2806,Z7679,Z2806,Z2806⟩,Z3765⟩,⟨⟨Z924,(R Z5818 u106 106),Z924,Z924⟩,⟨(R Z1974 u104 104),Z6878,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 Z3050 127),Z4766⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5125,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1294,(R Z6102 u82 82),Z1294,Z1294⟩,⟨Z2365,Z7144,Z2365,Z2365⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z446 65),(R Z5290 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z6598,Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z7385,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨Z691,Z5652,Z691,Z691⟩,⟨(R u36 Z1770 36),Z6764,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u88 Z2892 88),Z7723,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3842⟩,⟨⟨Z986,(R Z5842 u106 106),Z986,Z986⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6970,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,Z3094,(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4856,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1111 86),Z5954,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2148,Z7025,Z2148,Z2148⟩,(R u63 Z3128 63)⟩,⟨⟨Z262,Z5171,Z262,Z262⟩,⟨Z1320,(R Z6198 u82 82),Z1320,Z1320⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R Z7190 u82 82),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z531 15),(R Z5488 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1512,Z6691,Z1512,Z1512⟩,⟨(R (R Z2699 u84 84) u100 100),Z7604,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3663⟩,⟨⟨(R u15 Z734 15),Z5731,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,Z6821,Z1871,Z1871⟩,⟨Z2971,Z7838,Z2971,Z2971⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4889,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z6011,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2230,Z7067,Z2230,Z2230⟩,Z3197⟩,⟨⟨Z295,(R Z5224 u84 84),Z295,Z295⟩,⟨Z1369,Z6262,Z1369,Z1369⟩,⟨(R u113 Z2529 113),(R Z7242 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3376⟩,⟨⟨(R u76 Z607 76),Z5540,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u86 Z1544 86),Z6728,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2777 u22 22),Z7656,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5794,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,Z6852,Z1934,Z1934⟩,(R Z3012 u106 106),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5070 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1273,Z6066,Z1273,Z1273⟩,⟨Z2319,Z7116,Z2319,Z2319⟩,Z3229⟩,⟨⟨(R Z374 u24 24),(R Z5260 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1405,Z6482,Z1405,Z1405⟩,⟨(R u113 Z2572 113),Z7331,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3489⟩,⟨⟨(R u79 Z656 79),Z5585,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),(R Z6749 u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2821 63),Z7684,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3774⟩,⟨⟨(R Z965 u84 84),Z5823,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2015,Z6883,Z2015,Z2015⟩,(R u127 Z3061 127),(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5136,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1298,Z6122,Z1298,Z1298⟩,⟨(R Z2369 u48 48),Z7164,(R Z2369 u48 48),(R Z2369 u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5295 u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,Z6618,Z1479,Z1479⟩,⟨(R u113 Z2636 113),Z7396,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3577⟩,⟨⟨Z702,Z5661,Z702,Z702⟩,⟨Z1791,Z6774,Z1791,Z1791⟩,⟨Z2912,Z7729,Z2912,Z2912⟩,Z3854⟩,⟨⟨(R Z995 u24 24),(R Z5850 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2083,Z6977,Z2083,Z2083⟩,Z3099,Z4818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4870,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1122 86),(R Z5962 u82 82),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2157 u34 34),Z7035,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z272 u22 22),(R Z5177 u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1327,(R Z6210 u82 82),Z1327,Z1327⟩,⟨(R u49 Z2510 49),(R Z7218 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5509,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1527,Z6703,Z1527,Z1527⟩,⟨(R u49 Z2706 49),Z7631,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3670⟩,⟨⟨(R u79 Z747 79),(R Z5736 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,Z6826,Z1896,Z1896⟩,⟨Z2978,Z7847,Z2978,Z2978⟩,Z3979⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4897,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6018,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2242,Z7081,Z2242,Z2242⟩,Z3209⟩,⟨⟨(R u79 Z331 79),(R Z5234 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,Z6282,Z1388,Z1388⟩,⟨(R u113 Z2534 113),(R Z7246 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3412⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5557,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6733,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u86 Z2789 86),Z7661,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5799 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,Z6862,Z1944,Z1944⟩,(R Z3017 u106 106),Z4756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5095 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1286,Z6079,Z1286,Z1286⟩,⟨(R Z2342 u111 111),Z7122,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3239 63)⟩,⟨⟨Z406,(R Z5267 u84 84),Z406,Z406⟩,⟨(R u76 Z1423 76),Z6519,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2597 49),Z7339,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3496⟩,⟨⟨(R u79 Z660 79),Z5626,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6755 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2841 127),Z7703,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3813⟩,⟨⟨Z972,Z5830,Z972,Z972⟩,⟨(R (R Z2027 u104 104) u111 111),Z6898,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3080,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5141 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1302,Z6151,Z1302,Z1302⟩,⟨(R u112 Z2378 112),Z7171,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z481 u12 12),(R Z5300 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1494,Z6627,Z1494,Z1494⟩,⟨(R u36 Z2664 36),Z7441,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3593⟩,⟨⟨Z715,Z5693,Z715,Z715⟩,⟨(R (R Z1814 u97 97) u100 100),Z6778,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2940 113),Z7775,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩,⟨⟨Z1038,Z5855,Z1038,Z1038⟩,⟨Z2107,Z6983,Z2107,Z2107⟩,Z3112,Z4823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1156 88),Z5978,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2210,(R Z7042 u82 82),Z2210,Z2210⟩,(R u127 Z3166 127)⟩,⟨⟨(R u86 Z281 86),Z5184,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1336 u82 82),(R Z6222 u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u49 Z2517 49),(R Z7229 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3324⟩,⟨⟨(R u76 Z593 76),Z5520,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u86 Z1534 86),Z6713,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2738 113),Z7637,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3699⟩,⟨⟨(R u79 Z752 79),Z5741,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u97 97),Z6831,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2988,Z4414⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5060 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1242,Z6025,Z1242,Z1242⟩,⟨(R u36 Z2256 36),Z7104,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3216⟩,⟨⟨(R u79 Z341 79),(R Z5244 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z6438,Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R Z7262 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3454⟩,⟨⟨(R u15 Z621 15),(R Z5569 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6739,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2797 86),Z7673,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3746⟩,⟨⟨Z888,Z5806,Z888,Z888⟩,⟨Z1959,Z6872,Z1959,Z1959⟩,(R u63 Z3025 63),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5112,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1290,Z6094,Z1290,Z1290⟩,⟨Z2348,Z7126,Z2348,Z2348⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z434 65),(R Z5284 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1436 76),Z6583,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2621 113),Z7350,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3524⟩,⟨⟨Z682,Z5638,Z682,Z682⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z6760 u82 82),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨Z2855,Z7718,Z2855,Z2855⟩,Z3823⟩,⟨⟨Z979,Z5837,Z979,Z979⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6906 u82 82),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,Z3089,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5158 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1306,Z6163,Z1306,Z1306⟩,⟨(R u112 Z2390 112),(R Z7177 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z488 76),(R Z5310 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1499,Z6663,Z1499,Z1499⟩,⟨Z2669,Z7487,Z2669,Z2669⟩,Z3615⟩,⟨⟨(R Z719 u80 80),Z5707,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6790,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2952 113),Z7791,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩,⟨⟨(R u86 Z1051 86),Z5862,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6990,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3118,Z4837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4852 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5903,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2142,Z7013,Z2142,Z2142⟩,Z3123⟩,⟨⟨Z249,Z5166,Z249,Z249⟩,⟨Z1315,(R Z6182 u82 82),Z1315,Z1315⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7185 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨Z512,(R Z5457 u106 106),Z512,Z512⟩,⟨Z1506,Z6683,Z1506,Z1506⟩,⟨(R (R Z2696 u84 84) u100 100),Z7584,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3642⟩,⟨⟨(R u15 Z730 15),Z5727,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6817,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2965,Z7815,Z2965,Z2965⟩,Z3878⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4886 u106 106),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5999,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2223,Z7057,Z2223,Z2223⟩,Z3194⟩,⟨⟨(R u86 Z289 86),(R (R Z5215 u84 84) u106 106),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1343,Z6242,Z1343,Z1343⟩,⟨(R u113 Z2525 113),(R Z7237 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3372⟩,⟨⟨(R u76 Z601 76),Z5534,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u86 Z1540 86),Z6722,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2767,Z7642,Z2767,Z2767⟩,Z3710⟩,⟨⟨(R u15 Z766 15),Z5752,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1927 40),Z6837,(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z3002,(R Z4649 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5066 u84 84) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1265,Z6038,Z1265,Z1265⟩,⟨Z2300,Z7113,Z2300,Z2300⟩,Z3226⟩,⟨⟨Z353,(R Z5255 u84 84),Z353,Z353⟩,⟨Z1399,Z6470,Z1399,Z1399⟩,⟨(R u113 Z2568 113),(R Z7290 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),Z5578,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z6746,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2811 63),Z7680,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3769⟩,⟨⟨Z936,(R Z5820 u106 106),Z936,Z936⟩,⟨Z1977,Z6880,Z1977,Z1977⟩,(R u127 Z3051 127),Z4767⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5127,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1295,(R Z6103 u82 82),Z1295,Z1295⟩,⟨Z2366,Z7149,Z2366,Z2366⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z447 65),(R Z5291 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z6599,Z1470,Z1470⟩,⟨(R u113 Z2633 113),Z7389,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3563⟩,⟨⟨Z693,Z5655,Z693,Z693⟩,⟨(R u36 Z1773 36),Z6767,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u88 Z2898 88),Z7724,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3847⟩,⟨⟨Z990,(R Z5844 u106 106),Z990,Z990⟩,⟨(R u40 Z2046 40),Z6971,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z3095,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4857,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5955,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2149,Z7026,Z2149,Z2149⟩,(R u63 Z3140 63)⟩,⟨⟨Z269,(R Z5172 u106 106),Z269,Z269⟩,⟨Z1321,(R Z6199 u82 82),Z1321,Z1321⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z7199 u82 82),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5491 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1513,Z6695,Z1513,Z1513⟩,⟨Z2700,Z7611,Z2700,Z2700⟩,Z3665⟩,⟨⟨(R u15 Z737 15),(R Z5732 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1892,Z6823,Z1892,Z1892⟩,⟨Z2972,Z7840,Z2972,Z2972⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4892,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z6014,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2237 u111 111),Z7070,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3199⟩,⟨⟨(R u15 Z308 15),(R Z5229 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,Z6270,Z1375,Z1375⟩,⟨(R u113 Z2530 113),(R Z7243 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u76 Z611 76),Z5541,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1549,Z6730,Z1549,Z1549⟩,⟨(R Z2778 u22 22),Z7657,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5795,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1938 40),Z6854,(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R Z3014 u106 106),Z4753⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5071 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1282,Z6067,Z1282,Z1282⟩,⟨Z2326,Z7117,Z2326,Z2326⟩,(R u63 Z3233 63)⟩,⟨⟨(R u88 Z385 88),(R (R Z5261 u84 84) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1407,Z6483,Z1407,Z1407⟩,⟨(R u113 (R u98 Z2573 98) 113),Z7332,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3491⟩,⟨⟨(R u79 Z657 79),Z5586,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u80 80),(R Z6751 u82 82),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u63 Z2824 63),Z7685,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3794⟩,⟨⟨(R Z966 u84 84),Z5825,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2016,(R Z6884 u82 82),Z2016,Z2016⟩,(R u127 Z3062 127),(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5137,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1299,Z6135,Z1299,Z1299⟩,⟨(R Z2370 u48 48),Z7166,(R Z2370 u48 48),(R Z2370 u48 48)⟩,(R u127 Z3261 127)⟩,⟨⟨Z459,(R (R Z5296 u84 84) u106 106),Z459,Z459⟩,⟨Z1490,Z6619,Z1490,Z1490⟩,⟨Z2647,Z7422,Z2647,Z2647⟩,Z3578⟩,⟨⟨Z703,Z5662,Z703,Z703⟩,⟨Z1808,Z6775,Z1808,Z1808⟩,⟨(R u49 Z2920 49),Z7730,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩,⟨⟨(R Z996 u24 24),(R Z5851 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2084,Z6978,Z2084,Z2084⟩,Z3106,(R Z4819 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5963 u82 82),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2162 u34 34),(R Z7037 u82 82),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z273 u22 22),Z5178,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1330,(R Z6211 u82 82),Z1330,Z1330⟩,⟨(R u49 Z2511 49),(R Z7224 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨(R u79 Z550 79),Z5510,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1528 86),Z6706,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2707 49),Z7632,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3690⟩,⟨⟨(R u79 Z748 79),(R Z5737 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,Z6827,Z1899,Z1899⟩,⟨Z2981,Z7852,Z2981,Z2981⟩,(R Z4199 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4901,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,Z6019,Z1235,Z1235⟩,⟨(R u36 Z2244 36),Z7095,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3210⟩,⟨⟨(R u79 Z334 79),(R Z5236 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,Z6286,Z1389,Z1389⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z7247 u82 82),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3417⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5563,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6735,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u86 Z2792 86),Z7662,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3739⟩,⟨⟨(R Z885 u22 22),(R Z5800 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u98 Z1955 98),Z6869,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3018,Z4757⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5102,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,Z6087,Z1287,Z1287⟩,⟨(R Z2344 u111 111),Z7123,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5278 u84 84) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1426 76),Z6523,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2598 49),Z7340,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨Z669,Z5631,Z669,Z669⟩,⟨(R u98 Z1757 98),(R Z6756 u82 82),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u127 Z2846 127),Z7708,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3814⟩,⟨⟨Z973,Z5831,Z973,Z973⟩,⟨(R (R Z2028 u104 104) u111 111),Z6900,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3085,(R (R Z4777 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5145,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1303,Z6158,Z1303,Z1303⟩,⟨Z2384,Z7172,Z2384,Z2384⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z483 u12 12),(R Z5301 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1495,Z6655,Z1495,Z1495⟩,⟨Z2665,Z7456,Z2665,Z2665⟩,Z3595⟩,⟨⟨Z716,Z5697,Z716,Z716⟩,⟨(R (R Z1815 u97 97) u100 100),Z6781,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2943 113),Z7782,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩,⟨⟨(R Z1045 u22 22),Z5856,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2108,Z6986,Z2108,Z2108⟩,Z3113,Z4824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1161 88),Z5979,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2212,(R Z7044 u82 82),Z2212,Z2212⟩,Z3175⟩,⟨⟨Z284,Z5185,Z284,Z284⟩,⟨(R Z1338 u82 82),(R Z6223 u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2518 49),(R Z7232 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3325⟩,⟨⟨(R u76 Z594 76),Z5521,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1535 86),(R Z6714 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2743 113),Z7638,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩,⟨⟨(R u79 Z754 79),Z5742,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u97 97),Z6833,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2989,Z4415⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5061 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1259,Z6026,Z1259,Z1259⟩,⟨(R u112 (R u76 Z2275 76) 112),Z7106,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3221⟩,⟨⟨(R u79 Z343 79),(R Z5245 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z6439,Z1394,Z1394⟩,⟨(R u49 Z2545 49),(R Z7264 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3456⟩,⟨⟨(R u15 Z622 15),(R Z5570 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6740,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2798 86),Z7674,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3747⟩,⟨⟨(R Z889 u22 22),Z5814,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u98 Z1967 98),Z6873,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u63 Z3037 63),Z4762⟩⟩,⟨⟨⟨Z141,Z5113,Z141,Z141⟩,⟨Z1291,Z6095,Z1291,Z1291⟩,⟨Z2354,Z7127,Z2354,Z2354⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5285 u84 84) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1439 76),Z6587,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2622 113),Z7352,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3525⟩,⟨⟨Z688,Z5641,Z688,Z688⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R Z6761 u82 82),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106)⟩,⟨Z2859,Z7719,Z2859,Z2859⟩,Z3828⟩,⟨⟨Z980,(R Z5838 u106 106),Z980,Z980⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z6914 u82 82),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,Z3091,(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5159,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,Z6166,Z1307,Z1307⟩,⟨Z2394,(R Z7179 u82 82),Z2394,Z2394⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z496 76),(R Z5311 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1500,Z6667,Z1500,Z1500⟩,⟨Z2678,Z7567,Z2678,Z2678⟩,Z3616⟩,⟨⟨(R Z720 u80 80),(R Z5718 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u36 Z1826 36),Z6792,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2953 113),Z7794,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩,⟨⟨(R u86 Z1057 86),Z5866,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6991,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3119,Z4838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4853,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5907,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2143,Z7015,Z2143,Z2143⟩,Z3124⟩,⟨⟨Z256,Z5169,Z256,Z256⟩,⟨Z1317,(R Z6186 u82 82),Z1317,Z1317⟩,⟨(R u112 Z2492 112),(R Z7186 u82 82),(R u112 Z2492 112),(R u112 Z2492 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z525 15),Z5486,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1507,Z6687,Z1507,Z1507⟩,⟨(R (R Z2697 u84 84) u100 100),Z7585,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3644⟩,⟨⟨(R u15 Z731 15),Z5729,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6818,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2966,Z7834,Z2966,Z2966⟩,Z3879⟩⟩,⟨⟨⟨Z35,(R Z4887 u106 106),Z35,Z35⟩,⟨(R u88 (R u86 Z1211 86) 88),Z6006,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2224,Z7063,Z2224,Z2224⟩,Z3195⟩,⟨⟨(R u86 Z290 86),(R Z5219 u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1364,Z6246,Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R Z7239 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3373⟩,⟨⟨(R u76 Z605 76),Z5536,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u86 Z1541 86),Z6725,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2774,Z7654,Z2774,Z2774⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5789 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1928 40),Z6838,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3006,(R Z4661 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5067 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1267,Z6042,Z1267,Z1267⟩,⟨Z2317,Z7114,Z2317,Z2317⟩,Z3227⟩,⟨⟨(R u40 Z357 40),(R Z5256 u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1401,Z6471,Z1401,Z1401⟩,⟨(R u113 Z2569 113),(R Z7291 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3467⟩,⟨⟨(R u79 Z647 79),Z5579,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z6747,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2814 63),Z7681,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3771⟩,⟨⟨Z941,(R Z5821 u106 106),Z941,Z941⟩,⟨(R u40 Z1978 40),Z6881,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3056 127),(R Z4769 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5131 u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1296,Z6106,Z1296,Z1296⟩,⟨Z2367,Z7160,Z2367,Z2367⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5292 u84 84) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z6607,Z1471,Z1471⟩,⟨(R u113 Z2634 113),Z7391,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨Z694,(R Z5656 u106 106),Z694,Z694⟩,⟨(R u36 Z1774 36),Z6768,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u88 Z2903 88),Z7726,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3848⟩,⟨⟨(R Z991 u24 24),(R Z5845 u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6973,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,Z3096,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5958,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2152,Z7031,Z2152,Z2152⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z270 u22 22),(R Z5175 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1324,(R Z6202 u82 82),Z1324,Z1324⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R Z7215 u82 82),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5492 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1516,Z6699,Z1516,Z1516⟩,⟨(R u49 Z2701 49),Z7626,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3666⟩,⟨⟨(R u15 Z739 15),(R Z5733 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1893,Z6824,Z1893,Z1893⟩,⟨Z2976,Z7841,Z2976,Z2976⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4893,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z6015,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2238 u111 111),Z7071,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3200⟩,⟨⟨(R u15 Z317 15),(R Z5232 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1376,Z6274,Z1376,Z1376⟩,⟨(R u113 Z2531 113),(R Z7244 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5552 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2779 u22 22),Z7658,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5796 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1939 40),Z6855,(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R Z3015 u106 106),Z4754⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5072 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1283,Z6070,Z1283,Z1283⟩,⟨Z2328,Z7119,Z2328,Z2328⟩,(R u63 Z3235 63)⟩,⟨⟨(R u88 Z391 88),(R Z5265 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1409,Z6487,Z1409,Z1409⟩,⟨(R u113 (R u98 Z2575 98) 113),Z7334,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3493⟩,⟨⟨(R u79 Z658 79),(R Z5601 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6752 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),Z7686,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3810⟩,⟨⟨(R Z967 u84 84),Z5826,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6889,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 Z3063 127),(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5139,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1300,Z6139,Z1300,Z1300⟩,⟨(R u112 Z2376 112),Z7169,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z478,(R (R Z5297 u84 84) u106 106),Z478,Z478⟩,⟨Z1491,Z6622,Z1491,Z1491⟩,⟨(R u36 Z2657 36),Z7429,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3589⟩,⟨⟨Z704,Z5686,Z704,Z704⟩,⟨(R (R Z1812 u97 97) u100 100),Z6776,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2921 49),Z7731,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3859⟩,⟨⟨Z1023,(R Z5852 u106 106),Z1023,Z1023⟩,⟨Z2104,Z6979,Z2104,Z2104⟩,Z3108,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5966,Z1129,Z1129⟩,⟨Z2189,(R Z7040 u82 82),Z2189,Z2189⟩,(R u127 Z3163 127)⟩,⟨⟨Z275,Z5181,Z275,Z275⟩,⟨Z1333,(R Z6215 u82 82),Z1333,Z1333⟩,⟨(R u49 Z2514 49),(R Z7226 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3321⟩,⟨⟨(R u79 Z555 79),Z5515,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1531 86),Z6707,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2719 49),Z7634,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3692⟩,⟨⟨(R u79 Z749 79),Z5738,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,Z6828,Z1900,Z1900⟩,Z2984,(R (R Z4225 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4902,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,Z6022,Z1236,Z1236⟩,⟨Z2245,Z7096,Z2245,Z2245⟩,Z3213⟩,⟨⟨(R u79 Z335 79),(R Z5239 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,Z6290,Z1390,Z1390⟩,⟨Z2541,(R Z7259 u82 82),Z2541,Z2541⟩,Z3418⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5564,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6736,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2793,Z7664,Z2793,Z2793⟩,Z3741⟩,⟨⟨(R Z886 u22 22),Z5802,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u98 Z1956 98),Z6870,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u63 Z3023 63),Z4759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5103,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1288,Z6090,Z1288,Z1288⟩,⟨(R Z2345 u111 111),Z7124,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u1 Z415 1),(R Z5282 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1430 76),Z6570,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2608 49),Z7342,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3510⟩,⟨⟨Z671,(R Z5635 u106 106),Z671,Z671⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106),(R Z6758 u82 82),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106)⟩,⟨(R u127 Z2849 127),Z7709,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3816⟩,⟨⟨Z974,Z5835,Z974,Z974⟩,⟨(R Z2029 u111 111),(R Z6901 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3086,(R Z4778 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5146,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z6159,Z1304,Z1304⟩,⟨(R u112 Z2388 112),(R Z7173 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u63 Z3268 63)⟩,⟨⟨Z484,(R Z5304 u84 84),Z484,Z484⟩,⟨Z1496,Z6659,Z1496,Z1496⟩,⟨(R u36 Z2666 36),Z7458,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3613⟩,⟨⟨Z717,Z5705,Z717,Z717⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6782,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u113 Z2946 113),Z7784,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3864⟩,⟨⟨(R Z1046 u22 22),Z5860,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2109,Z6988,Z2109,Z2109⟩,Z3115,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1162 88),Z5986,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2214,(R Z7050 u82 82),Z2214,Z2214⟩,Z3177⟩,⟨⟨(R u86 Z285 86),Z5190,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1339 u82 82),(R Z6226 u82 82),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u49 Z2521 49),(R Z7233 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3326⟩,⟨⟨(R u76 Z595 76),Z5530,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1536,Z6715,Z1536,Z1536⟩,⟨(R u113 Z2744 113),Z7639,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z5744,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1922 u97 97),Z6834,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2990,(R Z4525 u106 106)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5062 u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1260,Z6027,Z1260,Z1260⟩,⟨(R u76 Z2278 76),Z7107,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3222⟩,⟨⟨(R u79 Z344 79),(R Z5246 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,Z6445,Z1395,Z1395⟩,⟨(R u49 Z2546 49),(R Z7280 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨(R u15 Z630 15),(R Z5571 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,Z6742,Z1606,Z1606⟩,⟨(R u86 Z2799 86),Z7675,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3756⟩,⟨⟨Z917,Z5815,Z917,Z917⟩,⟨(R u98 Z1968 98),Z6875,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u127 Z3045 127),Z4763⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5114,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1292,Z6098,Z1292,Z1292⟩,⟨Z2355,Z7142,Z2355,Z2355⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z440 65),(R Z5286 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1442 u84 84),Z6591,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2623 113),Z7369,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3536⟩,⟨⟨Z689,Z5642,Z689,Z689⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z6762 u82 82),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u40 Z2871 40),Z7720,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3830⟩,⟨⟨Z984,(R Z5840 u106 106),Z984,Z984⟩,⟨(R u40 Z2040 40),Z6921,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3092,(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5162,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,Z6167,Z1308,Z1308⟩,⟨(R Z2399 u106 106),(R Z7182 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 Z497 76),(R Z5312 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1501,Z6671,Z1501,Z1501⟩,⟨Z2684,Z7573,Z2684,Z2684⟩,Z3618⟩,⟨⟨(R Z721 u80 80),Z5722,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u36 Z1827 36),Z6806,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2955 113),Z7795,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩,⟨⟨(R u86 Z1058 86),Z5867,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7004,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3120,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5911,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2146,Z7024,Z2146,Z2146⟩,(R u63 Z3127 63)⟩,⟨⟨Z258,Z5170,Z258,Z258⟩,⟨Z1318,(R Z6190 u82 82),Z1318,Z1318⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z7187 u82 82),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u15 Z530 15),Z5487,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1510,Z6690,Z1510,Z1510⟩,⟨(R (R Z2698 u84 84) u100 100),Z7587,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3661⟩,⟨⟨(R u15 Z732 15),Z5730,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1838 36),Z6820,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2969,Z7837,Z2969,Z2969⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4888 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z6007,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2229,Z7065,Z2229,Z2229⟩,Z3196⟩,⟨⟨(R u86 Z293 86),(R Z5222 u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1366,Z6250,Z1366,Z1366⟩,⟨(R u113 Z2527 113),(R Z7240 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨(R u76 Z606 76),Z5539,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u86 Z1543 86),Z6727,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2776 u22 22),Z7655,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5790,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,Z6850,Z1932,Z1932⟩,Z3009,(R Z4665 u106 106)⟩⟩,⟨⟨⟨Z113,(R Z5068 u84 84),Z113,Z113⟩,⟨Z1268,Z6050,Z1268,Z1268⟩,⟨Z2318,Z7115,Z2318,Z2318⟩,Z3228⟩,⟨⟨(R u40 Z366 40),(R Z5257 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1403,Z6474,Z1403,Z1403⟩,⟨(R u113 (R u98 Z2570 98) 113),Z7304,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,Z3488⟩,⟨⟨(R u79 Z648 79),Z5584,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1643 88),(R Z6748 u82 82),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 Z2815 63),Z7682,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R Z964 u84 84),(R Z5822 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1980 40),Z6882,(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u127 Z3057 127),(R Z4770 u84 84)⟩⟩,⟨⟨⟨Z194,Z5135,Z194,Z194⟩,⟨Z1297,Z6121,Z1297,Z1297⟩,⟨Z2368,Z7161,Z2368,Z2368⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5293 u84 84) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,Z6611,Z1478,Z1478⟩,⟨(R u113 Z2635 113),Z7395,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨Z695,Z5660,Z695,Z695⟩,⟨Z1785,Z6773,Z1785,Z1785⟩,⟨(R Z2906 u104 104),Z7727,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3849⟩,⟨⟨(R Z993 u24 24),(R Z5846 u106 106),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6976,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,Z3097,Z4817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4869 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5959,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2155,Z7034,Z2155,Z2155⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z271 u22 22),(R Z5176 u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1326,(R Z6203 u82 82),Z1326,Z1326⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R Z7216 u82 82),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5493 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1519,Z6702,Z1519,Z1519⟩,⟨(R u49 Z2705 49),Z7629,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3668⟩,⟨⟨(R u15 Z741 15),(R Z5735 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,Z6825,Z1894,Z1894⟩,⟨Z2977,Z7842,Z2977,Z2977⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4896,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1228 88),Z6017,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2240 u111 111),Z7079,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3201⟩,⟨⟨(R u79 Z328 79),(R Z5233 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,Z6278,Z1381,Z1381⟩,⟨(R u113 Z2533 113),(R Z7245 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3395⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5556,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6732,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u86 Z2788 86),Z7659,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5797 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1940 40),Z6857,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R Z3016 u106 106),Z4755⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5094,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1285,Z6078,Z1285,Z1285⟩,⟨Z2329,Z7120,Z2329,Z2329⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5266 u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1412,Z6490,Z1412,Z1412⟩,⟨Z2594,Z7338,Z2594,Z2594⟩,Z3495⟩,⟨⟨(R u79 Z659 79),Z5606,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6753 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2840 127),Z7702,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3811⟩,⟨⟨Z969,Z5827,Z969,Z969⟩,⟨(R (R Z2025 u104 104) u111 111),Z6890,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3071,(R Z4775 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1301,Z6147,Z1301,Z1301⟩,⟨(R u112 Z2377 112),Z7170,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3264⟩,⟨⟨(R Z480 u12 12),(R Z5298 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1492,Z6623,Z1492,Z1492⟩,⟨(R u36 Z2663 36),Z7431,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3591⟩,⟨⟨Z707,(R Z5692 u106 106),Z707,Z707⟩,⟨(R (R Z1813 u97 97) u100 100),Z6777,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2932 49),Z7732,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩,⟨⟨Z1037,Z5854,Z1037,Z1037⟩,⟨Z2105,Z6981,Z2105,Z2105⟩,Z3111,Z4821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4876 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z5970,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2204,(R Z7041 u82 82),Z2204,Z2204⟩,(R u127 Z3165 127)⟩,⟨⟨(R u86 Z276 86),Z5182,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1335 u82 82),(R Z6218 u82 82),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u49 Z2515 49),(R Z7227 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3322⟩,⟨⟨(R u79 Z557 79),Z5519,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1533,Z6711,Z1533,Z1533⟩,⟨(R u113 Z2732 113),Z7635,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩,⟨⟨(R u79 Z751 79),Z5740,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1901,Z6830,Z1901,Z1901⟩,Z2986,Z4413⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4903,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1241,Z6023,Z1241,Z1241⟩,⟨(R u36 Z2250 36),Z7098,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3215⟩,⟨⟨(R u79 Z340 79),(R (R Z5240 u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z6431,Z1392,Z1392⟩,⟨(R u49 Z2542 49),(R Z7260 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3451⟩,⟨⟨Z618,Z5565,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6737,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2795 86),Z7666,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3745⟩,⟨⟨(R Z887 u22 22),Z5805,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u98 Z1957 98),Z6871,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u63 Z3024 63),Z4760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5104,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1289,Z6091,Z1289,Z1289⟩,⟨(R Z2347 u111 111),Z7125,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z426 1),(R Z5283 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1432 76),Z6571,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2610 49),Z7349,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩,⟨⟨Z676,(R Z5636 u106 106),Z676,Z676⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106),(R Z6759 u82 82),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106)⟩,⟨(R u127 Z2852 127),Z7711,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3817⟩,⟨⟨Z978,Z5836,Z978,Z978⟩,⟨(R u40 Z2034 40),(R Z6905 u82 82),(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z3087,(R Z4779 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5147,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1305,Z6162,Z1305,Z1305⟩,⟨(R u112 Z2389 112),(R Z7176 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z486 76),(R Z5305 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1497,Z6662,Z1497,Z1497⟩,⟨(R u36 Z2667 36),Z7476,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3614⟩,⟨⟨(R Z718 u80 80),Z5706,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6787,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u113 Z2947 113),Z7785,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩,⟨⟨(R Z1048 u22 22),Z5861,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6989,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3117,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4883 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,Z5995,Z1167,Z1167⟩,⟨Z2217,(R Z7052 u82 82),Z2217,Z2217⟩,Z3182⟩,⟨⟨(R u86 Z287 86),Z5191,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1340 u82 82),(R Z6227 u82 82),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u49 Z2522 49),(R Z7234 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3345⟩,⟨⟨(R u76 Z599 76),Z5531,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u86 Z1537 86),Z6719,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u113 Z2745 113),Z7640,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3704⟩,⟨⟨(R u15 Z760 15),Z5750,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1923 u97 97),Z6835,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2991,(R Z4527 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5064 u84 84),Z88,Z88⟩,⟨Z1262,Z6030,Z1262,Z1262⟩,⟨(R u112 (R u76 Z2287 76) 112),Z7109,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3224⟩,⟨⟨(R u79 Z346 79),(R Z5247 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1396,Z6446,Z1396,Z1396⟩,⟨(R u49 Z2548 49),(R Z7281 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3460⟩,⟨⟨(R u15 Z634 15),Z5574,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z6744,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2800,Z7678,Z2800,Z2800⟩,Z3763⟩,⟨⟨Z922,(R Z5817 u106 106),Z922,Z922⟩,⟨(R u98 Z1969 98),Z6877,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u127 Z3049 127),Z4765⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5116,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1293,Z6099,Z1293,Z1293⟩,⟨Z2358,Z7143,Z2358,Z2358⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z441 65),(R Z5287 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z6595,Z1447,Z1447⟩,⟨(R u113 Z2624 113),Z7383,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3540⟩,⟨⟨Z690,Z5650,Z690,Z690⟩,⟨Z1765,(R Z6763 u82 82),Z1765,Z1765⟩,⟨(R Z2881 u24 24),Z7722,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3832⟩,⟨⟨Z985,(R Z5841 u106 106),Z985,Z985⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6929,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,Z3093,Z4799⟩⟩,⟨⟨⟨Z244,Z5163,Z244,Z244⟩,⟨Z1310,(R Z6170 u82 82),Z1310,Z1310⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7183 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z499 76),Z5418,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1503,Z6675,Z1503,Z1503⟩,⟨(R Z2694 u100 100),Z7575,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3619⟩,⟨⟨(R Z723 u80 80),(R Z5725 u106 106),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u36 Z1828 36),Z6807,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2956 113),Z7796,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩,⟨⟨Z1063,Z5868,Z1063,Z1063⟩,⟨Z2139,Z7006,Z2139,Z2139⟩,Z3121,Z4850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21378 ok21378)
