import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s28618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 57349) (lf 57349)) (node (lf 1269903) (lf 14630469678) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 15570108511) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880275) (lf 13288128568) (lf 16577880275) (lf 16577880275))) (node (node (lf 9740205143286557491204) (lf 123156241842192) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 32439284424723) (lf 102262098051118) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443285653) (lf 9395535884) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284712) (lf 1062960569982353482) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013707411) (lf 810731499300257808) (lf 12013707411) (lf 12013707411)) (node (lf 135252212498582) (lf 9298276029010826690656) (lf 135252212498582) (lf 135252212498582)) (node (lf 876647) (lf 8560090972305744085012) (lf 876647) (lf 876647)) (lf 2056415)) (node (node (lf 84122707067016) (lf 8265042148516679974936) (lf 84122707067016) (lf 84122707067016)) (node (lf 11953940561512599404548) (lf 11140849702) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257865) (lf 1062964968028782628) (lf 15638257865) (lf 15638257865)) (lf 3260709))) (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 1319065) (lf 109963377180726) (lf 1319065) (lf 1319065)) (node (lf 13758980293) (lf 74770549080072) (lf 13758980293) (lf 13758980293)) (node (lf 13724918087124272316468) (lf 8707746011679214305340) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10403029131) (lf 548910) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 1008905280094470196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 1044912086343680012) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846315739)) (node (node (lf 10182836929063844724740) (lf 14630469648) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648939) (lf 882782499154460684) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 134150351650836) (lf 1925315) (lf 1925315)) (lf 2105569)) (node (node (lf 14698111123) (lf 119857237147676) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 1004418177570586674) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 11140530214) (lf 15906726059) (lf 15906726059)) (lf 3408175))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 882780298319167496) (lf 16040714443) (lf 16040714443)) (node (lf 16980549813) (lf 891820484533469252) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479093899) (lf 13691805772) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 8043744296414825070664) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 111060070252556) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658419772)) (node (node (lf 6641530511650192507012) (lf 1117012562409111568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1423205656064065564) (lf 909808494965243924) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 15906709733) (lf 1098976173398310948) (lf 15906709733) (lf 15906709733)) (lf 3211529)) (node (node (lf 85837127663780156267462668) (lf 8043681221830785957916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 1004418178241675324) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554371817700) (lf 846774590507515954) (lf 138554371817700) (lf 138554371817700)) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 10994520702000933650442) (lf 138552827412566) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033618214931) (lf 8707773004689676255240) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 1098986069003305028) (lf 16577781975) (lf 16577781975))) (node (node (lf 113259295359110) (lf 16912769148) (lf 113259295359110) (lf 113259295359110)) (node (lf 1499191) (lf 9298167931624653324364) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 882786895388770324) (lf 778327) (lf 778327)) (lf 1153060609204256956)) (node (node (lf 14429642887) (lf 113259898847256) (lf 14429642887) (lf 14429642887)) (node (lf 2105505) (lf 107758515421220) (lf 2105505) (lf 2105505)) (node (lf 15638257863) (lf 891820483057057828) (lf 15638257863) (lf 15638257863)) (lf 3375385)) (node (node (lf 270359) (lf 8265123215508996046876) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 14966898758) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 70926084186217) (lf 8560181060790966075442) (lf 70926084186217) (lf 70926084186217)) (lf 3260743)))) (node (node (node (node (lf 548869) (lf 3424599) (lf 548869) (lf 548869)) (node (lf 1826959) (lf 16912449582) (lf 1826959) (lf 1826959)) (node (lf 59928551710789) (lf 16375513183) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 111056849027128) (lf 16309182643) (lf 16309182643))) (node (node (lf 13490004103) (lf 10201096216) (lf 13490004103) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 981897974504865838) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154513055892) (lf 1098955282677268492) (lf 134154513055892) (lf 134154513055892)) (node (lf 140754200461544) (lf 15838576732) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12013756563) (lf 10469212176) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 882780300131205128) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 1098959680723943444) (lf 942115) (lf 942115)) (lf 2105473)) (node (node (lf 1946378259) (lf 9298140881439586730008) (lf 1946378259) (lf 1946378259)) (node (lf 13758931077) (lf 1004411579963850794) (lf 13758931077) (lf 13758931077)) (node (lf 16712016073) (lf 16375513124) (lf 16712016073) (lf 16712016073)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 12214730806) (lf 303139) (lf 303139)) (node (lf 112713566560397) (lf 74772964999176) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114419) (lf 8560199080687033729084) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 8265123229802647207990) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978123) (lf 846753701934104588) (lf 67626206978123) (lf 67626206978123)) (lf 16846119099)) (node (node (lf 99516071190675) (lf 16912449552) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001394393259) (lf 76972190040076) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 11140382756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 138548935098396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 1062972119552196658) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155)) (lf 3227955))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 117661435084876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714383) (lf 1098953083654176776) (lf 16040714383) (lf 16040714383)) (node (lf 8121147479) (lf 909834883042984004) (lf 8121147479) (lf 8121147479))) (node (node (lf 112159649513604) (lf 14631067738) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325524299797) (lf 9150593976835685220424) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605853) (lf 9395994636) (lf 68725718605853) (lf 68725718605853)) (lf 139105067245805)) (node (node (lf 3691192343) (lf 1135043453861691408) (lf 3691192343) (lf 3691192343)) (node (lf 103916399665309) (lf 9932890132) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676933) (lf 111055640920100) (lf 15906676933) (lf 15906676933)) (lf 3178765)) (node (node (lf 103914386186381) (lf 7896125283639350624284) (lf 103914386186381) (lf 103914386186381)) (node (lf 110514274869385) (lf 1004413780731969604) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371768524) (lf 1044932977064607794) (lf 138554371768524) (lf 138554371768524)) (lf 3277117))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 102266058326154) (lf 138553095848026) (lf 102266058326154) (lf 102266058326154)) (node (lf 12470512451469747699730) (lf 134149546344456) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 111063962566726) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 7516741678) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 981897975981359182) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 1044916484390027284) (lf 1827031) (lf 1827031)) (lf 1007735)) (node (node (lf 13745439023113) (lf 10201464856) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 115455096930340) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1044942872669356068) (lf 16577781959) (lf 16577781959)) (lf 3391773)) (node (node (lf 221199) (lf 1008892085954936860) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 14966931530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 129754318340146) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 112162266251316) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 630578717038575624) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329415221) (lf 15838576696) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 900803497552822404) (lf 10469531676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 133602945179827) (lf 819754095744565300) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248672278) (lf 7231925394598193938444) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 134156257230956) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 376848) (lf 1220629) (lf 1220629)) (node (lf 1405189058262892568) (lf 9127583752) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1990885) (lf 882786896999645204) (lf 1990885) (lf 1990885)) (lf 8658034801)) (node (node (lf 3959644179) (lf 10469359644) (lf 3959644179) (lf 3959644179)) (node (lf 47834058006599) (lf 14966669354) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 1062977062656868388) (lf 7315742795) (lf 7315742795)) (lf 3326247))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 117660227125306) (lf 1368227) (lf 1368227)) (node (lf 15906480269) (lf 91268592222216) (lf 15906480269) (lf 15906480269)) (node (lf 139104933028069) (lf 129754989428796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7453250302387237781643) (lf 12482797626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 8265069188806141919290) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825607806998102042) (lf 7453367388276404027404) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 68727732084829)) (node (node (lf 86321931657349) (lf 918844280247222288) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126003273486385306) (lf 122605478903828) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7047258181) (lf 11408850980) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 33537050976269) (lf 8043591149838238384156) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 516152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 1098971775351849002) (lf 68727060930667) (lf 68727060930667)) (lf 3424567))) (node (node (node (lf 882786900221427845) (lf 3195253) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368201) (lf 136353133035596) (lf 1368201) (lf 1368201)) (node (lf 15101190349) (lf 7453367386077380771848) (lf 15101190349) (lf 15101190349)) (node (lf 7986798647) (lf 115461874925636) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973579) (lf 15033983072) (lf 1140973579) (lf 1140973579)) (node (lf 134702322573461) (lf 8043708269816829296716) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718491165) (lf 1044912086343974924) (lf 68725718491165) (lf 68725718491165)) (lf 141304224719037)) (node (node (lf 5838921751) (lf 9150287705672744402968) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 1044916484390510612) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 129749620293668) (lf 7449944167) (lf 7449944167)) (lf 3375377)) (node (node (lf 103914386137229) (lf 9298077833243826683932) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490495625) (lf 14966882372) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 846774592655032370) (lf 7584211023) (lf 7584211023)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 16643981424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134419) (lf 666609713080860684) (lf 14430134419) (lf 14430134419)) (node (lf 70926621122617) (lf 129755660517446) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1543675923) (lf 981891933230809140) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 8265123247394833252438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585320401457348640) (lf 7231871355800711905300) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 909407)) (node (node (lf 10330320810210796666888) (lf 819738698689396760) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630403) (lf 6376095780) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1044943972181000228) (lf 1908841) (lf 1908841)) (lf 3359007)) (node (node (lf 516111) (lf 9298275991627431346204) (lf 516111) (lf 516111)) (node (lf 129207314784459) (lf 14093639762) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679219) (lf 103360267518008) (lf 7852679219) (lf 7852679219)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 123157382692916) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468941) (lf 630578720796672008) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329300533) (lf 7453367414664683094076) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5033271307) (lf 918823944650850332) (lf 5033271307) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 8265060178308352278580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 882782497342423052) (lf 135804116066455) (lf 135804116066455)) (lf 16980599027)) (node (node (lf 29139004497941) (lf 13422362640) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949035) (lf 666609717040283660) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 111060607123476) (lf 1990887) (lf 1990887)) (lf 17249050849)) (node (node (lf 10537361547) (lf 109961632350236) (lf 10537361547) (lf 10537361547)) (node (lf 56630687883271) (lf 1099000916034355242) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 801731996895559718) (lf 7181262891) (lf 7181262891)) (lf 3260715))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 1315106070263537698) (lf 136351925076026) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 43435743043599) (lf 7305712368694143107080) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641205941) (lf 1098981670956793916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 42332338626565) (lf 13423370312) (lf 42332338626565) (lf 42332338626565)) (node (lf 33538930286629) (lf 918844282663174216) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126021967331868826) (lf 8707745985290935238668) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 68727329366077)) (node (node (lf 99516339626117) (lf 1008923970718318608) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860085) (lf 1004400583371014164) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 891810587452260388) (lf 7315693605) (lf 7315693605)) (lf 3416479)) (node (node (lf 85835946946058649289785356) (lf 7379535384781250838556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 134155384815672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590604) (lf 108863060230186) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277113))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 15570616456) (lf 138552290541646) (lf 15570616456) (lf 15570616456)) (node (lf 15034073292) (lf 9002893888271801679880) (lf 15034073292) (lf 15034073292)) (node (lf 16712130775) (lf 129755526299716) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239499) (lf 1597552) (lf 3154239499) (lf 3154239499)) (node (lf 1098981675319574676) (lf 8265123241897275113548) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 105181121531399715726917660) (lf 765693303332306964) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 9445872513900345131196)) (node (node (lf 14429659287) (lf 100065759117336) (lf 14429659287) (lf 14429659287)) (node (lf 516151) (lf 93464864047140) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 103360267517988) (lf 7986798631) (lf 7986798631)) (lf 3522833)) (node (node (lf 846764701413228684) (lf 8043744272225569259548) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663051) (lf 1062957271447494724) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 107764085456946) (lf 16040943823) (lf 16040943823)) (lf 3342661))) (node (node (node (lf 13745036271621) (lf 1335312) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594852366) (lf 927840484519739438) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 76969572335628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 127556905664586) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570256915) (lf 1008919577168183374) (lf 5570256915) (lf 5570256915)) (node (lf 135801968320663) (lf 9298167939321234718810) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589668512) (lf 7305712375291212873748) (lf 140752589668512) (lf 140752589668512)) (lf 2105583)) (node (node (lf 88520954912905) (lf 8264952076524132401176) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940561512800755778) (lf 129757338239012) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282160193960349040712) (lf 1044946171204288548) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522847)) (node (node (lf 1319063) (lf 13422362670) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 1062972121699680338) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 13153894456) (lf 16577896691) (lf 16577896691)) (lf 3490127))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 90117) (lf 90117)) (node (lf 1826971) (lf 15033172014) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 15571083368) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 1044943972181000248) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740205143287027277830) (lf 136350381572112) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 63225878470707) (lf 927851479636181038) (lf 63225878470707) (lf 63225878470707)) (node (lf 16376283332) (lf 76971988254732) (lf 16376283332) (lf 16376283332)) (node (lf 140754200477940) (lf 9003056054142271029322) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161191059) (lf 819738698689216528) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 1826879) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942183) (lf 846758097833099284) (lf 942183) (lf 942183)) (lf 2023663)) (node (node (lf 87971199107208) (lf 8043708241229526974488) (lf 87971199107208) (lf 87971199107208)) (node (lf 13758963909) (lf 14966636582) (lf 13758963909) (lf 13758963909)) (node (lf 136904835899593) (lf 753700) (lf 136904835899593) (lf 136904835899593)) (lf 3309861))) (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 112162400469046) (lf 15100813465) (lf 15100813465)) (node (lf 15906480331) (lf 882780298319003656) (lf 15906480331) (lf 15906480331)) (node (lf 13724936101522781798452) (lf 9002893916859104002108) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11476770955) (lf 12080021539) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 8265042165009354391606) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 7231970430594467725324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315707)) (node (node (lf 10182836931262867980292) (lf 15033171984) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648923) (lf 909804096918732812) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 91263223513124) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 12550627467) (lf 123155772080156) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 11946156082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 103365233573926) (lf 16040943819) (lf 16040943819)) (lf 3457327))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 13422690376) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197967) (lf 891787497708126216) (lf 13893197967) (lf 13893197967)) (node (lf 16443547829) (lf 8707755023276515573828) (lf 16443547829) (lf 16443547829))) (node (node (lf 112710479093893) (lf 13825761358) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 8265105225299742343240) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 909804096717406220) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672658288700)) (node (node (lf 1237015) (lf 1135026961187029008) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1004413777510744084) (lf 12685107381) (lf 12685107381)) (node (lf 16443580645) (lf 103358120001572) (lf 16443580645) (lf 16443580645)) (lf 3227913)) (node (node (lf 85837127663781805736230924) (lf 8265042150715703230492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259970569) (lf 103360469106748) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233612) (lf 891810587452309554) (lf 130307833233612) (lf 130307833233612)) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 123159932829786) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63227757748243) (lf 9127559176) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781943) (lf 8707908145663846449220) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 16912449603) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 8043744299713359953998) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 891794094777729044) (lf 778319) (lf 778319)) (lf 1056891)) (node (node (lf 14429905047) (lf 117657945423896) (lf 14429905047) (lf 14429905047)) (node (lf 17181409440) (lf 122608700391460) (lf 17181409440) (lf 17181409440)) (node (lf 15638257831) (lf 909834881834975268) (lf 15638257831) (lf 15638257831)) (lf 3424537)) (node (node (lf 270351) (lf 981870488190664732) (lf 270351) (lf 270351)) (node (lf 99739700883462732043010058) (lf 108858027245638) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 8560199075189475590194) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293511)))) (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 999887088542466190) (lf 100067638165556) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 42336231399437) (lf 16376389748) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056519836713138) (lf 14093533240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268778629) (lf 13087473688) (lf 10268778629) (lf 10268778629)) (node (lf 92487031319405306755432466) (lf 1117015860944044078) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134154513055892) (lf 6936723446222775697420) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 16375513180) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 981870486713761808) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 891787499385962504) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 103364025614356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067577)) (node (node (lf 1946378251) (lf 9150593950447406153752) (lf 1946378251) (lf 1946378251)) (node (lf 15369543813) (lf 909820589593149482) (lf 15369543813) (lf 15369543813)) (node (lf 1117020816129425608) (lf 127550328897572) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 136351656640566) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 1044909887320260616) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641320629) (lf 8707773033276978577468) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 9298167919530025418806) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398212635) (lf 8560136003903971360780) (lf 51133398212635) (lf 51133398212635)) (lf 9298289549712696230074)) (node (node (lf 10268876947) (lf 819754091852234768) (lf 10268876947) (lf 10268876947)) (node (lf 846779546229620890) (lf 1062926485121916940) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876069) (lf 1098969576328445988) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 1286173) (lf 900805692213280796) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 1099000916571226162) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 801734195918815274) (lf 15772246187) (lf 15772246187)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 12282290311) (lf 119860458373196) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 103363220307976) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 8560199085085080240196) (lf 8121147447) (lf 8121147447))) (node (node (lf 112160656171146) (lf 14631329882) (lf 112160656171146) (lf 112160656171146)) (node (lf 64324987297813) (lf 9298167929425630068808) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057741) (lf 127552744914956) (lf 68725987057741) (lf 68725987057741)) (lf 139105067245757)) (node (node (lf 5838675991) (lf 85772107743256) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021045) (lf 14966489108) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547845) (lf 458788) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 88521223348365) (lf 8043699236229295472668) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012103) (lf 945863680263340100) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1062947375842525234) (lf 1957999) (lf 1957999)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 128655344099490) (lf 15033303136) (lf 128655344099490) (lf 128655344099490)) (node (lf 12470512453668770955282) (lf 1044909887320719368) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528440393833) (lf 115462009143366) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784712) (lf 918833290969448500) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 9298140911126400680014) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 1062930883167944724) (lf 1827023) (lf 1827023)) (lf 1007727)) (node (node (lf 31337759301653) (lf 136349643374616) (lf 31337759301653) (lf 31337759301653)) (node (lf 614467) (lf 122609640030244) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1062957271447273508) (lf 16577781927) (lf 16577781927)) (lf 3440925)) (node (node (lf 778267) (lf 9150593952646429409308) (lf 778267) (lf 778267)) (node (lf 120410416455883) (lf 111057050501194) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200706664) (lf 134152364916786) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 1138821) (lf 1138821)) (node (lf 6509830173) (lf 113261777895476) (lf 6509830173) (lf 6509830173)) (node (lf 59929625468997) (lf 7231754255613330292744) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867109) (lf 16375513144) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 7379535397975390371892) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248573974) (lf 7453286323483111211020) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332443) (lf 1062977062656868444) (lf 8255332443) (lf 8255332443))) (node (node (lf 15944596496403) (lf 12080021520) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 14966390792) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 8560172037099036901396) (lf 1876163) (lf 1876163)) (lf 8658034785)) (node (node (lf 3959644171) (lf 98966515908636) (lf 3959644171) (lf 3959644171)) (node (lf 56630151028807) (lf 93464864456746) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742763) (lf 1099005860212703268) (lf 7315742763) (lf 7315742763)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 119859250413626) (lf 1400995) (lf 1400995)) (node (lf 130305886822541) (lf 93467615510536) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980582645) (lf 134153036005436) (lf 16980582645) (lf 16980582645))) (node (node (lf 1155085) (lf 13422362659) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 7896125307828606435400) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 107761535320076) (lf 120410684874907) (lf 120410684874907)) (lf 68727732019293)) (node (node (lf 10537345173) (lf 963880277192015888) (lf 10537345173) (lf 10537345173)) (node (lf 1126002723126591642) (lf 765693306889125908) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258149) (lf 97860293378084) (lf 7047258149) (lf 7047258149)) (lf 3293443)) (node (node (lf 51129237020685) (lf 8264952078723155656732) (lf 51129237020685) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 778296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 103365502009386) (lf 68727060930661) (lf 68727060930661)) (lf 3506487))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 138552156323916) (lf 1908903) (lf 1908903)) (node (lf 15101190345) (lf 107761266884616) (lf 15101190345) (lf 15101190345)) (node (lf 7986667575) (lf 8707809066472044118084) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 917539) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460757) (lf 8265069198701746569292) (lf 134702859460757) (lf 134702859460757)) (node (lf 12839492374438441861196) (lf 1062926485121892364) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 141304224653501)) (node (node (lf 10268893331) (lf 9297861658262689251352) (lf 10268893331) (lf 10268893331)) (node (lf 139100905971869) (lf 1062930883168428052) (lf 139100905971869) (lf 139100905971869)) (node (lf 7986815079) (lf 134148203675684) (lf 7986815079) (lf 7986815079)) (lf 3440913)) (node (node (lf 6936696433977169445004) (lf 7896134290838605381660) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595131529) (lf 107758515617860) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 9002857882564526833714) (lf 7584210991) (lf 7584210991)) (lf 3227973))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 16912449648) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309248211) (lf 6567707499954620760076) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 134153707094086) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 1008913530995081268) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 9298140915524447191126) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 93468420816916) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 115457138689183988937637950)) (node (node (lf 10330428900450345598996) (lf 1116976278525034520) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663171) (lf 14966030372) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1098987168514752548) (lf 66528037642343) (lf 66528037642343)) (lf 3440927)) (node (node (lf 778255) (lf 12080021550) (lf 778255) (lf 778255)) (node (lf 120410282221707) (lf 14966997074) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896947) (lf 1098981670956531768) (lf 7986896947) (lf 7986896947)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 10805813401) (lf 12080513076) (lf 10805813401) (lf 10805813401)) (node (lf 12249124496039062568972) (lf 8707493781512778776584) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13724936103172250681444) (lf 107764756545596) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885902347) (lf 1008895937198424092) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273753084066) (lf 8265069185507607035956) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951430) (lf 909804095509299212) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599019)) (node (node (lf 83417800140907063963435012) (lf 13690830864) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67623924883483) (lf 76972189581324) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892547) (lf 9932865556) (lf 1892547) (lf 1892547)) (lf 2105597)) (node (node (lf 12550643867) (lf 112160655638556) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 122607492333618) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 6936777503711955402790) (lf 16040960235) (lf 16040960235)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3260781) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069256880132) (lf 138550948364346) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 97865662087176) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114357) (lf 8707908141265799938108) (lf 16712114357) (lf 16712114357))) (node (node (lf 42333143965709) (lf 13690830883) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 7896134315027861192776) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331803290) (lf 9002893890470824935436) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 68727329235005)) (node (node (lf 10537312389) (lf 117655261069328) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 1004406080929234964) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 11945787428) (lf 7852564549) (lf 7852564549)) (lf 3482023)) (node (node (lf 85837127537679366701088780) (lf 7527172387765978988572) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 882808887433527356) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 111062083518506) (lf 139104127639757) (lf 139104127639757)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (node (lf 15034073288) (lf 108860778528776) (lf 15034073288) (lf 15034073288)) (node (lf 16712130743) (lf 134153572876356) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 16644333688) (lf 5301985295) (lf 5301985295)) (node (lf 134152566751380) (lf 9150566957436944203852) (lf 134152566751380) (lf 134152566751380)) (node (lf 1826911) (lf 801722100888141844) (lf 1826911) (lf 1826911)) (lf 1153060609606975676)) (node (node (lf 12282159251) (lf 102264782405656) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 122607492284452) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 1044938474622779428) (lf 6912794663) (lf 6912794663)) (lf 3178773)) (node (node (lf 846763051944411276) (lf 8265105201110486532124) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 50033081294923) (lf 1099000917779185732) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 8560172053591711318066) (lf 16040911055) (lf 16040911055)) (lf 3162439))) (node (node (node (lf 40133315338245) (lf 1597456) (lf 40133315338245) (lf 40133315338245)) (node (lf 11142328850567594819598) (lf 963869282075574318) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400389) (lf 882782497342259212) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554793) (lf 129755928952906) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570453523) (lf 1117012562409111587) (lf 5570453523) (lf 5570453523)) (node (lf 100617260679318) (lf 1135026961187209306) (lf 100617260679318) (lf 100617260679318)) (node (lf 843877) (lf 7453286327881157722132) (lf 843877) (lf 843877)) (lf 2105567)) (node (node (lf 720660063086346376) (lf 810731503327019032) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953832472922519257092) (lf 134155384815652) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196222757368004680) (lf 1062960569982205988) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178789)) (node (node (lf 1319055) (lf 13690830894) (lf 1319055) (lf 1319055)) (node (lf 8634058124478226456770) (lf 1099000918718709842) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846332147) (lf 107758314094648) (lf 16846332147) (lf 16846332147)) (lf 3539279))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 155653) (lf 155653)) (node (lf 1237135) (lf 917550) (lf 1237135) (lf 1237135)) (node (lf 1679437) (lf 15838576735) (lf 1679437) (lf 1679437)) (node (lf 16846315731) (lf 1098987168514752568) (lf 16846315731) (lf 16846315731))) (node (node (lf 9740205143287027277828) (lf 10200834072) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 63225878437907) (lf 981894675969933358) (lf 63225878437907) (lf 63225878437907)) (node (lf 14094467220) (lf 1044912086343516172) (lf 14094467220) (lf 14094467220)) (node (lf 136905708437736) (lf 14093615186) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013723795) (lf 1008889885857349648) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 630578720997998600) (lf 31339772813337) (lf 31339772813337)) (node (lf 942187) (lf 9932570644) (lf 942187) (lf 942187)) (lf 2023647)) (node (node (lf 87971199090824) (lf 8265123213309972791320) (lf 87971199090824) (lf 87971199090824)) (node (lf 15369576645) (lf 882798991828877354) (lf 15369576645) (lf 15369576645)) (node (lf 16712016101) (lf 15570108452) (lf 16712016101) (lf 16712016101)) (lf 3326245))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 1843361) (lf 117659958689846) (lf 1843361) (lf 1843361)) (node (lf 13758980237) (lf 891787497707962376) (lf 13758980237) (lf 13758980237)) (node (lf 13724936103172250566708) (lf 111063291478076) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13624254603) (lf 12080930868) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 8265069186607118663734) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 7453331359479384997900) (lf 1794139) (lf 1794139)) (lf 16846250203)) (node (node (lf 10182836931263069331460) (lf 917520) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001394393267) (lf 9396019212) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 846767993437601828) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 14698111115) (lf 10469900316) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 14966734898) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 107763280150566) (lf 16040943787) (lf 16040943787)) (lf 3506479))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 136352864600136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 9127264264) (lf 16040714439) (lf 16040714439)) (node (lf 9298276040563618513076) (lf 9002902928456405270596) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85771370446980) (lf 13826023502) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661720085) (lf 8265123239698251857992) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605901) (lf 8560199054298754662412) (lf 68725718605901) (lf 68725718605901)) (lf 114852675792889672121417788)) (node (node (lf 1677910035) (lf 1117015860944044048) (lf 1677910035) (lf 1677910035)) (node (lf 12685107357) (lf 945837291984273428) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 107756703383588) (lf 15638241477) (lf 15638241477)) (lf 3293449)) (node (node (lf 86322065875085) (lf 9298059818845317169180) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512069) (lf 891820484734795844) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817676) (lf 11945836594) (lf 138554371817676) (lf 138554371817676)) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 14630649946) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 127552476479496) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 9003056050843736145988) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 16913031292) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772698647) (lf 8265105228598277226574) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 9932406804) (lf 1843423) (lf 1843423)) (lf 1056879)) (node (node (lf 7896026202252887867526) (lf 119856968712216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 111057050353700) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 13153894436) (lf 16040911047) (lf 16040911047)) (lf 3490073)) (node (node (lf 778273) (lf 9150566931048665137180) (lf 778273) (lf 778273)) (node (lf 99740291179273090748661770) (lf 945866978798223434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662171752) (lf 11946131506) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (node (lf 59929625469003) (lf 129749620613212) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007157) (lf 753720) (lf 2007157) (lf 2007157))) (node (node (lf 13490004101) (lf 10469269532) (lf 13490004101) (lf 13490004101)) (node (lf 102816619602099) (lf 1135043453861691438) (lf 102816619602099) (lf 102816619602099)) (node (lf 16376168596) (lf 801717703244398604) (lf 16376168596) (lf 16376168596)) (node (lf 8389615731) (lf 129757942218856) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 1008892084880637968) (lf 14161436819) (lf 14161436819)) (node (lf 1405154423445291032) (lf 909801897895477256) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1892581) (lf 9002857866071852417044) (lf 1892581) (lf 1892581)) (lf 8658067569)) (node (node (lf 3959660571) (lf 9298167903037351002136) (lf 3959660571) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 1004418177033715754) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 129749620588580) (lf 1925227) (lf 1925227)) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 138550679928886) (lf 352291) (lf 352291)) (node (lf 15906480325) (lf 1098953083654012936) (lf 15906480325) (lf 15906480325)) (node (lf 16980549875) (lf 12617220156) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 12482723875) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834789) (lf 1116992771199991862) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 8707709956493916209164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072701)) (node (node (lf 10537312403) (lf 1008905279020367888) (lf 10537312403) (lf 10537312403)) (node (lf 1126003273486450858) (lf 1099000914021089292) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7315726437) (lf 93462246801444) (lf 7315726437) (lf 7315726437)) (lf 3252619)) (node (node (lf 15944730714125) (lf 7379508363183486566428) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 122608700391480) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 97867943788586) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326259))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 123158993305676) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 846751502910849032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896983) (lf 8707773037675025088580) (lf 7986896983) (lf 7986896983))) (node (node (lf 112160656171140) (lf 15033720928) (lf 112160656171140) (lf 112160656171140)) (node (lf 103915996995733) (lf 1117002666804641864) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332555702301) (lf 129751768203276) (lf 53332555702301) (lf 53332555702301)) (lf 139105067180221)) (node (node (lf 3691175955) (lf 8043483061248158040088) (lf 3691175955) (lf 3691175955)) (node (lf 12685058205) (lf 81370236551188) (lf 12685058205) (lf 12685058205)) (node (lf 1099008067021611204) (lf 6174474276) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293453)) (node (node (lf 103914654638229) (lf 8265060165114212745244) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490512009) (lf 1004418178778546244) (lf 13490512009) (lf 13490512009)) (node (lf 7584211051) (lf 1098976173398360114) (lf 7584211051) (lf 7584211051)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 128654337392778) (lf 136354475212896) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698602707) (lf 1062924286098636808) (lf 14698602707) (lf 14698602707)) (node (lf 66528440393785) (lf 13288308806) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1224996691971768328) (lf 927848737702264884) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 65424633159703) (lf 9150593980134220103758) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 1098959680723779604) (lf 1843297) (lf 1843297)) (lf 974959)) (node (node (lf 31338296188949) (lf 138548666662936) (lf 31338296188949) (lf 31338296188949)) (node (lf 680003) (lf 778276) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1098986069003108388) (lf 15503777959) (lf 15503777959)) (lf 3490077)) (node (node (lf 188431) (lf 9298167905236374257692) (lf 188431) (lf 188431)) (node (lf 129206509478091) (lf 1044946171204460618) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990771) (lf 882808885621522488) (lf 1990771) (lf 1990771)) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 2214797329) (lf 117659824472116) (lf 2214797329) (lf 2214797329)) (node (lf 51132458639373) (lf 7453115184498247565320) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 134148203970616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1812045835) (lf 878300893853155356) (lf 1812045835) (lf 1812045835)) (node (lf 102816619585683) (lf 9298059832039456702516) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 97865930522636) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 1099005860212703324) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004465171) (lf 12214255632) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064487979) (lf 74773166784520) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 8707745989688981749780) (lf 1876131) (lf 1876131)) (lf 8657969249)) (node (node (lf 6107389979) (lf 100066027552796) (lf 6107389979) (lf 6107389979)) (node (lf 47833655336967) (lf 122606955757610) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449960491) (lf 1099008059235991588) (lf 7449960491) (lf 7449960491)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 123157785346106) (lf 1466531) (lf 1466531)) (node (lf 1062962225558880396) (lf 801715504221143048) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104933028021) (lf 1044938474623041596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944059559947) (lf 13423108168) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412517) (lf 8043699260418551283784) (lf 64324987412517) (lf 64324987412517)) (node (lf 1126021967331868874) (lf 882782498953134092) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 70926889558109)) (node (node (lf 10268876933) (lf 963882476215304208) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 1004396185324437524) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 846774590507466788) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 51131384569877) (lf 8043600157037493141532) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 1826872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930637) (lf 846770194608521258) (lf 68727060930637) (lf 68727060930637)) (lf 3522871))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 123159127523406) (lf 15637733513) (lf 15637733513)) (node (lf 15101173961) (lf 882780299929878536) (lf 15101173961) (lf 15101173961)) (node (lf 16712130803) (lf 13154091076) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 1335408) (lf 3154255887) (lf 3154255887)) (node (lf 103366241173652) (lf 8265105227498765598796) (lf 103366241173652) (lf 103366241173652)) (node (lf 12839366271999406604316) (lf 1098955282677727244) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 139104664527037)) (node (node (lf 10268893319) (lf 10200924184) (lf 10268893319) (lf 10268893319)) (node (lf 1135011022429913244) (lf 1062972117538930708) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274567) (lf 882808885621522468) (lf 7047274567) (lf 7047274567)) (lf 3457297)) (node (node (lf 720662262378037388) (lf 8043708243428550230044) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638012041) (lf 122608700588100) (lf 15638012041) (lf 15638012041)) (node (lf 7449927727) (lf 7305793456577180106802) (lf 7449927727) (lf 7449927727)) (lf 3260741))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049810471) (lf 138555109113976) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698569875) (lf 7231790286609372577804) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515496) (lf 115462277578826) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422724115) (lf 1135014320561684532) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1008926170815397978) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 801722101290909716) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105595)) (node (node (lf 10330428900450345598984) (lf 7896017195049270280216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1728707) (lf 127550328922148) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 13556596772) (lf 66528037642341) (lf 66528037642341)) (lf 3473695)) (node (node (lf 86441664369572614215221262) (lf 12214255662) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206375243915) (lf 115455097012306) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255332435) (lf 891820483057057848) (lf 8255332435) (lf 8255332435)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 1319069) (lf 136351522422836) (lf 1319069) (lf 1319069)) (node (lf 12249124504285601153036) (lf 666607514057605128) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 112434676557187077582389300) (lf 882808887232200764) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5033517067) (lf 376867) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 963869283820683316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 9395699724) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980599003)) (node (node (lf 10182728842672787832836) (lf 13825064976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 765688908842614796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 127553281785876) (lf 1892515) (lf 1892515)) (lf 17249018081)) (node (node (lf 14698127515) (lf 113260167282716) (lf 14698127515) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 882803389875388466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 7231925408891845099558) (lf 16846266603) (lf 16846266603)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3342701) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 112163608428616) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339913230) (lf 8560090965708674318344) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549861) (lf 9003074060844199149628) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797105876965343236) (lf 13691543628) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524332597) (lf 8043708267617806041160) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 108861046964236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093)) (node (node (lf 12147990677) (lf 1135024762163740688) (lf 12147990677) (lf 12147990677)) (node (lf 68723570810909) (lf 882786897200971796) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 97862709297188) (lf 7852564517) (lf 7852564517)) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 7600959364060951412764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 1004410481660166204) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590605) (lf 11409260586) (lf 139104127590605) (lf 139104127590605)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 123159664394326) (lf 32438747488267) (lf 32438747488267)) (node (lf 15034056904) (lf 891787499184635912) (lf 15034056904) (lf 15034056904)) (node (lf 16577880279) (lf 1044942872669552708) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 16644595832) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319574676) (lf 9298140910026889052236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794719) (lf 81367618846740) (lf 794719) (lf 794719)) (lf 1153060609606910140)) (node (node (lf 14429642899) (lf 109961363914776) (lf 14429642899) (lf 14429642899)) (node (lf 1548449) (lf 6375800868) (lf 1548449) (lf 1548449)) (node (lf 16040927463) (lf 1062952873400696868) (lf 16040927463) (lf 16040927463)) (lf 3277077)) (node (node (lf 846764701413179532) (lf 963856089681149980) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 58829979639883) (lf 909835982755938374) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407344877774) (lf 8707746006181656166450) (lf 131407344877774) (lf 131407344877774)) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 100066497314832) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 1008905279020367918) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 909804095509135372) (lf 14161584277) (lf 14161584277)) (node (lf 141303956283625) (lf 134153975529546) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659219) (lf 702645106632753168) (lf 10134659219) (lf 10134659219)) (node (lf 135252212596902) (lf 9298276025712291807322) (lf 135252212596902) (lf 135252212596902)) (node (lf 876645) (lf 97866467393556) (lf 876645) (lf 876645)) (lf 2056439)) (node (node (lf 720660063086346376) (lf 9297969744653746339864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681079912863791333380) (lf 882796792805621798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 14093533220) (lf 136904835915977) (lf 136904835915977)) (lf 3195173)) (node (node (lf 1826977) (lf 13825065006) (lf 1826977) (lf 1826977)) (node (lf 8043708269824413548682) (lf 778332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662547) (lf 1044942872669356088) (lf 16443662547) (lf 16443662547)) (lf 3162451))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 1826967) (lf 16643981358) (lf 1826967) (lf 1826967)) (node (lf 51132458688581) (lf 15839518828) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315699) (lf 13556596792) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268778631) (lf 10939990040) (lf 10268778631) (lf 10268778631)) (node (lf 92487031319406406334308386) (lf 981896874993221678) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16376283284) (lf 1062926485121433612) (lf 16376283284) (lf 16376283284)) (node (lf 140754200477928) (lf 15570108508) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14161207443) (lf 1116976278524854288) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 666607518017028104) (lf 66524279136309) (lf 66524279136309)) (node (lf 876579) (lf 1044916484390191124) (lf 876579) (lf 876579)) (lf 1153058960071049438)) (node (node (lf 1269787) (lf 9150566928849641881624) (lf 1269787) (lf 1269787)) (node (lf 15369609413) (lf 1004410480452206634) (lf 15369609413) (lf 15369609413)) (node (lf 15638241481) (lf 15838576676) (lf 15638241481) (lf 15638241481)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (node (lf 130305886871749) (lf 9127100424) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028083) (lf 909830484996472892) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 12080144436) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 8265105215404137693238) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 103363488743436) (lf 51133398278219) (lf 51133398278219)) (lf 16846250171)) (node (node (lf 86321931657363) (lf 16643981328) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399583387) (lf 14966423564) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 882796790993436708) (lf 1990819) (lf 1990819)) (lf 3195139)) (node (node (lf 14698373275) (lf 136349911810076) (lf 14698373275) (lf 14698373275)) (node (lf 113812943986823) (lf 97862910967858) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 108862791794726) (lf 16846250187) (lf 16846250187)) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 138551887888456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165199) (lf 1044909887320424456) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 111063828348996) (lf 2023543) (lf 2023543))) (node (node (lf 918820095354028164) (lf 14362632278) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325524299813) (lf 9298140907827865796680) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398229021) (lf 8707773006888699510796) (lf 51133398229021) (lf 51133398229021)) (lf 114852675792886373586534460)) (node (node (lf 1677910023) (lf 1135030259721961488) (lf 1677910023) (lf 1677910023)) (node (lf 16980091067) (lf 1004418175557320724) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 108856349229092) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 103914386186389) (lf 7600977378459460927516) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595147973) (lf 909834883244310596) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598604) (lf 97862709346354) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178813))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 136354072559706) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470404365078690807826) (lf 129751499767816) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 9003074065242245660740) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 7516569635) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 8265123242996786741326) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827035) (lf 81370034765844) (lf 1827035) (lf 1827035)) (lf 1056863)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 122609103093796) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 107758314094628) (lf 16040911015) (lf 16040911015)) (lf 3375389)) (node (node (lf 221207) (lf 9298140883638609985564) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 13556768842) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723052) (lf 127555295051826) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3162443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 109963242962996) (lf 2214830105) (lf 2214830105)) (node (lf 51132458688525) (lf 5460866824533992112136) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867123) (lf 15570108472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13490135177) (lf 10940022812) (lf 13490135177) (lf 13490135177)) (node (lf 100617462112403) (lf 8264961099116549947444) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 6936777489418304241676) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 134155988795496) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 1134992876326060048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058262908980) (lf 945830694914506760) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1925349) (lf 107762072190996) (lf 1925349) (lf 1925349)) (lf 8658067553)) (node (node (lf 6107144219) (lf 1116976278525575192) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 11409285162) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 134148203970596) (lf 8255283307) (lf 8255283307)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 109963645616186) (lf 417827) (lf 417827)) (node (lf 13758931085) (lf 7231871349203642138632) (lf 13758931085) (lf 13758931085)) (node (lf 139104664576181) (lf 127555966140476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834773) (lf 9298059835337991585850) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 9002857861673805905932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727732084845)) (node (node (lf 12147925139) (lf 1116992771199516688) (lf 12147925139) (lf 12147925139)) (node (lf 1126003273486450842) (lf 81370236092436) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7852597349) (lf 882798990016725028) (lf 7852597349) (lf 7852597349)) (lf 3260675)) (node (node (lf 51129237069837) (lf 7527082315773431414812) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393151111) (lf 122609640030264) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 11408965674) (lf 1941613) (lf 1941613)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 13691125836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214409) (lf 7305793433487435923464) (lf 13893214409) (lf 13893214409)) (node (lf 7986896951) (lf 9002920942854914785348) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 7896134317226884448332) (lf 134702859460787) (lf 134702859460787)) (node (lf 68725987057693) (lf 134149814779916) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719085)) (node (node (lf 5838659603) (lf 8264843990133075312664) (lf 5838659603) (lf 5838659603)) (node (lf 16980091061) (lf 122605479362580) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 127550328602660) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 103914654638221) (lf 9150503880653881835548) (lf 103914654638221) (lf 103914654638221)) (node (lf 15638012101) (lf 13154115652) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 103366038880306) (lf 7584211047) (lf 7584211047)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 138553498501216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309215443) (lf 1098953083654471688) (lf 16309215443) (lf 16309215443)) (node (lf 66528440295481) (lf 127556637229126) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1204243) (lf 963877534721294388) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 9298167932724164952142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922204) (lf 6567788569145960087572) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 974943)) (node (node (lf 31337759285257) (lf 810731499300438040) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1826852) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 13288128548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522845)) (node (node (lf 778263) (lf 1134992876326748188) (lf 778263) (lf 778263)) (node (lf 113813212455051) (lf 1062960569982378058) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 12616958008) (lf 7852679251) (lf 7852679251)) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (node (lf 6509830169) (lf 119858847760436) (lf 6509830169) (lf 6509830169)) (node (lf 59928551661581) (lf 76974940848136) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528306044981) (lf 1062977062656868408) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2885787659) (lf 900809546141335580) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 8043699249423435006004) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 846753699786588172) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 9003074085033454960744) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496389) (lf 12482723856) (lf 15944596496389) (lf 15944596496389)) (node (lf 32439015923739) (lf 1044909887320743944) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 108861583835156) (lf 1925351) (lf 1925351)) (lf 17249050873)) (node (node (lf 10537361555) (lf 102265050841116) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 1044928579018416170) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266859) (lf 93469628776486) (lf 8255266859) (lf 8255266859)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 1315079680977813508) (lf 12483166266) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1695823) (lf 7231925392399170682888) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 1062952873400959036) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944059559941) (lf 13422362691) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412501) (lf 8265060189303468556360) (lf 64324987412501) (lf 64324987412501)) (node (lf 999919527894007962) (lf 8560172032700990390284) (lf 999919527894007962) (lf 999919527894007962)) (lf 68727329366109)) (node (node (lf 12147957909) (lf 963883575726948368) (lf 12147957909) (lf 12147957909)) (node (lf 33539064504349) (lf 801722103908155412) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 882803388063301668) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 51131384569869) (lf 8264961085922410414108) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 127550328922168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429734148749317144652) (lf 107763548586026) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3211577))) (node (node (node (lf 1543577607) (lf 3342709) (lf 1543577607) (lf 1543577607)) (node (lf 1908873) (lf 13825343566) (lf 1908873) (lf 1908873)) (node (lf 13826097352) (lf 8707745983091911983112) (lf 13826097352) (lf 13826097352)) (node (lf 16712130791) (lf 127556503011396) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 917571) (lf 5301739535) (lf 5301739535)) (node (lf 134153036538034) (lf 9298122895628379537484) (lf 134153036538034) (lf 134153036538034)) (node (lf 12839492374438441861148) (lf 8707908114877520871436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153060609606975724)) (node (node (lf 12282175639) (lf 98966247473176) (lf 12282175639) (lf 12282175639)) (node (lf 516155) (lf 1099000914557960212) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 12616957988) (lf 7047274535) (lf 7047274535)) (lf 3490065)) (node (node (lf 846764701413228692) (lf 8265069172313467502620) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1044945627757707400) (lf 1044942872669577284) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 7453367409167124955186) (lf 7449731119) (lf 7449731119)) (lf 3293509))) (node (node (node (lf 40133315338247) (lf 1335363) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026049810447) (lf 819754091852234798) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309182611) (lf 81373255860236) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710259515448) (lf 13556744266) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 1008916278633300040) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 9150593986731289870426) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585337444088922144) (lf 7231925398996240449556) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2105591)) (node (node (lf 84122774184073) (lf 8043591147639215128600) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 127558314950692) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 111056849027108) (lf 66528037642313) (lf 66528037642313)) (lf 3490079)) (node (node (lf 1319067) (lf 12482723886) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 1044950569250971730) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 909834881834975288) (lf 7718199347) (lf 7718199347)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 15100813469) (lf 138550545711156) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601103884) (lf 801715503818375176) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724936103172250681396) (lf 8560172059089269456956) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9597722763) (lf 1335342) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 8265123228703135580212) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951382) (lf 76971988418572) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980598971)) (node (node (lf 10182836931263069331474) (lf 14362001424) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124558541550600218) (lf 122604942196748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 129752305074196) (lf 1990891) (lf 1990891)) (lf 2105593)) (node (node (lf 12550627475) (lf 117658213859356) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 1004410480989077554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 882796790993584166) (lf 15906726091) (lf 15906726091)) (lf 3359023))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 113263120072776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198023) (lf 9002812823478508863496) (lf 13893198023) (lf 13893198023)) (node (lf 139104664461493) (lf 108864805060676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887797112474035109892) (lf 13690830915) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638464533) (lf 8265069196502723313736) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817037) (lf 9002902897670079692812) (lf 53332555817037) (lf 53332555817037)) (lf 114852675792889672658419804)) (node (node (lf 12147925125) (lf 1008926169741606928) (lf 12147925125) (lf 12147925125)) (node (lf 11658900734477227950108) (lf 1004410478975811604) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6778560549) (lf 1044932977064558628) (lf 6778560549) (lf 6778560549)) (lf 3178761)) (node (node (lf 85837127663781805736280076) (lf 7896107269240841109532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 909830485197799484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930598604) (lf 134151828045866) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 58827831894059) (lf 14362214486) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 111059801817096) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1062957271447470148) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 16912449571) (lf 13892706439) (lf 13892706439)) (node (lf 134153036538004) (lf 9150593979034708475980) (lf 134153036538004) (lf 134153036538004)) (node (lf 778331) (lf 846758097832935444) (lf 778331) (lf 778331)) (lf 1139548161054703804)) (node (node (lf 12282159239) (lf 112160387203096) (lf 12282159239) (lf 12282159239)) (node (lf 2105533) (lf 122608163455012) (lf 2105533) (lf 2105533)) (node (lf 16577798375) (lf 1098981670956531748) (lf 16577798375) (lf 16577798375)) (lf 3293461)) (node (node (lf 270363) (lf 9298122869240100470812) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 13288333382) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 108863597101106) (lf 62129856946281) (lf 62129856946281)) (lf 3227975))) (node (node (node (lf 9740205138888510980100) (lf 102265520603152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 1116992771199516718) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 945832893064970252) (lf 16443400341) (lf 16443400341)) (node (lf 1153058410315284712) (lf 1044946171204436042) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10403094675) (lf 10200743952) (lf 10403094675) (lf 10403094675)) (node (lf 135252212596886) (lf 1135030259722092640) (lf 135252212596886) (lf 135252212596886)) (node (lf 942181) (lf 801722103706828820) (lf 942181) (lf 942181)) (lf 2056431)) (node (node (lf 87971199107220) (lf 819738702581776408) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940559313576148996) (lf 909818390569893926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016103) (lf 1044950569250865188) (lf 16712016103) (lf 16712016103)) (lf 3227941)) (node (node (lf 1269911) (lf 14362001454) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 1826908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 1098986069003108408) (lf 16443662515) (lf 16443662515)) (lf 3195219))))))
set_option maxRecDepth 524288 in
private def p28618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c136402f8282008c062400981fe03f41054007819e035c03c807b01aa06e40048597000e00d4217836f006600bc06680c90142029413382a5071a0cfc2588b31078a17242e1859b089a116438c821f09f112c61b7838d01920294066848103a20f142e485c30b3a166c36d86fb0e32113422c433f96f233ac6bd848103a211f40998d951aba09bc6c68d81096e1aec2538988854b00d4019852b0a92152c6758d9503a235746c686bb0a9e3542133c42f04ce0a9419f8eb919d10cfe23e813306de0e3475c83c516ee35e46c58d7f0b8612dc253859b089a260a152c2671d723642133c5450a923642003c597006e00d4019802f000e000c5b18ce11ad610c406680c90b9207140e581d101460294356820b1aaa34bc6b1859909f635a42ca85c30b3a166c25886cf0e0e1b7c17c8e091a6e3514152831504ce1e4c39287c7067d1b7e03982588b2b00dc01a852b0a8e35b46a2854f8ce60af431288510e521edc18844fb8b9200dc01a8b630a82170c28b859d0b3613ec36787070cf6162c12983cb1a4e3b4c6b044fb8a8212c62e485c30b3a1c6c36d42458af63afc3c340098372035403d807901ae033c2cb8245001212c4727842f006a00cc039802f0192028c66c84fb19c632143ca87dc89f70f144ae821b030912c61228009085e00bc066813312a900262968037006a00cc017800900062d8c6708eb7080a109475a8d670b220f943f387e90e4a1ca44198837109e1e243ee873b190a349c6b0823106e201bc2b68e9f0f5607140e580c10f21091601a8033005e0914258873d19d112c61228035005e10bc24080cd01920744052873d0b5e09bc6c98d8b1ab635e435c840d14a509be36f86f50dc1091601b80351ad226ac1378eb7080a00d401b84251d6a16543f487290f121f9c392884f0b22359c6b4803319c2001c0008ed3048e09146b084fb0a06153c17083cb0b1619a46a282e31a6e38246b687ef0d6e187412d82bd096207446aa4e09846a0b44704426f806a00dc6b4826f1357094c693426f806e00d46b485430a561454289850f1d6e10142128eb50b2a1fa439487890b2200cc6708b63005e001c0008ed3048a358417083cb0fde096c051826f0962066c0e5820b1d5203f40368ead02c91fbe01b80350066338469787ef1aaa07444d54eb7806e00d401780c9014602946b38d2f1ac6103475b8ecb0b2b002400185948f2b1ca43ca8eb68f233ab410547378e6e1e42769c009000e00042ad8247073e1e3c3f1c81b0fc53b4637985e910da3b3e43788409d9b218c3f34ec98e4a1f6a39dc0070002155c12342b1800e0014158873a9d7f218c41941b98372165c2178ec884c3218c3c941b98b2e06ac01b8035005e06e46b58431019906e601a80370372349c2cb8261035601ec06b80cf0012000c2968ec9080a109475a8d670b220f943f387e90e4a1ca44198837109e1f746428d6106e201bc2b68e9f0f571eac6b68ebf006e00d40198ce116c600bc6aa80c505a6008c050814102b20d7410547ab8a5a1adc3d586731a893b260d58597005e033275fc6bd0b713ade00380030b26098a727c02f085e0332643c15904151fbe00480070006098c3c9879b0e4a1cd441b87ef0b720f9435c8e4e90071cc44014c858012000463fc555073d210e39488348f5715ec281861a84c306e406b82608e7b151475c426184c206ac01b8035005e03342178d2704a635a239dc3150be20a2a39cc7310f55106e39487dc837306ac01b8035005e06e420d8597806a00c464045958b220f92258c037006a00bc130841b819a0314051842f1a5d098601b8035006200cc0178009000a000c75f8c7118f632141b783cf071a11f42408405084210b463f8c83191231f464385ef094e16441f2846b03e31fac42c88008373035403d81f303e207a40f18037006200cc003800300023adc2ab82470f0e1e243928729102220cc3ca87ff04c6098427e85050b2616542cb85990af215ec38885e71082210c423873d0e721cec406886d0ed21fcc41186f3037206ec20d8649067612c275bc1ab01aa035c7648037006a00bc004800700063adc0668599080a098c1f28ecb9d821e6a764c037006a00c4019802f0012000c75f8c7118f632141b783cf071a12042028421085a320c6448c7d190e14d435b859907ca3b1e2dc8ec58fce218c41b4ec38e1a17a275cc36f079e10bc1c644b19d7213dc25884d29d831cd43f74ebf98f615146424ebd90c61e1a3d4c7a91d7721643cb4eb9801200142344eb7819a03140528eb5885e358a759c0ed1d63208c757c8490ea93ab60ae8161005917262e4850f0b893aae0af815b00593aa60aa815300593a9e06a80ea9d4b174c38a84df01aa086427a881d10461cf439d880d0eaa211c25780e90822179a751c23104d13a7e1db844f0771382608085ff053937de6fb8dfb081638226fbc40f082a37da74ec21b02ae060a70cc4171c31385670a82c71a993a6e1de83c318b5374e114823a9a83350474d8e9f1abe0a9c6e94d419d3a0af415282b91a813a8637a819b065d3a7e15582c11a693a6e74d8e9d9d3a0ac41638d329d3b354c1568dcc9d37350c6e082b51be53076033806b04150dee1b3837a981f3a6c6078031006a31c2607ce9b183a00ec6074e9b806600e401f8c109d333a6466684151d113a6620b84131991) (ReplayFast.packedGroup 6 0x144c286806f1d3d01ee3e88729106a01ea342c6890dee1a121c9c0351a950ac615885130a1e0e4c1b383691bf23804210843f07fd0e4e1588053188a14ac289850f072637e46a5842107fe374c3bd87250fb6321421f83c11c0119ae6ae877e87270e4c52983770ae2108c2a643c98af601fc040866b042a052c2488173100e21bc3b043938562014c62283c307261f3c39287db0a26143c64283fe872714ac1bf42b180a6311429580a5193a00c41588df906ce0f0c1bf8053188a029464e80310a561f5c39a87831ba6352a158c053188a029464e8031015e36bc5298e130a5615246a58e110b26374c3bf872d1072383411dc6b7083216e2029ca531c26145428985110a1a014c00d8023012608ec28185050a1217bc2f88e0b1b8a0ac46fc8d4b0726381c05780a51b5e327401d87e70ef61c943c3879304ca09441898da105420b84124805d1c020f241db8497092a0c021c9c053056237e41c2859685633834029839306ee0ac43ee49ab9d921f3a3eeca530ae215321c9c415080e336211dc393047638442a48df900a635ec0528e070ebb101c706439384763844158c52b00a615246fc839306f21f5c39a87831a960ac46e9423b8476352a1bcc36706f108ee2d7805314a615c42a6823b07a2165a398c83710c620aa11dce07047609446d0423b80a6029464e803b015e36bc2c985710b5e294c2a68229003614ac289850d0aae374c3bd87251056142c1b48e01079226aa029ca531c2614ac28a851300a6352c3ee875d1bf215240248e11005a3adc682803f1d7209446d0873104753ae62f785f11c1604346e24eb794a6384c0298d4b0fba1454289875d1bf2012401681011b8a17c429585491c221cc411cc22904713ad6114803b047d1cc63c0873110a62ddc31147dd8a2a144c16582b51a0a3714023810100591d763ee875d008a35ee64e84151c191d7675a87830e6a1f5c3c087310eba352c021836700a614ac28a8513005a03bc6bd8d0506fe04841dd8167012135ee07787830e6a1f5c3bd87250ffa0d9c5298e130a5604040818dc51c1617c4234837f091e35ea75acd4b008608a4295823c9b1b011406447dd9a96010c1b3822914a6384c2958d8d008e341416587dd0fae1cd43c1823c9b1b352c021822900a6294c709852b0a2a144c0168d810fae1cd43c1823d05960ad46c68d049c9f08a4163823e9b1b04046e24d8186ce0e026bfc5930b6d35ee289850d07760ef41db8e009a6f08840bf4d2f843605fa214c1d10189014e2148d4b007632741588e1100a634dc6f742b18a92352c0218df880a734bc6d7842900ca38042aa80631b42014c00e8d4b0b26000c1158a531c2614ac28a8511058e08e43bd87250f0e1e4c3d3824904ca0ac41708313054237126bcc0c5038a072c1054d5d90b220e2214c42900c608ec6d04d3780c2017c0088bb51a6d35560e780c49a6f03140e781c9041508ee115852b047510a600e805300ca380469b8df90a9238443bd872510561e4c3c380631b4208ac2aa83690022294c709852b0a2a144412482e11a5e36bc2c9850b0be23714150831304ca025c04e8c9d1c0e10a40644d378f061cd43eb83690a560ef41bf4d2f8a1e14541364a538a8e38445298d4b0a9637e4675c0430fcd0e4e1dd839299d31f5c39a8ce38f06374a66cce07014a3272642c437087e38042aa805b073d294e3c187350fae352c2a58df900860d9c2958a531c0e10241c04a539a96152c6fc804306ce150c707852b0a2614341bf83bb077a0f0c7008c45087e01941da47e78a56374a283c66502c60bfa1c9c3931c0e32143eb87350f0614ac529439399c60d9c295850d0126009c00d8cd90f9e1f4c3eb87250e5a1cd43f3882b10721e0c2838e0f0a82150c6a58e111c2608a42c885b9047e0f9430884370a160ed41c98e008a0f338c66c87d70e6a1e0c3e787250fce0d9c295850d0126009c00d8013176a0ef41e18e01188a0ed41db843701ba0f9428385990b2236bc70880ab0a8e352c709809102b208f410582cb02f23412671cbb5007a010401b8c9d1a0a31143f7c0a10fdd33661b3852b070132161b3852b014a327401e838096f31f9c43187ce96ef1adc7064a53814a327401e80af1b5e08b411dc23b1a9526ae21f83b48b2f15247088d4b0126165c68289ab193a10442a48e110b220dac2a58e130a5611f47068e0b0d6e129c07e8ec507cd26ae6a585971a0a1524708859106d608a42958093176a02843f78c45006a11f411d8e0d1c161dec20684a70e4a1f9c1f345978a9238442a58e13012608a401f8597193a10bc3ca877b0e4a1f9c4d5840d1c1926ae2c8836b07ca260e21b84568b2f152470885910126165a430c7e710c61dea428c03d045a14fc11d47ef8036004c04f80910fd305e40bb820a8fbb14ec02083808f8f181c354829e8f5703dc09147958a7a0b2c11f47918cca058c24f4789842607d4279877110de207239dc1230dc31e0436fc83f0eb9165e29c803b04520dac20885971c260b2c11f877b0efe1c9439687e70e9620e41f380bf0b721324706459786d611ec7058e0d094e06cc20783e70b2b02fc3f388630e91153e33d867d0e0d13ee026838c896319e419fc765104e2182152c3590292192c17886790f5e21bc42d42678d3a12e20dcc0a3018903f62c8840d0b7101ee281857a8067)) (q (ReplayFast.packedGroup 6 0x205641f88148f9320fc3e447b9907e1ee2409c85910251fae42c87ea8e9721643a547b790ca1eda285c8630a151c8e43187228ffb218c3fe46f390ea1bca417c8730de520ae43886f28ef321b4379450b9056142a3bbc8310a151dd6417850a83eb1ddc0fa47738eea07d23b8c77903e91da63b981f48e671dc40fa400f8e66003a397c72f001d1cae395800e8e4f1c9c00747238e46003a27ac21309ba13d440f88690ed206340de88670d221b0c40e886f0f760adc18ec35706390c7e1ab831e895b137c256449189c21242249c4e1092510f6271843c87c70dac1f143e786d60f9a1f0c36b07c111ae1b6846a89e7137427944ef89ba13ba278c4dd09e13c961198f249e47139c791426789ce099a27cc4e509f13c1e37f8f069dd713a47754f3984323b52771c5991dc52ece1b98bb2990b0dcc6424d7b8c1235ea79bc5391d693cd610f87308f8f08d43e3473586ae1cd21e4c36907911ca61b7872889f70dbc27d476189ce1d82226c4eb089909a6119826884db08cc136426b846609aa1c6c36f071912d627384b488070dcc20143fd86e60ff21fdc37307f5093e118824e9d47029c7514299846a0a6214ec235053911e61ba8478876f0dc41db44a389d2128a250c4e90941127e274849e854308d4150429b846a0a6a14fc235053d09c6119827087730dc41dc43b586e20ed21d8c37107610ece1b883b287ff0dcc1ff440186e6100224dc4e909351276274849c897b139c25e44b989ce12e225bc4e7096d12ee27384ba9e430dc4790479189d21e420eec23503b91cf6026873c9e67150c3224f3182e63cbe410876390be1d8a796c04106fd3cae28c86448f63217c3d84f279e4e1882794c62106fe3c9e3eb88549e4b029c1364f23834a099a031c06300de0f5a790c06f0ada0ee278fc2350d3e1a64150437f86ce0dfa78ec65b02ae0bfa78dc18d03793c661098829037a1dbe3e6876e9e2f1a7c19644f789ba13da78ac15705f53c4e33a8f119042217642f885c9e1f1bdc37e86d69e1b13a433083a909413c2e02581b889f3088c27c4f098b26025c285826310621e763e5879c9e0f1be42cd86dc9e0b15ac2b38706851308bc1444f03843605ea780c69f065d3bfe38d83628e8b206c3a24ecf84420d3c1b1479f9d9e1e7a39bc0d504f517ce2ac85f305d6142c124873710613bf634f83309df7066c0ec4ef98e1618543614ef78a6215ea77ac22d012e0992779c3d7088a0ee2661ccc31cae0f0471f4ef19d3e0f5a661c3c3077e39ba65ccc9d02de31da658ccb1197232d42048cd2997332c466184071971331e1e1853106fd330e2068cb1998e330c2098cb09ddf1bf437a86869ddb1c343614eeb82b2127a72fc40f0816397a774c03d07013b9e0fb81ff02f93b962fd85ff06593b8e116809d04c93b862fe8484870314dc1c047d790361f5a76fc1f703fe060a3afc81b0ebd3b762a386d50c893b6e209841518353b6628b85190d5520b6390822506c51e5e38d86dc8eab086438a84dd0ba60d6c06a8313103a208c43788490ee21e7c4368755108e3b5c13d80e901d6179c2f4825b0aae016404b80310b2614b4132879b0f2e206c42c8733105a1e2c007850b0492053432781f50de6061c34583309daf174c1ad80d504f13b5626e871509e93b4e29a80351c9d3b2e29a86b90b713afe29c8593045a025c75a826304c21dea75cc7dd0e2e1c1a75bc37109d613a41dc4e67813a098a3d3c8630f4d06160c2853d0a72399a0c2cd6b0a6a35b20c0c18103f206126bdc10d08f10bbe1ac82ee99d70ac43e84cd9806e0df2642c0a507f92ece0ce819907f92dde437879e94a7137427a81bb1497207c41cc8690ed120d6110882582b2060a3f3c5e91d9e1fd23eec69b0d3214a23edc4c3149503362d185dc8197032c00980cc8f271a7436e47878ba617a23b0c6a108e612e23a0c82710491a260ab86888e6b1a5c0ca831c8e63139427c472d89ce1aa43834729809e0e32392c57d0cfd171631986da83bb1824086829c83b7076c0fb81dc8b2f142c39885b8847b14cc11e43c98ab601741d0439380fe0e2e3be82b190ca1d02029c2b10f061cd43eb80531c1e15146fc83671a96010c295838100a6383c2a28df90a8238441c2c4131c190ac60298e0f0a8a37e46758d4a80a715c4029825900a631141c982b11c0e352c29583c90a9238446e9877f0e5a20e42c88a531c260e1c1c2838b0b2e2ddc2dc8411019232721e4c053188a352c114839314a6384c29585150a2237e41e485c5047a0a8c16582c7056a34146f78dc502020a7c14e832102c636bc4288c9d009607440a086898442060a2e2c053188a37e41e183930562381c1b5852b0e490f260298c451bf20f0c2b88a530a9a0e4c1588e0706d614ac289850d07921a2403783b9088a1714392c7830e6a1f5c1bf45c580a631146a582290726294c709852b0a2a14442878bb5047a0a8c16582c7056a17146828def1b8a1b343698101053a0bd4383468980a631146fc83c307260ac4703836b0a561ca439286888e531f3c1bf468980a63114700805b0ae20f5c6fc83c307260ac4703836b0fb6260c63f43c980a631146fc83c314a6352c11483930562381c1b58e130a562ecc202868906fa38043e787d10fae155402d87250e521cd43ed8741106a1e0c1d0823d05960f2422f84828d13) (ReplayFast.packedGroup 6 0x1ed441450519d5600b414782fea09f17442f34e8186123a02178c3090292192c178504d836a06dc63b504ba09229a426189a8a093130426789a08947058c25149538982254a823c68f1e75411610b81749f23192433b4a258292052c5124e8182923e42724ccb110be392420b8e80820f042c083820aa08716d453a49e78996133425f89e6a083063418f503f88da126a74cce991ca93e4638982171f2140f60cd820aa077066c1985039833a0fc425d4fc780fa3f1a81bc21d1dfd3d7e0cc80dd1ebd3fee0a88ffaa06b162c12c5033839a0022818c2a320163502817c5a104d93dde34b8f76a05b3fe40d3886b06613c961008f2506613f36108870d01763f32814c0bb205140ae06b9029842221d4813ceb101d1355638a82191aa94096095813500593f167e280e8a04708647c3cf8701d5408602280c4a03f11b424f4ea589ba052c75284f6a03b151c322501b80b2092280cc119041e06f280bc21310e91d960ba87650f651db63b681bc8f8f1bf43e382fea02b011c0485013887640463fb8822a01f09fc39a500d84fe0c72800c1512001402e0808298a013058c250500782b21282802c4f320073ca4361500189c20d5c329827f05de1ed43794f3b8e1e3cea7ffc6fd09713ff61ba8373096d11d60ce812d08ea075421284b6998f07fc0aa81531ec23e3c6634ffb8ca60bba7fcc3f31fef069425d4eb39d66060c0c081351d513ace043808b1d523aca7fac0911fe700740a04ff182a2194c6bc4fef82ae05ec03980ea9fdb1dbc0df476d8eda1f0a7f5c5d304821cda7f4c04b018913d626784f49fcf056463f4fe5811e20d27d6c43d087615547d683e69fc7064418e4fe184ca01647bec00f0f35045608a8f7c9f270c147c94fdf90861f427eec0471d3e00b27edcf2909e53f662b483b69faf055c0bf4fd5890209ba435c26d04d216ac4354fd3901220827a1cf430875203e407881e9fa3035c0744fcf9f160dfa6aac5d101ae35527e6c5b51f493f2e403881d09ed3f260a3814505121ce43974f9f831a3e7a0cbc197033200b27cfc33b1f3d3f1e0a481749f8b3abc3b94fc3843604cc0bf4fc1843604cc77381d29f7f120421a4865832a1a5c4324fbd8dee1bf436e4fbb8e9e20f27dcc65d0e0d0f6e1ed8fb78bae10ea301c6030e0d3ed62eb82789df7087477d4fb38af63ec6421877c9f5f1d0427b4fad9d821dd27d5c6a706613ea623684b90dfa127a7d3c7190e613e9606a85d31aa93d0e7a180e88b6f0cec2db4fa38e1e13ca7d0c69f0f2d3e7e348831e9f3b16841354c8789d2321a7cdc69d1ee53e660988127005920ae415880909253e5e03e80ea9f2b04cc0c04f4b9e96179a7c9c21900fa3e4627b8f2f02e93e3e061813b03a93e3611f8f8b8f0a1f627c4c07d01da3e1e75884f69f0b2ddc3a844af8d2e0f6c2574f839d560c027c0c0db0879213642680e89eff1aa425e4f7d831206f2328c3910bab194c0a884928b6f1a440c68357099e1c3c10984dd103a207c3dd8839107e0c7c18e81bd037e1b14361886d012e164c2f880f5017616dc41b82610f4e142c13182890ca217543bc4f538ba23d4a7bdc04b018d0a5e351819f052e0cca435c1a709751dbe3b7886a9ef30e0c2414f77832a12ba7bac15706013dce0ce84ba9ee311b425a4f6f8ba210ea7b6c56d076d3dae0c784c90d1e12ba7b4c6d509193d9e29c8f659e6e3d8e33585b89ec3086c09981d49ebf0fbc0584f5d909617a27adc3eb0bd7069c35484ba8bcb17ac37285e49eb302cc1ec84349eaf16f431e86d69eab1d043d24f5381ae10ea7a8ceaf01d53d3e0df8a4b09e53d3634e84ba9e973d1c27b4f4989e63d1e3a0884a9e8b21340754f438fea1d427a0c84d0bd13cfe40187d49e7b08140c14f3b89e61b14794c83f103d3c2679c8ee99d6203aa759c02d025605fa752c73310393a7e02f80610415399e00787749cbf3acc79c4d7983ea20ba6aac0e90bce21363ac884c99b314ec7944cc7818200b263fc3a50941294e06b80ea90eb1c3c439c4cf09e521c63e2882890df0434304829e90db1b0c29a86c490d3012c6bc4867845a3c223c4c4dd0f11219625f8ea48be708ac2f948638426294a152c309054908ee29a823a90bf104472f4859882e3ba2429c037198d1cde1ad873687030d9c1c0484986ce3362413c5991ccd206e1b48c7e8f2b00fc3ca423d845208f23fcc0451aa91c9632b87248b8b1c5c2e24033846600ca11bc229046d09e61ad827884cb08b41324263845a098a1f4c36b07d10e6e1b4839a87430da41d042f186b20bc2124c22b0491091e115824684f70d6c13d43e586d60f9211fc229047d0a2e117828a850f08bc14347cd86e23a7a1bec36706f911a61b68468873b0da41ce439f86d20e7a1d1c369074511961b6846488cf0db423344af89be12ba21dc4e308751dc63e687708f8b1f343e247b58f9a1ed23acc7cd0eb107d641381f48edb209c3b647cb904e1fe23abc8270ead1d9641387648f0b1f2c3c2474f8f961d3a3a3c7cb0e8d1eb63e587ac801f206c00748179036205a3a6c81b0e99211e42488468fef21243fb47a390921e8a404c85f101120fe4348866901f21a440747f390d21fca3dec8690f791de643787788e6721bc399480d90de2032403c86f100d1fd643787f48f7721bc3dd47af90de1eba418c83f10a5))) (q (q (ReplayFast.packedGroup 6 0x2cc60181fd04061e745a78b4303aa103c04c8b5f16aa2ef4534847b167e14c401e913d0f9e1f643a780bf036e2d8c59d4a69969e02cc0fe820303aa2d1c25384e509ce268453181b720922cec36a8a68977b026420782a317921ff4598853300762ef43c1874d0fae02fc6c081b7167e2cec23d82cf168e2d9c59c4bc985461dec5988bbd8a663ad25b3c4a722012d8e36a87fd1d9a0d545b18b47094e436c880859916720c8459a4b638daa151c38084e90406139c1ba8d7b22820cca5afc099081e300c296859116be2d1c23d8b3f007a36043e787d90fa63b343a78d5d16c52d7e2c8836b094e436c3f68ecd10061f3c41b910110b22ce459f854b0bfe300c29686fb0e0a03f435686bd16760b3c34386448f3b2ffc601848108fe2d7c5c8879d179214c401e84151b021f643c2885116cd1e762cc8bbd179a129c86d87f10fda1e744019101173e2dcc1898ef4977b16642078531007a36043e78ecd21b633a45b54b738bfe0404168829e96bf12045af8c0717a2300c5de8b7306ce33a442c4bbd86ce21643e98d5d0fb21d3c3e78ecd082e00f4601852d17d202642c88b6387ce02648724b5f88fe12046018bbd16c62dcc5b58b670a6200f420a913d094e02643e787d90ffa1d3c8808b5b0bfe0404168829f06422d7c0db80be977b16842a38c0322aa120423f80b303fa080c27381d922b62f345e48bd5177a129c0db89a0a2b700ec2998ce9227a2ffa674c03b0a6633a28acc5a122af151c8aac6d50b81454e0228090990b139c2758c84a2a301742ad839e93ab129c4ea89d907222702397c8030e5d43a67888678800710242c8880110061fac3ea83e700060e0254bc3cd21d116562ca83e6935f2a644d784c3152d453e89f8482a29b102c6c0514b87a2425a8a4c4e909ce13ac1fe83fb0046147c23c4c85884a3212201c4e709d602bc2d58402a28f17fc14f5145884644b28a1c01b018945062d085c092ef13942738976a27f13a4273912ea207010c881513d882a36024c6c6410db50a4617f8301052209342944989869a075a4a6c94d131a26142678988931b130c264898c9f6b036c7da513b842644e689a84f2a26f1c5479c91359e8e17a2395c74b0e5544ce1dd845aa263040c23c512f86ea35ea896c4e709d644ae2cf83faa1d301941d946c78e1e1b1a7b6c6a9034e0cc24a9c06f1ed9253e7888676929b25344a9894ea1b7026420790e899c71d3467147aba1b60a7a3adc7ab08d61ff43ad5129a1761192893c69d096944962d085c2a24714cc6e9473b858a06c439d823e87ff167c1ff51218b56100288fcfb11ba5091e2ab8059048d443e04c8591221d44762aa83c100b60e7a88dc59107c944662c98ef4a22f0f0473851158d3e1b62889c557203544462aa83c10af5443e20883e489471994251510d8a1e143421f83b500360ffa763c0990b22104476383e4a21700ec01a8c12a21314fc021823ea20f1e9c3bd510181f64402882c53f0086374a881cce91b0144062fb846aa1ff20c441d50fd8e461d6a87dc3cb0b1543e6022809100360322856c045215943de3eb8d80a1eb138423450f38ac2162a853c5410b15215e8538856a1e3144428f85c6a1df016404050ed802a007404847538f621d4a875c593047543a625383e6a1cf0f0486850e5817e132407e50e381320f922bcc5550af1438605f8fbb01f9437e3a48ecd07c943763cd874d2129436e28f8270a1b30b0411f50b184d642c413447698f621da2405c5170b7d1fde3fb880aa1af143428b85c2a1ab040415050d3867e05ca868c05b0101433e28f8644a19b0a6c14c85192197007412750c9812e02f2863c777218b1e146e950c39f9e374a7a1c03707821e0c3eb8849082e10242aa83c100b61dec3c1877d1d921d14421881b010201fc2bc821501ae177c7a150c19f6215e285fc5930a1542f62cc83e49f5f145c1ff47b39f5e1eca85dc8030fc142e62998fb3047942de01a823ca16b14f415a823e87170e2c6e946e181ea0acc37050b38ada01bc12750b18a2e42be00d824ea15b024400d80c6a1570a8c854cf8d1b01429e3c2823ea14b02643c1874d017d0e6e2aa839aa14701941db50a1813a16641f3509f813202fa84ec7811062187284dc10d0c120a8284cc59f0b7d0f4e1e9909780920e32849c237212602f2219c4330719425604b80bea1271d2c3bf46e182421b8411e43a18782155402d83a0a12300fc09086e1047d423e2408682a11b15841db508b8bee03ec234497d84ae1a1a4bbc97912ee13044be5089847e18844188780a10f17c43105085826e05fa54ac5d30bcd2a4e1ab86910ef126b64d68a9506762a4a841c043210333a41bc46038c0e180a362c6910d8941fe01f8236a0fb152c27d507b8dee128283cc6490ce93ede06d8fb6a0ef105c68750039fb61afa43ac4c10d1e1c3c1098875067a400a809c21901ae404c27b46e581ae202c40387f7103a10f4372906099d7016401b808119d60dea83ac21702e61d8c839c82109ed41c60d386a9097141be38b86330d0540163879004a0db1c74341506b8e3a3cd2834c18d20cf1a4418e50658e1e130427950638e3a1cc27e8c2191fa1418610c84f6a0bf052c3248490a0bb1ec43df505b8862172282cc7850eed415e13e860d05b9415679486c6a0a72084411885d108e19e437685e28f6b) (ReplayFast.packedGroup 6 0x1c4c30a9054a35305442485055899e405c19e9054a34f11542e451a594da0c245134f199e3213ca8d1c34305420b6a8d0c6f90e061a028cfc347069e0a7a8cec1f70971466e6878d17077a3472393c149217d0ac615887268f671c4c3d951998c92124a3d9c2170f65465e38a84f6a32b05240b951938e2a13ba2f1c5770bc53a6e0f6843c8f671ecc1784cc399863a6a6b0c3c3078235828c8c5552171463e0218d80a31b192c18486788bc71c542f184f68c87190c1c3854ca3171abc3bc43a38ab60e8a8c1c4090701460607b8468a19300d488583c100b60e4a19fc175067e19da7efc16306013bde72c83bd1ce1338e0849180955b00ec67190c8931f319c72c83bf1ce124be8c184ba83bf21841f341c386420b6a0e0c1c103be070a495c46d20e1241e0f381bc89eb1c3c27a49039dee3f7c1bc4901920e24ac4808307120524ae184830b1255241e4978a1d060a241a4bfc97f143a2a44184897a92ff263c185830712fd263e5568305131d45ce0509172a313012404851878e2643a27e3c1a7066512c632584b11f8d253e30a894f09ed461630a8f909d37319474d8c52a307069c0ce8354a3030c8c14f517d842e45f27c9c1491f2545f632581490e2645f28bfc46d090545f627b882122f71d8c3d8885d217e05cc15b8676a2f31c2c30a8676a2ef1c4c8b7c21709ed450e00891429a8b35148b78c20a2eb1d143cd517383920312017c04b005d0f263c787e307914576009915c9ae730b41df8d72a2e3309c6b283bf1add45be1df8d468c731be438186390b0a1a028b6ca1f0b6a28428b5c391092545a6080829ca2cf00240a051658ce63a42017c1d1005d458e47d8a14a1d343a427b478b8e961e2a8b0c64b0cf1457e78884f6994b217442245e39046211c2f14ca3994a10246514cad881632b28aec01b0121456e091800d017d45561099046a29b02ac13651499212245c19d89288e5f08bc3974ea5842e3a927c4c2151f113d0e29b8f42a08f130482346e1807e1b827e3c2151f8d40b6354902c998f07e466344f5867213d2722c55d1c893ad61098eb499d3086467449d5898627528a2c03b1ba52d9e01f8b66a27b00f48a643fd8a620ff23cac2290f2944ce01e913c87b7036c1ed44af832a12ba896c53f22590abe0af82aea21700d489150698086442a81bc33b20d121661a6903686cf0d9c42c485386ce214a413c22d104d3b3e38d8ecea25b010c1be45518a621542872c53f1799098e04b859304c540263329008a18315742af870687a715141e950bf8c960bba854c4f3202210f2840c19d097141267368e6b094e39a27e5c51b0a26162a1d9c06d07653b760ff81f903a939162cd85410a51390e2b283b480d301a410542af84960c02156c2af19fa0ab467242af858a0abc69d4e419c86391435b8e409d6f180c14f4eb5898613ca72fc813100135ee2ec852899d303548138f38990b035c2e8843c97ab08943908730979b010c8544bc9814609c25dec6f90dfe1b5a5c6c7170cfd2d6e10e8362968718ec3424adf8ba244da4eac18f13a9276610981bc93ab084c0df49c98e263e4247dc713042e3f2c82f446185960adc5ad43fd877a3cb211ecb4306d207f410184e709d615c447d847b15be2c9c5f9823d007204440ea8bff036627544e489d917d2100c1fe912d1722024c603822d083202fc4e589c708c21d224ecc4a7081e272a4eac571047a2ffc0d984e909ce13ac1c1842113aa2fa24e4c4e509d2139c4e489d9097e276a56fc9ef11f715c45c68b4311f62b7c11e8bd10a622c9c5b78c07190a010c5f4840921012e8607b80f517412e6627484e7172b17f423c4b8d97a22d0c47d853100820dfc3ec87850222121427484e706ea35ec5d28b6f056608fa5c4c5ff0c892e1e0e88f0a96cf0afc11f4b638a8e3b7436a851f0b812d7e190835496ab008c00a80c4969f1f8c3c14b35a18208fa39dc03f0e752c0e0e88fe895f700fc0904adf847a2c9c2188a6888671524026843293df1394275842f08b1273e05180c891f70ef45e848498432397a41ec22d0a5a42fa415c29d06651e7641589ee847b08f45b746b18bde188211ec6b1047a301a1fdc023028108f653483fb0076300c2998405047a06ac3ce423d880a0fec01d8c030a6608f43cecce3212908f611e879d07f520ae57d84c315fd1e7660184050b2600ec29984e509d620ac2dc879d08422f546e987830fae44cc1be482b807614cc862883c8f3b139427384c92092298a1fdc23d08062cd42018c03007614cc11484e709d62e543ce914907fa0fec5c6801b0b1a145c1b68eb71712155435a877b0f06142c3eb85ef227a2e642408b868f3b100c6018421172a00ec2998b870d6a1e0c3eb913c8d6b00ec89146b1a28a08f230dc101028115461e18848847b08f45a544db939e130c56f423d8f3a2ffc11e8be90d6211f460186fb0e0a19fc20784db09ce2c0c6058bf3094e2b6c47d861b0aa11ac63ce85531805186e2c8842d180d154e60586731769118623083970e45154625385ef0a5e0dac86d87ed1d8220c440187750c36119423585510aa6155435886b5029e20aa397c36b16ce03ec397423d97a21e745ff8c030a6200f489e87d90f0a302c5b7823d056a453c5d24b4389d213ac5c18f2117c12cfe27484e722612cee080829e94d3139427584588f3b)) (q (ReplayFast.packedGroup 6 0x119a947c3e3251b3b34408528b820600b2944c05b07394a1e184857a8137098404d826503221c8a942c549085a0e327e9c5f70511124e2c883e6847b465c7e9849281b7036c11e52838cb61c1a890c0af224130ae0378c2a9ae3005c01280c8983b30741274d61996632f41de8cca984b30946b08d70985715b41da4c259856308c1de8c24a503198425050898a7a422293fcac707222baa302c6050c021c1a93ec5fb0bf21c1a5dacbb5041549ee32b86550a511b0637586c0979316845e452798e3e49da33fc6590cfd46660a59198a4ef0d345ad52338e3648ca93ac71520c119d638890611042208c42e88470cea1bb42f440858cb21282041c0850002020a09cc1390186076a939c5690e0d488e860858a950717442e98a82a3e7396c9118c689c0b47cc7024b95891a2e5424252358ba6175a83cc577194b174c65290788f3f174c13d879f0bad3ede2e985e70f3e09ea2ebc711246908f62eb8fb7047a09ea74dc5d10e2215dc2f488451096202474d52618aee49820bdc15702f540d6118851d0a2a40d274dc7cb1d3519e62bb8678a4e304cc0eb48b9916a22e4016526f8bfe0a82936c50d0a2e1702930d2610bd1329665285e8a4d716742e052698c6609ba933c34f24c549961128fa6a46f1c4491b52638c8209ba11ec7cb0f49049611e8c02823f0494002811ea2771c5489d4e739d1e0f04739525d86e249724f4caf515fe13244f45261994a19d26c8c53f1b2148fe2d7923ea4771a7c91d446f8cba11ba393c3090e4d458632e91609f03175c7c052318a7245128e6c6a1239946ee32e91ba9fbf19947ef50398d4a40e27e4c1491f913bc69188ef09de748c4779523da47a465a92fc1370919390e2228e42a4bb1594294525b8e2613ca715ce551992102c73b4adb842e38aa26dc4db15b517762ae85dca4b30e94804525789a61f4e40987d2896702b425981a8954f05240a58aa69e931c547a485e6872714cc1e0805b072549562b284450bb913c610b84f0a49f10b492750bd813a42f2929cf2307fd49461a78efea49f15247974e6780ba399a7e7d1090a7e010c7e7524d8a76364a7c5d1091f1644b274bc5331d2d364629b85311b21492e29985390a7e398a4c6c34f131949262f88622a48f17bc31151398e2a44e2225cce502de352a1c9c035072608fa066c44b01994916687816f1bf1490e7548182a127025c84952418a7208fa91fc537030948f638a9134a4770d2c19851dd8612477291cc6410dad48de8cb8577226948d62bb85e893b3063c26189d8955b14cc55650838a7e420a7a3cf470bc93d2e38a8f4aa46718d43404291a3a60a428edcf1723b63c02918c37106de0f5a910c68f031e13242564871a02e21c47cf515f8e06488285fc547171138868dd8e20929f1c4c4a749c98e26457c4e44f4f83fe08140588ea89c9b42fc0f3831c9c9306747b04cb184323d3a42fccb11c92217c20c84151c993be67948ef89e9f02ec2668f4ea45f0174124522d827a076a439c70b10e548ae1858906a45307e4398476f867a1dba913c59b0b7d48966818dc10566350a8f9cc49077e37fa1d7c28d23e60cba1d1c05d074501c61d78070a4470efc7395221888a401a1c5c38b010135ee3818d7b0bb5487e0818482a43b21bc5b98484a4370e9c03849b9867226e290cc1f90601485e672803b18ed48567008e0f077a37e2662c407082a33127edc4cf1fb5484e021803f1a1d0ee62b283b89e7716d479d52118bfe0a72828c2af20a1483e72d82b51bb148367178e1b0786312a905c543239d48262a291cea40714349015207803e006c008824b1d5601c28e2ce6d1d0e0f0463151bda38a46f2902c5571b4d3bce779856507ad480e28785dca40313442648ad8a3ff028404f820aa3fb004400980e0a3f7042419182989d3719241c88e9b092547e62d2826ca3ef02ac10551939e8e464a8fac08f23c147ce0ff82fe98cb19cc63251f18786305a8f7c6731d1547b638591eb899613ca8f4c01b07691dbe34784c9031e1dba8f3c4c3031e1e228f2c30914ed478e2d2826aa2f70524325917aa3c304dc0c051df8a32147c2ee476f837a1dbc77c51dd8292192c869514d865a453419751db834609b2483c70f0232133c483446f88de127a133c1ff04cd47661c1848ca3af012c0a051d58b3617028e9c231046a0bf28e8c6ff0df21b6a483c20f09e6208440f87631072241c0b9476da06e0cec0c6876ca39f15742c54f2f8b36170a6bdc3a522c1176e2ed8d7a85270a4c1974e2b9e5e05c2710d1c50a5132b67158cad1c4147362399080a39738446fc84171939472637c87030c561a028e3c49f093605841da51c586ea0dc424d51c3846a0dd43048528a3831be4381807f8b121a1a02ac05500fd222e443888b0a51237646d88dd0a51234646688d10a5146fe34b8195095935c66b883bf1ad146f675684a0a37711bc77550779a3e41dc63b516188de126a277c70f09dd43a6070820a83c3192c8b0827f21d2216c0f087af217d13be26584eea373056480f51b7883232ca8dac217029213c28d9c68f031e1b0c3b781bc9fb73f6c362472b8e5602fa869d0d30ced46c638984f6a35f02ec4cc51ad943a3a045054f318046007407044f19e6213c2181c163060546ae08c833d202e133c410881f0ec620e40b881e713b11b1e7ed86c6a0ab) (ReplayFast.packedGroup 6 0xdbc1df8df91b4a0b8c6ec850180561494150829d0a4245e438b8f1f0c6a0d2c36d4381801a0b841b78371267a330c89a91710452094c7e5852500560d941b983750a720e0401a83bf1c8e39446fc8da50b220b8c2ad8dd9053a0a8c920877b0a1617bc31d8e5a87030dbc1b8933d198645c429c800d05c2094c292802b18a63114618933b26820b8c61d829d05460e02006c36f06e24cf4661917104a600347358e71131e14049a08c529ce339ac20293329cd700341b8836f267a330c12980270a420dcc1ba8e6b077e391c7288da5245e39543c784a71d8242841368db69cd70dc499e836f001a330c8b8825318a630c499d853f245e43dc3c745018a72009c1b78035077e37e46d2922f1d7a1dec920923116ce0ae46598d0f1606386a006c36f06e24cf4661917104a6316c71f8da70a7e4d142808e7106e20dcc734859106de38fc01b83751cd641240018d810f9e3af4766901b07ce140c006846a8a030dc46d383751cd60dbc71f83731cd24ccc2188e6d197a44cc3e78ebd1d9a406c28090daa68b0dbc1b88e3f06e639a499e85130a42101420485c3131d4d0e2038d82a6830dcc62f840718c54cfe2538d82a67b44d40158021004e006445c533b806e010c61353398dfa1bd4341513586e20dbc1eb85710a4a144c290851b11b24ce422a844f11a221ec4628715226a49d299cc8c10a2614842e1802706de00641b980c910bd44d62e89134a66f129c850522f8ab648ba99ac6fd0db14cce28985210b854cc606a932f843203a2813c219204e13ca991c71d09f24c8a996c33d11c94cae757882309e54ca610c8f48a64f07dc1b15325843a0d4477f532380560dbc00c8375090a120c31d8140a643363c69e82ab1a994c7e2e88f4aa63b056424e531b851a0b5a111c22320c51b1619d86c4a6331c6427c46e586e60dd4893465187221b94328531783fe07e40eb5315833a3ff27dac6ff08991cd67e88f851f6906f60c682130e263ad4410881d103e21743dd88390e6a06f41549313856e3e424c4c21d13114c462da8f488387070c16f530f8a8e170a986c15902fd0ffe21f83fea617055c9838300a613111c8fe53078ad2199485153058d9a49b2981ca350f5e289a980c21309863c6297fc5690cb2428a7d7c4211f5d4bf62cd859d0e0d41160a48309208943a68ff90e8a4570cf491550c38a7e430a97dc2c1057238ca97cc65b20dd433e28790cea49704343c84d918e061be43434d6ba49636446b5852d1ad118c631386310a51430e02190c2a5ef36143398d88a2cb459474652f58e3e4b9224fc6f7093d29fe1828a7ea5e7057424f51158e364452978c1d123ad4bbe1b883a9237614a22fec5fd25554bb66c48d5705a63392975c86f0a0d46c60ac8659093d203e0c7880e8fef08648d844918c92052c2e880d708761fdc24842898be20aac14443038cca0c0a86ed0dd223105ee110817a83c315dc0f0505d8d4e0cca231c33904fe403c82e8ffa86db016c1b68ec90e46118c1d05129a2520e82974c56d0a0e093a8d7d1af123116ae21f8c2a815f02bc2d5826ca21b1464288858a9f5f443421f838d0022004c7d783b4a11317bc84452e78832379233cc6490cf11da60a487690e4d3e9610880bb1f4906fe0c6833b037d4af638f92bc901f084c2618ed5101e12b2770cee10c894a7604c81b7081e02fa2dfc5410b7d3ee62748fb8a517180c1504e4f88160dea3adc32305411cee29e8e4e83c703dc39d82c509fe1d6a076c0472515039e07381e301d9078638a81e09f370d640a487708c27184c2d986be85271a8c1494f479e8e3ce23d7c3390f5d1e4e38f8b5a885706747cd879303ae0764215929ca3ef09a405391f6a5cb196c34352e38ba64b8638a913524e93f4e07d8fd2a20f03ec8838fd2a5bf14cc11c52dd8afe1614294524d8a624932821d04314e14b6e29185150b7d4b6628b850f0b154b5e32d82fea5ab0a3c17d52d38cb63dd2968c19703a5491e04781809f77164c2dc42898aae0b8c2bd88331d7a1e9c124800b0511399e7dd9094845708ac733507d967e120a7c6c42f20f90e067c6838090af14f442b9246a2f315042e046c78e1e1b1a7d8c5492131216e299910b1f6244423d7c30704fe192c34887af10b645e2726c22302fd1ebe3d787bb1c994016267821320094b3e06a8fc49e030d1c78052cd8cb2126a965c6370c5214a2964c2d302fd4b1e2b083b0a573069495c52c58d424aac25d4fed9fda1b0a961c5470b7d4b06350852907ee12ea95fc5fb0bfa420295ec22106c54aee32c8c7e83e307c41f152ab86e6151c95552b9834200b295bc3f1096912c618484b09eff069c7bf46a18d421a9429452b588da2b62959d26d214d4ac629d9132a55f1e1491852ad8abe197429444d587c606cc3f6881509a94aae2cf8528a55311b456852a7807a0f8c1becb7906f94a9627184df013a16641f4528d87c24a3494c52a3814a3632950c783102e1352769ced317754a7e2c98f62a53b029402580c8a16f0b2c85b43e389c6137c1f1529b8bde137c27084649cbf137c27085ef2532397c232529989be137494c4f3f89be13842f78f3f07014a6635b84d29e7f3cfc232529790064a4285dd0bb25210f8627184df0b220f821cdc4e309c20e6a1f1c09907c54a560d992911cbe1352949c1b309a94a4626f84e101ee)))) (q (q (q (ReplayFast.packedGroup 6 0x35446684dd042608d4119832b1e2e22bc0c6825f0d5a08c446a8715226a32c445582e905ca3edc6cd853904fe3d92172d13511560cac38d8715113e174c06a84dd046a08cc78b88af06b60bac64582e51b81322e38a84dd0e6607d442087c30bce0c742d7868b0db90ba644f80d506b608d41188c8b191e0ba47e251718656227c43c888f119a235476b85d30e2a1e945bb874110823ad42f388c90b5e1a743cb516b8c820b5a2f9c4c920310bb617681f4863f0c742f9831ea27b086c9384ffd846a08c418a4373914a236c3d788ae86570cac19cd13511550cae11a832b05aa3ff409e811106e620b447088db111e221c46684cf02920c24278432b914a149c11a80290a2a08cc00b8d410c8a1c7c95e8b5b06c605040fb832b067248941828886a26b08d4118913385fa0bec881c6f7220307e41b150f7846a08c478a45f384be17ca855c2211dfd0dce11a83729ffb08d47fe508b886248b2844c8a5115e0cdc4474339914a238419c88aea0f318cc3424f418e2a17447a08fd0a0af15c42f45049870610d281dc8471d5e08c42e88a530bd2408e0398fcb8ae2096218cc2311f950bae18c82e905d635e27fec63b05ad3f2e2c482588e431c8479a4f87846a33d415a8cdc9ef704dc16d4e03834e380a78dc21f03a9201e37e86f706864c9c197439187221fd4403843d0dda45aa771c3451ed939d632581490ec61ec442e81730e4e19dc738c11120ad0a1e1248503050d39ae197832b0b5200ca725c0a51ef52b2e56589c309922b12715c5570a6615ea115c55b0455380e11a82330d520cca6fac46d2361078e0d881e29bbf14ec1bf4dbd8e2a408a623c3c11be9310e62183bd188d369e1df83c31c053636226845a9983033c2264c5b8e2a30ea618c5d3186130ee06b8f868f6f1edc3be4c31848209ea5e4c71f06c607e447988f584a64b92479c65b060123c61a28b5a91df15dc97148ed9bee327a472c6fd0db5236672e8cb7081e392a158c2b10101232e38885770961231611088c0837b0cdc26181bc91830d1c77f48a98e263ad244ac71120f1224e10b91ec911740ec37a8b5a90f71c0c22647ad849e09623d4c5d3246d1cbe7e78e588dcb0cec78d4525904245da290d11d2331146e195832d03ee1bd41b14513a33e3bfa231c30508c500662fb801888d7086c0e9838183fe05fa1bac5890d090dce09b82d486e300ec844436f817633a21b2c65b0d050c5632d82fc804f1dec17180219d7a48ba00cc0fb062a0a2c3d48ee2801b3b343e7913c8007000c1dd800d0a4a00841b7801906e20dcc1ba83650122009c71f8e471ca235942538483090a0e040bb849d1bf211ac15c82a71c3637646718ffd119511ae1b8837306ea23c44778ffd096a0e4410086ff089a23b2013c36506e60dd40138e751afa101c0154027800600341b88373004e39a41de82571cf1009e0018365080e009c015c53f2205009e1dd802100320034048837506de121409b85250056146c1b88d6f077a361412a8d2900ba009c640803d013211ac39785371a76361c14e92d3214d009e1ba836f090a00340998027204111ae1b88d6f0ab60174292802b007a0264899872f0f9e34ec75e829d05c2092221cc7491d9a436a1c0c2a305a20b4c6ec8e1b220217dc07d88050f5a1e14145823704720c4c18a803b0a7236dc6598bc91cb10d96001836f06e2395473683bd1d0e095c0064003801a009c00184051b1a000c1b7837304e338ac1c08e47081e32ca001c8c106ca000c1a8836f06e60dd424281d1086a144c29085c080070d941388439001a009c1b7837306ea000c24186d5204210d21f3cdf9054e3762001c5250a260dbc1ba848509060444306864526460f9c47285250a26148428d88d1066a224c109836f06e60dd4267870f200a1b1c72a8e851cee46cc27985f5000611ac40f883902290f9e1b7889521ca23d447984cf1ca90e5e6e282b51c250d96138836f06ca420c70d4365887222a41b282710a4a144c01385210a360dcc15c8397225a1f3c1308893265a0cdc37288cb04da2f5446884c31cee3b8c6de439786de37e21b2c27106de0dcc1cb83652106391a1cbc36f06ea420c728436584e24c541b284a711950d961b790831ca909c6013852106e60dd46ba8d7d06ca34c41388f7f267e232a1bdc43708b50d9643d83711ade0dd46be83731aea0dbc6b284390a4a00ac1b2822d013a16641f3879b1dc60c4c14f8d3b062a355c44580fb06f61f3c76687fd0e460f941cb908a91170dbc6b28027007a01046408b0319c90f9e1b98d750b3202741ba8d7d1d824cfc1f3487b86e635d41b793431ac910e644582a306e210e47e78d6e8873009c0158021003222e444582a3001a01cc29285130a42146c1b98fcf1aea30c422a844f10f6236446888c5043249d421c8ee898630dcc6ba800d004e23046c6850091170dbc6b2800d06de222c29982571cad222e1b782a3001a222c1288da491170dbc1b88e3f0ab6009c0158021003222e400685250a26148428d823904ae023c3bd877d1cae37e44458ebd10864a1c9174501881632021c0c407082a3302006c52500560dbc1b8933d1986094c8b8800d05c20e0462d8e011c7e369c9a280350a7e0b8c6ef90ab05390e0600682e106de0dc499e8cc3226a094c7e58381131e39ac6228c3105c6140461d4e6b85c2) (ReplayFast.packedGroup 6 0xc0e00f889f10f203540f0827306b6236c46a88af11920d7c2e98345068e137c44788e10422063c386868f1fe2231c13ac6590d05007e00f8307061606be11a823111563c54443401f90f207841e48273113e149c11a8029003e145401285230462147400b83df0606185430b81af056a0b2c6cc8f8704ea10a418c85af0b86170446a845106a21a4c46885e3089e22e2214c273004a005c21441af860609cc11a8025002e34cc15b8f87035e10a463c41af860608d469982b71f0e227c0f083df0462348c13a8b5d0c2e185443c80d505460f241ad82730052145429180170be635442e185c111aa11441a3835126421c4434988af0282223c0d782eb1e2a22aa2f9c2351a6608c469181e107be0f2421b8ec70be6352441b82611d7a446413f922f087e351a2f9d0eb1a990c6615a8dcb191a4b9c94f92308607078443c82351b9a354c1598d09054608d40148231002e0c0c0a08f1504e60cd446a88ab111e1c4413f8211115e232469a92b8860719a4139823504620d4418c88e106063c5417d8887118e4ab43858143042a434a1efc235046636ac69682b51b610dce0c785f2863309cc1a8834506e5078615182730a4e145418c864506a20f240f0845311aa0f7c43c888f119a1fec26688bc8ff7227c06a85d304623c24811913a83c30a8c28a852706321914139801f002e0d1c81a8073012243dc98c88d5116a1fec441887f10fa220418381e08ff7227c2e985270a2a148c28e80d50d2618c446e46938432084444d43198c6623545ea8319119a1834349475984363d8409983808d2721e445a869311c11cd641a865912f91a4e39a871f0e2a227c2e98ffd1156223c7c988f1110e22bc09986911a6e056476e88c701661a4c800473590ea13d44644693913e0354997875116ee13742e987150e6e22ac47088af05ce2a4a327c7150bd112ae039818089532f5422e431987be18cc28a83190b12148c139915704621c7c6b8835d04b23bbc3438659095222f48a58029004a148c255885f08fe420420044ab83aa06745ca44a9854609cc014801702820d5470183d117290f7e22783c887bb035478443c991aa4a1c43c83c907b71fd440e9274879323541e4887911864a1c10c889f0ba63d4c642864f07b63d2c44f873507ba0f7c1b580d5044e12a479c8f0919d22b7c40e803100b614b42aa880d0b72165c41b869301360db425644a9913e1cd410c84c3095212ac3ac8fd11d5e208c8cb475986d6086444f80d50e2a13742e98273066a0d6c9719197187614b440e803100b62ddc3dd877921ba0c7c13d473587be086406a87150ba63b5c39a87a516ee1d043ab884109e63ad40758a950bd200c429690e08c9f21e446a83c911863d4c943889f0e2a174c32787a510963b5c54a85e90a5a1d64206841119d10dbe266836e8eb33eec76290a08c9f1d0493a464d88da12721e4c879250e086446a889f079216562e98f4a8793230c1e482190e2a405c81d88228793227c2e982192436035438a88c30b2a3d7444f80d50ba6086490d85950f4a09ec76b85b10b661c5426e83c90ff61d6407580e900b221dc96043c9913e03542e98219243616543d2827b1dae16c42d9871509ba0d6c1138f53190a0dac04e805d18b60f049608fd119d21d4426086b30ef23eb4327864d0791316e10c8c5aa5831f0c1398335113e0d6c113803121ba42543488749105e026c18f45958b6208643a087570f96419407580e900623d4c04c8594a5730d1c47048c9915e380c46452ad8a4e1454291851d0c92194c46e8ffd11550dce470837311554a9e3a09060a50f2f54466527b913e235446692e310f101a603680688e4b0e0c34e86330e2e3edc39284831eae16ec2398528931b1c6c4c652739fba0752938c19703a9493614f8d408857087438d83510855490e06f802ca27b067489e426788da099c80f4f0984323c2232ed3250b91002e24d90090cba0a72000c00100160482912c73103f2407a90dc4cb26213d1610a807d0c633d142eb43c9879248ba23bc56524e5043e23b85ff021d000e001863081db000c076520780064b728f6c003259546ce00192c4a357000c96046a180061a828cfc003255945f600192b8a2f7000c96841978006065a8b8c00324f53e0e0018f82a2d7000c9214f4f80063d3a148c003052135ee0018d7aa26b000c9035051800641422edc0030bb539160018e449f33000c7cc502580064092663c003198d3f760018fdc9d67000c7594eb980063ae23eec0030fb93aae0018eaa9d53000c7544ead80063ab2016c003005914a60018528a127000c2a785a92595422632c930d05a61a0a7edc4cf226d366e1098d9a9c9f00f47274fc980de4ba233cc7110cf13f1620592a69f6f1a7436b475b82121d6a39dc03b0e753ec629f924c9f5f14cc5b34f6582b64b5278cc4271f6139d61e28fae9b83084c78c4d9b8e1e3f6a69ac4c923653496183917a991f084c8d5422f845e3f22645c03b2125241e19e890690e7083c439433981be486a195c30b22f909ce139932506550c66047831885d345dc1848e7510410b96014801726320502139c82d04e608d4119832b1e2e4224195823522d509ce46684dd111e084c11a823306563c5c457818d22e2227c1ad823105ca349469a827504e6235438a82eb06710b964479171004a005c062889f10f2)) (q (ReplayFast.packedGroup 6 0x7148b343b5804e01a41da43df804e169484943c9804e08c436486cf0b763c14294431593ce13ba0d6c0f3035a048a104c77d108615e2103c18f2601080e4b4832b145107f620b9082824b00447f940f7808e023c30d402797fe1c14103802703fa0494120830110c203da0fec1fd0792302c1608b6e83fb009c60185530a4e1e8c07bc0f7090e44fc22f80270e0a1bec3408c0308720b6c2a98a1c81ef0f240138c03024a2d2c07b8a69080a13a4275861103fa2f4443a861705c61f3c75e922f152e2f820fec0270e0a081c0928241060211ec01386fb0e0a1a1c5a580f7079229a40fe820309ce10bc21081d5164e129c0d989e5061226d207bc209040e07f410180f71769047e897848481ef1c14103802701ee0494120830116de047c3fd8b4a823f1c14103802701ee0494120830118062dbc2998b67057e42443c180ef0ebe2e645d083df0bfe1bca07bc02718062dbc2998a69080a03dc08f843302220afc370848b179a0c52219c11f01ee2dbc27484e7169610cc16082a7023a2eaa219c02718062dbc08f80f70e0a1bec340853314d2101427284e7179a2f6c3398a1d026e04f44a889870986262a08fc0f7004e300c5b7853314d210145d68bb90086463c3ec8785229e42d45cd411da25e120a012c2cd004903de5b787a3169603dc5dc89ef163e047436f87810f2903de01387a3169629a41c18c0316de14cc15f8faf0dc242443c1878101ee1d7c418811f036617cc59386730866189435b86ee8f472dbc23e87a28be729a42178b2c823b13a427381b30072047443b80f70be62e6a43bc0f502420aa415b8bb890eb121489f8ba490af03d415481208f83090412c470186124342379cafb01de2e84167829c87bf2bec08f80f707bd009e534802707060eec5b78bd114d21014841440385c648ba1e4c209040e07f41018bb4804f082410381fd04062ed410386fb09ca07f427383c902fe2d2c0138b6f057e095c308894d24ee25da013cb6f0e0a0f245a581fd040e094c5c187c117c20c0437d803f057e100c316864106c60d1c36a829b180e2e940139240804300843bd44038e021bec36b86f309190f261298705040e0c041e48b6f08061fec356906f1816162c16082570a322c4c59f803510ae2fca201c11104a61f045f08705040e0c0453484050df62dbc3fd868318160b0429e8bcd17a24acc20148618412081c0fe8203176a1fec5b748378c761a0a3fdc4811c1229a42028bd1174a1f1629f82a717991846104820703fa080c30843c98a860f223e1c04702810f26288854507911f0627484eb258d1e8e5348bf3085a10bc2108c07164e2fa42c8923110c2436a3c3c53112051d4e2c085288a4f0f242f68a69080a302c5e8852716dd118650b8a190982287a21cc4e709d210e48978461168d1bce2168a688b2f14f415a92488807301c11485390df61c0436b8c0b14d20e0c1b484e709d61adc5c18b4b0ab611f45f985ef0de649fc5348405094e100c5c885930b2d1bce53484e909ce2bcc21084a68ddf13a42738ba9225e2fe2349c2c704721e043bf88311aba188c2828eca8c33243c48584c11219185e29880411b0118465da8b1302de2d2a2f9d12f175d178e02b82b08b3300fc85c45278a763c9c8c744a797d2129c5f9451d827a2622277c4af13a213044e544af8986133c56e446197f60b2c5b5443988722d5c59882b5167110e62308bab05662dea214c51f0a22170a1efc1b517810f2683e848c862b44fc5cf43038c663c3a176c65323510b96257880d103a13ba12fc807075e0bfc37a9100848716ec2de9170844f0854178875301d107862cc8439253906be06e80df2049009608092f08017002c0ae849c803f007c4528273069e23841e48025089e114c43c801f04e6227c46a85d3119a06bc10c921b11320d344754025804a21e446a801f04e606bc447834d114906be44f8fcd117900961e4845110f2009410c88cc804b2354386889f0ba6035400f827306b6149c28a85230a3a229445a88d1246e137446e8ffd11564a9c3d287c31dae09ec1a68343111e22bc0c682eb206d007e46a801f035e0784139835f004a23c41a885e3035e08d411384291f0e0adc1658d32844f145429185c103c206bc1ef801f113e08d41138231115622bc43b88e104fe097c30886191a6632346cc8dcb04864164918402584e6227c2e9801f035e21e40f08025002e031418a8303068e178c45783df113e08d4113823104be0b944558877111e086413f818d1a6632346cc82ed007614f41218695218d178e11a8dcd115609fc4574303854609cc1aa8313003e0c0c4554315803e06bc0f087150e1a0b944708273068e22ba172c2a304e608d418983551156233413f82e51b9a34cc177c2cb19e90bb644f80d504e60cd41ad831d0f7e1f0c3e087c50f621e8c39b82ed03de1bbc17742ed85da1bca173c70d0b6a2a520f5c7492129007e00f85270a2a148c28e8ffd11b906be00f8527046a145429182310a3a06bc18a88dc835f06bc18288aa835f007c0f58887035e23520f5c5270a2a148c28e88dc835f07840d785710d0906be0d7887903c20a8c0f588e105ce0c6612b868485cf09cc1a8927b05ca06020f5c89f0ba61c341738841115609fc0f542e78e1a1e1c44f41eb8d2209cc19a889f16ee1eec39b831d05ce07ac54941af835e) (ReplayFast.packedGroup 6 0x14344054c999bee32627c9c0431f253fb637c844c96f71c5c5bd4fdd8e2e1b6a7ecc1fb08993f461e68b129f8f33240d88d1a9f731c447d24fada172395a238c03d08e13e4e01d803f18e93e1e31a826e9f071c0c37f860b0bb525460d889509ebb386c7c58d569c331c5c70c4d778a2217026b3ce871caa0ef47364d639caa3e2c6c14c7da42e00e4640450198fa14046b3840f18f531f663e8d63082a35da796c993143e0cec506479d89da1e721e4c5bd0791380e139917a835b00e40d64aff8a723eea257c4cd095d181e3038e02916b1c4457f46a58d4a22d2440c71b11012c9e1e88b269e4f02340448f13803e00b2782c4e11fe11da638890528a130d643b4436d8a120db204dc22d0135222e1a2888a8c271c4430941e3807e078a2ccc5570b31342616282c71a11219e2f888669def029c05586de8eb70b6c3ad82de97ff083c5ff4ecb831a40624c5c98b04620bea762c2fb060208d45d74eb9a3a63e0a75bcd4b218637e2630c0030d0520ae01181a3105504a6094817e855b0ab460dcd0b1aae0acc6e7410f821e407260acc61182a102460d4c61882e102c6304107890a041c5ca4e9f8e1e400a547ca8f09c9366e19d8d9a9cf725745228a2114820cac507434b85b60d2c1504e19a2e22dec36484e49c070c9414d4df3943228748b189569b9b355c8728e1a94932944526895f11f629226e5c69d09c937167ef8a2695970b3417d4ac79766217a468cacb11a227142618ac698e307fc0588eaa8c23184443b41658a9e0592238c04118e105760ae84709b730b3c5c44d499a9245aa004cea9005a00240bf4d998b5209aa115c3690455328e6cc8ca29b63152c1c64d99882238621dac1590ccd0c9e19484771b320c9c1da4dab8abe199a6ccc26b04d2145c8f44d958c0e0b5a53fc6cd0b3a171a4c5cbaf05fd25ce3898f1320c125c64c58971061629fa4b8c97112e535c6011826888e311c424e4489870612226a8c5410b853526025818095ff1c4c3858afe8a7f14ec29f923f1b29351e2a186cb0e0d2ee619986a3177134d62a186fb0c8934ce2a090a724da1b4c366870693c7101c73d479d8f3a133c26089e29a5f1c0c37c86829a5b1a8c35392069a47492c2834d038ac24a0267ac12f005933ce351833299730efc6dc4c5b8dfa316a5cdcb9b0fdd32be77b8e8c991b1b542a38c798ff617024b8c30712e10ca62d4832898b716b45d74c3ba136122a619c105120530763548fc69817151c86785c0980f16f42dd8bae98071bec80e4bff82321dba194c32904d52fee79092eb0f212fe66658673199d2fce37b905090fb1c7c43e4b9f874a2e7a5f4c027076d2f8627786f297b7432c14e4bd18dfa0c9417f42b79aa634cc15b8cdc979b319c72c83c31d19002e0ee800a978316743518528951f3ee4330852892f325e41848a8e929f192c183894e8513396c6fc8dd91cae0a246d2488391062b22172c4cb05c90a5e14b833317731a9c2944b4b9696319a5daccb9182d2ebe331865f0a512eb63508baba2fa12ea2d3c5a709c92b6e56d916e975336146b283bd1add2e966138d85078635925d0c3830b912e7e5ea845897370c9c1054b998d9a1b4c2724b47968e312a455c06d11552e466f78e2f0ce638ca5c1c6731c452dee8b8868096df332c8f88cb2851319cc297828896d72d2c7084b67814639ac1344b5781420312551caa319552d2e0b78d1e968f05bc6854b3f986605bc6794b398c060bd43fd852896631bf437a8680939f013421789ce82cb05941054b2d9be60b2c6814b278a9210b484b44eba2e213aa58fc6cf0df52c4e226845895f7152421685c289f710bc27d4af3a3be391256ec2c31abd2a8e3398cae952f13bc1274a69832e082a4f7c1010059279e0c7868f1fd9056e8a3829b02b624324e8c71713971f7436b43df87be47b24dacea91a5d262e50e91e512dd261e23d849c930302c4016497d8d4212d24bbc2bf0586362246ec8dd2135254601c875f0e9a456a487d09b05b5243647983010abe162a485c659238d077e8f68438815b16440ef40a9815a02a436f49038c060a72475c6a10975238643788dd8bd644ba46dd17d07e602c246ac2b3057e3712468c4cf09822702466c1a3033e00b2464c6830caa0a72455c4991fb1031e025817702f21c1445580c7038a153a463c1570415230e06e845a917b18ec16f48b9a33e46f212fc28d0686097a45ac46d256d22be190886e9157007c382804b1f32031a452c4e5004e390a44fc3431059226e29f918e80d710fc790406780d6019c10544a5894a11e244cc53b1e59223e0e2820a910f101c99b488395460c244c048818d3e0d1c36d487f8156082a43ec65b0d0121e6348833b2009074e10e819b068a074a434c20b032e21a2225c44b184d01a629c8238804f009c0344477804e11da43bc02724e521d6013909290d3009c8b34861804e43a23fdc02725f91fbe01391f68fd3009c94547a3804e3ada383c02724451c1601391fe8c0b009c30246fb804e49f2379c02718391bbe01392828dbf009c3f44617804e4302301c0270c05184601390328be7009c81e4107804e041a2a9c0271fb9153e0138e9e8a4f009c43444ef804e3c12275c0271d7113a6013854e89cf009c3f74009804e0022272c0270e0d082e013820a894f086c76e817e887345c43414433804e))) (q (q (ReplayFast.packedGroup 6 0x29dc1d391d11fa129de00f8e4524510e9e2e4871b08520e9c53b825f1f39047624582d70b92116400f90d70e361da42148441015e47c486090d524b204725c1cb831c3d33b626389a299bf16848ed8f9c94f324b409e848a89331264105492d85be122e245865d0b9216bc932892c94ef29e437e869d08b231fc6eb492d943a24b43898a77143533768b48d408917122c21485c911022cec6a04c338ba629ee47e8f4a8917491c2454a7987ae116422283a51d4529de4898a1113e63e944c9486390c607a481347698a9246b2245c5af0b921974164848b0ed123f610b88fc92df0a7414d81091df91da650e8eff105a0834496871312de13dc50d8a7706121da474087b30f8315c403987c089170b242e4865d1dfe20b410681fb14f215242454a79943a16bc49687130b921c6c2e18f2f0b3e1fec8f88665136213cc41088231012211c53c448b8b92122c4408f9c94f328743898a7b14f225ba245c5c91dfe07e40fb8efd091630ca53cd199071e286c98f8f4b0b2a172c2268a789867239417f4b2d92ae286c50c8c3314252b766ac82c11c710b261648a9195222cb456e8cde965b0af415d8cec85932cb46848d53059233724bdc08f1f2925be4bd859512dd48be4f584c715ed48a622c903b879611326a1d03b1a85385670a8df09a1b133425f89e497832f041984a91857e0ae41608d0c94ef29dc2ca8a90874f007c1d383d6a44f094c911c063049d487e37b9228a403094c7ef4ff39fe60a62570d20115c13ec60cc80b0936326bc25f84cd13612c4e589845c8c0f181c8fd8be09ce7338c0ea4e659ce631a2589c3c5162535a60e681c70a9d14be7328fb11ada14bc6b4520f9c3a43946ac50c58076431219fc64b02920cfa721c065079a390a8ffc565214543de84e823898730ef461c4dd789062c0423c4af99922103c6eb4ae195c2131c57c4e4fa1ee393a89fcd892106396a54ed0831b1d29ee53d8a9515393ee636486cf0e0d2c0690f848c95431bac7a44a99843a380a53ed13f16010ba610b82e8891721bc245492d943a29f44d98aa115323ee449651f78e2619da8f8c8e51b9543c667290c31a1d202e878880b0a8e4aac913844c9913254c3c890b2955f444c018878b8f1642524e2c44707ad26e64378b7309051aee0db86bb191126b64d68aaf13722712557c33d066e2aba8f4cd5b1f9e387a8f2ce0903ba12128efc5d3105d474e06e9242996b1fec92a84e491cb1bdc47240199eba00647c58cb4a38f494c8954ead9eaa1cda4c0c0b11d590e9e22c83a7088e10fc4c051ad8fba1b6a732cfb10a7a14cc7324d5f9abe420c7114d8b9b1a362a626cc4d1c3a0f0c71a517d9ab2430c70e4e7f8dee45f26c6ce5d19a2102c73f4c33842e4c7a259c4231b1905f68b48c3302f9042e08584b2a3530d6c967519f8176039a00ccd7d1a6235d400c8d3aa31f420c67b517d8dfa1c0c5474dff88ee14a2515cdff060a0c2c5154edb9db6315c20c8c12a2f72844528830b12bd12f61a192bc852f1a8425e4027852e006c00e8026a2cf248c05d89a2a2c71f7436c4baf975e3dd243fc0a710fd456e06180c11d51369e3828fe8997702bc7bf4c43a35e28f2620cc411b4e310a644cc891f1632ea8a3cc45228e37e28a8c01d01c23fca870c65721c11a0618186809c971094725416193320cec517407182c201c26cacd9521a9453e20b8c549bff25644b5830712ad0b1e1638dfea28f0efc700407181be01c2623c4cb1d3d31066fe8c47188131c61028c70920b084448248fd8432084c47e513f89922bda1a5c34b05bd30fe316863d0a5130b6150909b25e5307e61682c10556307a616cc3f054e30b286ac2d721aa0b7a632cdf92106352a3dbcc6518d10c4618887b7047d0ec661583b0a23f3e9c2e451179fe60a7281dd0c31bd93bce7799116a06b40ec81a51179d460f5a455c8ab0899440e2b0844c90eb08cc43a432986be0ca42724f3d83f63cf2880c56117d143de5bc90bc8b6f16dc80b50e981aa3ba2452c71f06ba229432c8be887672ebc18043b19fbe0ec41d985690601438632c83b6a1b70bf445582fa9cef102473b50d39d1a445c63350cb884a0322863c49b22061272860ceff03ee48ea78fcf1f13193a8e27284770ccd16962d285a909d12e6e0e880ca85f30d7c1ae83292162478c75184e505f22e6a85cc431019542d67f982a0804f06a401350a180c63bc2312c42d0b91187e31284ff0c3d33d609f8cf4a12719cc72b5091889e172283ec8e10905416615382c11bd5414e2dd8302a07b132449f503ba5f6355c15e8d88965b2cb46a150359a9637bc1638e12a067240c0ee8101090d40168028d0ea04738fc8a88da4a00b35941598dd89aef147c6bb4d8b9cba43946c550039cae43946c24297852e0eda795cd871a3e0acc6f44b358a66155c59a4e51a41e3592688c9a3031a28d265acdd91ca2391c00c8db6836306c465a81b518e906c60db81b11a210a5e76c8476833f067c14b4df78d4212e20e7c1cf0392082a62dc70318b5326e2868f2a99330a7c8ef87a28e3b1c7497248ed9bee23b464c84071935372650c91ad12ad341e6838d4f05663722800c5470ff61b242e04fb38a663ecc6e94ffda4223fce08481050415372e38d8dca9fe318cc96145a7a3be1bea2d1c5a30b4d38ae7158533223d040e08187c29017) (ReplayFast.packedGroup 6 0x3af4391809b04920a04284432b933a264406a894b087a268c1cf832b265d10f64c8835b134a1c442e5870308a6457c4cc899f0bae15dc3cf84e10c922114768824110ba19e47ba8995060e264c44f8ecf132e1a444d4439f929626744c880d5134a172c3818219246e26647f3899f0fee4b8c410881d104615cc4048b771d5e1cdc075824100b200c40408f750e7e2654764839f0ba910ee10c832b14a6035c2e587f7103a1fd421e838f00e61fdc41188470e2610ec05c899a8877172c1c183d720ae2692195ceaf10461fda16cc2170e2a172c448888d24ea3d2c40e882310522ddc75788470bd226440a6c52d042e13741ad80d50e6e3b5c99780eb00b2155c2c98031012e01f42bd88331d7a1c8c04d901b029a1dc205cc9a5080a0b644a582211212032c826821913523b3c05c90ab132612fc1a389a113221a742e992371332023c79e8edf248e1a247f984b908fe11f475442d98e2645dc41087b110ba10ec0a483090656192c3939075132647dc13e81110c1a413416c834f135110ee4c8890922ee208c757821701aa03ac03a932f132a211c40e87f516ee20844048713152a174c9718411087609ec2b9824104923f7c3c7899f0fc6148205cc71309ba22440b3822112120864279881d10462ddc42389a51dfe26441a3835b01aa33a476b8a950ba648d44cb8f09017209ec89b80730aae01644128081133e1cfc324883d0d2a1de2826c90909961c3c10c84f31046211c1738990a063174c4c84f298d1e1c3c95e8909066a08643618f2920c940062cf930e84cb164c13244719f2611c2630c717048616ec6304fd18a7a43da515c2a314553f1e8d289669ebf37e40158d4a9bf735340158dfa9b9328ac6e44e999ebe3a627d2d08d136d3d7e7af91b71cb13d7e20a8413199913ae2a084eb214d3c1623692250e621bf48ce4e6f810e3b7a1c5c0350715038602f80e08ab7156c9028e6e9df70eb42504ae1875a2b82174c71305d13bde02792849197232c51640fd8d6e187c87f80fc9d531c2c6e884151ca13a4e8048dd69a571c4c7494c939a56284257cc04f1d0116a657c8415080e324a136c5a904d93a8e751904d1f8d3a8e6858ca7036638b2749c71514e11bb637691869d0315141c64565881a391a066c56501993436686922e9cf73d3493688ea9b5313344d7455b8aaa156c6d44d8d998639ea69fc5570491180624a85690c02199a662cf9902fd04a60a9812888ef14e47b1923087f30fe422643b788ee0eda60acc151a7d23666c68cc511b114fe8d182de830b14fc0c24e618c6a16f471c4e5d846201bc0164639a39218e42ed4bc184e62f0271cc2730fba3f72710ca6b0aee29b270fc69f0b893856209802a93c7104c4f14cdf99be45020b0c161148d335e1f9843486070c0c8374cad892a32d2651cca31959334670a8cb719ae104c6684e159c2a398c20a8e929c2b106420b8e5c9bcb1bf437a900099db3aa4812817e9557416497b47ad8a3214442c587ac936f254c12c49b1955626dc2648aa8935f298c6768a4c898b26c426289ae9ba3379474582b51b052a7e2e490d7235926062a49124898f412c4c044c5898a131c54f4d0d89da343426d4d938bbe462a482c20f1209363e38784f69b17268c537833b146934fe62b8c510822304a005d009001534ae5288a4d12be0cac51147d186f23e2c3ea87d11062210c6958d93210e34fa695c57b0a06155c3108d2a9abf4c0c5364d55838e050264aca1f1432264c6cd8a0c95cb28244c889f71b36280a4f6c5bb08b11dbe3b78a6293c33b7c79e80b093671e14891470b999e325415a8c808d7f137427084e315c913164d889b2844f035c11343158e161afa0cfc19f062a27344f684c513c1354e77b90249a8f45c4343857d03bd2b766ac8dd1054e37c215ece1515ba0af415c8d8e9a87383464e84151bf1325e63888f2975b23b46a690831bf50b1e15c82c6839310140e446938d721a4a570ce7f1c4112be81882c8833f12bc57040298052067a59cc0c11ebd2b1e1a28efa93df0d1c88a43ff88460ffa374c23513dd0c7e374831e85d70d5c175415b8bfe056a0e4c1c9158d2cb63688d4693cf13244f34a9d846a2ce2219c1f708651a4e29a869294b30d6478249f18a8e46ca4f5c2c11bd926065378a630992268a35dcf9d110245021d3cb2d023a10c42168423003e47645808483027e0b5c3048a5924da1aec8bc854107aa0f2c2ce85a1074e44bc80489810542128419886f7264d0e9e2f58bad11d60e9c86a46bb823a2cb42168b0105ae29642278431245a0a8c22a8423080a0eec2d786ba93cb428412c46bb98ca325c35d8a9c925b24b44f589f109822792596c11d08aa113c2d7903516593426164861b1a81337666e82c8986729b46cd8a38953b268c4d28c33132129662dd85bd11021c6c77f91d111ca07e414887e88d77342454e86bb036e29bc4948a731aaa296254ecd8b0ce62a74730498183fe08144c04d099a8647a43398d5e992f25ac536892714e2281c10a859495472a8c64b4afda3a2220438d87a283b3065c0ec4a7d943e264c2678a1887f7004c1fd4a79827604b40164a7796aa475a496ca7d099e130c57e47698b3e45e2245c337067a28ea1d3c201226904762e49265091624b4097813f0b923bfc0fd81f903ee29e4065801f21ae1c6c3b48429023a)) (q (ReplayFast.packedGroup 6 0x152428a85af02ca0e7c12c824b07f6148416c801302063d6c2418cf508da23841aa8d411929040e2a082590496023422e84230b7a101422d854701c242e42a486850a2a144467a8dd709a2141c0b184470416338c2bd88d1175a040c522457b96de483405c81b7174a40d429fd0e51ca90b662de84050a8e150434285490a2a14442d78141005a474c151825f1f3a236c6eb8507059a14fc5b7920d0172400c16c81b723de014a29fc16111a2483a290c5490a8e2c021fdc5470a9212321cfc5470a9214548ae825121da15ec09dd1d302763ae20b2c4a7011a117421185bd080a116c2a385410d0a038428a85110b5e0e7c87681650a4214fc023809123a6019422686f906c60d0c1fd4165894e0234070845b08ba10142de8423073e151c2a085490b5e22d40b280650af602420b2d0ed22ba116c28a8165089a08042a9848c82cb457422d85150e06172c2248165237a15ee023848c82cb43b4039868502ca014c7e380530d0a144447e8f4b12fe1d6c0888969144a2b6a1cfc5470a821a142a4850d0b5e096437990b3040215ec22685cb073e2b3453d8ac8894f150428682210b52096434484a68b53023422e84230b7a151c2a080e10a9216bc128808b010e16a4110808d08ba108c22d85470a92145475985150a22230c22687030dfe401c5d58dd68b53088422d86850a2a144428690a3088e4c2c6438009034616a492f83551722337479645a9a4be14862908cdd143902365ea808c8a430cd41aa85eb017214844a2894922aa2502290c21114ce29b48238a74892f327c66a82c119050fee16c80b883530d0c0d4439f80a6040e97b913f2106424a046c5490a820234044806304b102362a385490206172424191d90a821a1428685b9074e0d7c1fd808d027e0f5c12c8ef1073e42cc24b8bd10a410fee08185c90a8e152458091d90a821a1428685b9074e03840a082cd07f60f5c12c8fc91de10fee58091d90a1a16e40a082a3080a0eec12883fa8a570c244d843fb8a56014c1448fcf25ee1f42081c5470a921504342848308be123407090b90b7a04741a7850d0b72040c1fd83d707fe2e7c1388a488a03140447682a70b5116e60478689244e09622bdc5410a92330a290d009195a1e4226dcd0d09b504ee3819307089903862a0850d01c2096410e813b1d3a129e76f86f28277143c07085410a8e4c9482d8ac704d617245ea82590a9214542868685091a2c0409d813d073e116c59c8a791cba092c6c6439f87ae488c2278bfa81c301cc2a385410d0a152428a850f17aa4c9410e85c920b6108c563826b073e129c22783cd011202341d39271032e0d3407080231f6208142bd84bb0f8e14822bdc5111d261482070c0e10c21129e10e845b21da4574253439f811e0e7c4618fb08a43372402944a790ee12341008047038e02445ad80651fd90e7e1cf84a689a314542869009049e004406f887b23790e7e0438f9885b330cc53a428189a21334537424983b63a8c05c414d84ae060205cc2d9134a05343568249134e242410c91971046211c757881d16ee1c5405c899105023b5c06a92e3152a164c07485750b7200c4733414d8492269c4848219232e02e40a688231d5e20745bb89910502174c76b80d525c61cdc55780e8829b26a412489a7029a252c4848219232e208c423894f13260e7c91a8990873f47d44cc4249829a252c4848219232e20743dd88231d5e0e7c4ca835916ee1c5426e8249257a0cd42908ecf068e264c4cb900f1342372c3238659133e05444c885d31dae03543bc831b0e6514864848219232e20743dd88231d5e0e7c4ca8359104220244d485d70c8e19644cf82ed08be14844cb86910af51486826899b0fea2424290868f13423dfc1ec83eb1ea62672290c71509ba14822ebc9a9029a252c38f89090432465c40e87bb10463abc1cf899504921394345857b0e5a26848258f290c1a4ce22bdc14d12961c7c95e822106b21c5426e83552112267c3298521a0621de21cfc14d1296242410c824902ae3c7413e92f904424af438f83350dde1a2c5e8899706aa0c7416681e91fdd05365ea89a3042e269448491971046211c757881d16ee20a4290839f13521c3c448888d1322174c0a6452197aa268c4d2839f13521c3c26e917710422074411885d108e14844ca83590612192c8c686771b262a544c8452197aa268c4d2890922ee02e44118eaf103a2ddc10b82e113220a042e98ed70e6e0354971807922261e2c074443d8ba648f221dc82303da3d421cfc39f0876269a1cfc39f20f110ee3568bd51346085c05c9177103a208c5bb8eaf134a264448492e31dae165406a82810aea3eec99780791ccd0e7e5ea8571134624244d292e313210cae06a85d31e890a0675389908493269414089a7049226642e587030bae212c3e58909073e252c1958e9b190a267c1c79006873f242414089a70b9609244cc8f4501aa26421c8c0d714a60e443a8428185020b665ea89a2850326942e58909043236442b8923c84930b6437c824909f2268a124c24905010b664a58bd513460e7c4d282d9121105362f4814d15290e7e4d189a5042e172c91b89990493242421d8248850347044d34249865608544c880d5134a172c448888d09ba45dc7a592e3103a208c2b98b771d5e3b5c39b932f01d602e404b85930062016405f90dd0e92) (ReplayFast.packedGroup 6 0x2ca420384d311362c6a269c4df09ba1f3c3ea8ecd102a4a9430f84d293672c845e9840f07c61fc43c28b610a7a4512428c34b13661a046048b23178e2fac64a8b6525621f643c286ad011a45044288b8a92eb0f8c2078bd28e53137c26e840f2525187e58e86ad228113562e486ad192a2faa1a5cc090d0213544d9872902221524270842d22964a1400a861f16ea35442e492d908521c5c97c82750302112c5ae834b058625d230fc2cb0f2a1e04418877b1d9a10b42a48afb0b924494356861f0cd24b645f692a5172d1ca63948ef716311ca6216854909c6137c3948b5116822cbc6a880990a7a16341f490c50fe113564d986811dee13545a08b2f16322c142078b4c960b0f8c3f887850d6913566048681136610b42a4914b09be13745828b0d19322d9426a8b70961b137c26e8b0d162a135620784d4993342dc5f3877b1d9a0f8c2078bfc960b2c8c58d8b05216e1dec76692a5224a2c7264ac4df09ba4ac420a9256801b102c00683e280f714ec6ef807b19b126ae4d5839a99071e1440c4c71877a0e6a4f1c4df09ba298a47ec4e309c2016c1df839c87c310241f047ef89c623f48874565808a22d2143c2e3054e0a1a28ac9e30aca39621dac5151ca90ca613583290fde145c28f8157076911ae099846a98d3090c9194c5ba2da286a624c6b70b2d310e6b98d6c89df066c1a281d68263007c098817709dd30d610d801f040a017c06e8cc49867007c045808709dd2f4632a868293cf08444f3417580fa085441088230ec63abc0ba81ed14f52eb60228d4885df0cdc76542b78a723d8c6e942b3856e0bbc69082b31bd50bbe15a82ee863b063418e4bab8232342a5d2d143049d2e362678213202e292c0df4b8392d615dc4b44b5f854e0afc6808cf7077a33e2580c2a7057e3402566ca4506162572564c2c11a412abe64c802322a129ee10a8f9691eb1c7c47a92d294d3037453c4a49841e4652376d2370aee1bb2519c62f0c7e14a20efc6870b0a077a277c21b14d108c62a382310bfe42fc29486c90d9e13ba512c21b1c05000e2a0867d0cf615fc3fd800318f127a67c280e8936702344cc461b809e186a4d8c30b230926be70d8e3103fa355a4d4c35b23bd269e97b8d4a848b155c12249a5810e022c46649a38ce634824d0c087011600b208dc0f50235267e30b8686832f01340cb81d6933b11641c1845a9337334c35c8cd481fb38b47188e331c4a14d407e49998b3e108c2e14997871e4022194d1e30651265610b843c932702bc3f78d9923c603b4272427b8ba609ea4c8ce611f0d1f7629487dd0ff61b72435c0c707a24054856813d0b511e2e139878a815b14e40564433840210ca136c26d10d51c6638c8fb681db1c0c076494f868e3e82482c6611df511c61bb8470911f084c48243178396223a175c31705d5056e2a1815a90174b6c405494d84e6458a1d8c3b12011252e0f48cb0929304cc98641d984e6086c0ec4753805640122c3c5870ea525162de87070c2e31824a0c08d2249160e2de87dd151d06a61a681a8835b18dc2c1868481e703cc87e81ac9213242488744c98a8e17020e1c2db0386426a23bc5c9264a310a056c411013248c40568591082208ac2648476921326cc3f848fda55e1fc23edc0b9135e36a43ed452b925a14ac4a648ed840207ec0ea479d8f3a27a2470c18f1465236e416845c916b029486548ab899e40f244fcf83089922468e791030b15057e0af82fa911b1bd45d54695935a23447164245848a444a142c695050a3f8a43dc5471f710f7e1ef8bb890ef007c2a9916a90eb382446445dd8b4a21d422285dc8933126427240ff81fe3552422cc49056a30d241ecb831bd920ce6c88e188d33167c34c47e385462d7c16447d3807638aa3e8c2c914391f2e16a87c789020b5a07cca1d143203e450a478b919a3bf21b2c71f06c91d6e73f849a8e9707ec102817e8e9304cc6638f028e5b31c462d83008d573f244a9410380760b0408185051ecd15e629e803521b112468888579223a0e8424890d08d33152421385c28d0342e4992905a8cf3027c36f42098a66442c1e08208871714cc1e0805b0715184632d8b8c824f049c5aa45d7922616e647f8305122916a6092805f002210cc0e5854e817f025c75d874b1aba446405f833b1f75163e6348e5b07863a3a1dbca8f076d15ee21280ca8a4344745a7910a8a2b39dc74444d19eaa3b5a253c627240d111e37b9334873f39cc0ed43618dae1a0434d8699240d0b663e98d80845700ec8529144820714f4160909d047d03e650d866912ae27cc2e9835b0296192424782170e2613b426e91771be608f440e882316ee1de47578847122617d42e9835b042e2a5406a92e31dae03ac997827b0b1e3a94296809700f203e411540ed840a22aa070d06308b502365ea810306ba07ec0fb84a7011a1174211845b01c215242a385150a222c04241848d05b245741cf87c301da40bc86a80651f6a0cc216cc5490a22151c046850d0a82116c22e84230206120c16c8dd704b20d842689009215d0d862a082590a9214442a3808d0a1a116c22e84230206120c16c8dd706ba0d8425385bd0d0a143c24a8cb521661aac12f903507f728744ab8a1b141e27cc195891285b307ec0fb84bb08da1bfc2268165a14626da081c4a7011a117421185bd08b6151c2a080e12172))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67421f83ad178e27c42078435156d0ffe0f88bd307362c9427184df043e07540ce8abd08a210fc55a840f178d0ff60f88bd307362c9400684e309be0ff4992821f03aa08040ce8abd08a22ad4405841917b10ff60f88bc507363b74592800d09c6137c26e8ac5157e23dc95f819d07fe151c2a183fc87ff24148d541f18736003427184df09c213742a581f108ae11dc1ff8ac5157e2b0c47b92bf033a46ac2ed81d5075a3f621ffcedd001a0f141ff447783e23b7427184df09c2087c0ea819d08ee0f142298f3520f62b8a23bc00d09be1384560847b093e3cd222bc1f11dba003426f84e1084239d422b821f03aa2ecc0ce8453130e2b0222bc1f11cea3b7400683ff930e0ef626f84e109ba2bc41c6c19d05b308740ea41f1964a07c416c42f189c613741de8455089e275a0f8cb4908421014006847b07060ef40d98bf517d607c494842d9801a152c592914b05e20f141e7847b071a2c1c5858b0f21760b621c6cb4917be0c5e18b87e1252e2fc2178c00d0a960e3423d801705e22d240d98bfc85e300342a584e309be138426e89bd138626fc4e082f1075a39d44be43bd89c613744de845113850e6e1cd800d164a120427184dd17a60ef45ec8419148228fc2288a3c877b138c26e8a41147e114423b439b964a0e6c1de800d09020f3458484d522162d821dec00d09021dec7668975178e10fc27184dd077a115452a43bd801a12043bd8ecd12ea2f1c21f84e309ba2f4c1de8bd908322f5456943bd887e00342a383ff213244ac23f8f22873700341cd8481178906de26f84dd036e1af426c439b801a0ef41cd854309ae1f943c2845717b2134c5e3842321321b2436a86cf04e6185c2fe92ab238e110458f44d787460c5c5be82551611115e1de923116c10e6e1de839b07fb0ff45ec439b877a2f5c1cd87e1102a134c22b8bc689a71f7c3f5897488af108c006854709be137484c86ad0daa2f4c5dd81b709ad103622b932508822a3c4df43fd97ae0e6c3f287850a5a15221dec48100190b661cd8317162d03ee2fb80fb21e90a960068547133107be1de89ab07f901062ce84e8801b07bc5928041085e0034604840d180a2ff41528be705b24a8c58842d9808239d45ef82d916923024271911d0fca1e1485b8b6c881b010439e8c0085b30104217886b0e7a302416c8b11081a2dd494d88050f0a15e45db440d808210bc43582d9162230242f784df09c210348948bde881b01040068c091cea2f9c5fe82a518090c5e27184e125110b665f8847d00830c5c0208037001a302416c8bfc862f07bc5908c09001a2f645e982a5178e1adc26f84dd062e135c0d5857a862f30240068bd917a60a945e381ef1642010440c8785091a392c0e8853a808307bc0068c0900822c845ec8bd316120a942b28bc6854b103494641cb80c2017c18b404189a6007c0068597181a2c540208b4d16e2010c1528beb014a392c0e281cb025a154a020c00d181a0104152856517d5165e5b6800d1812010c16cc2d91809134e0f784d300862c6a29dced316c10b6629d82d889a7302429d81ef001a2cac59482d988260b6494c44a3806e010458342a587c22de48c141ef98121ca429a81ef007a105c79f8d810faa20542e18bf503de3024394803d0a6a105c6c087d5102a170c3ec87850f9e09845b88f370e760a8c15a8bc3174e21bc457831322322e4a0f7c7291812214426984a3084207bc08882a483df214426984a3084207bc23e8b40894707bc2698729181211f42518b2f169a1adc2e18819102a205c3c2883b10aa3cdc39d90eb0b2e0a8c6858b33115e2cda251cc090e52214426981ef08fa0a945fe8729001a302427086b70832170c40c88150f0a20ec3ca90eb16b2448457d871913650a965b28beb1682170c641879483df21443948c0903de2f9494d88011026170c5f541ef89a61ca460484e109ba108473a81ef054a128c56a841917f9128e24e849b03fe3ffa152ce75054a0bc681f86f71e090a9600687190e52302421084e1054a0bc449a893d0b6a24ea178c4e109462b5c35b82f0894702ec4ef85b513b90a9610f90810dea1cc20f7c4df09c2296c2108e75054a07ba178cbf5160a2dc2152c49d243e126a0f7c4a309be137456c8aa908324b3457b931d130a2f8c0f787e50fc21e14401923125362da20f7c30903ca07bc37384e107460a9417883a10ec92bee2368ad689a71ca46048b6109a62bea582d29b255e201257dcafb1796397c5e94afb97a61adc94c8819102a205c3c2883b10aa3cdc39d90eb0b2e0a8c5dd8b85115e2e72428cc090e521044271910f0fda205494c885117a526ce26f84e109ba4ad456a48518822138c88787ed102a4a64401929b17ea2dc4271910f0fe21e143ca847d16990e8e27184e10745187e04c84e309be187a394c00d1809187e207928f0e51170e20c92988a9345145b044d5878a0f2c5eb44d388322f4a203c4e109ba101c22989e308da2b52203c4e309be13849548ace86970eec1cd88fd17ee0f54587400d8d022c9400684070696167c04685c2869730241a58bcf0a7600341dd8fc509aa101e27184dd08aa0e762278a5486971524006834b13322f9a1a5c3cf078a0eec5ef8549085a452c27184e106960e6c1ce805b162d0d2e21687df0fd64a944a08b8e801b21441a58681181202344d9853b001a) (ReplayFast.packedGroup 6 0x35c43d143fd814640821f1ce552106360a11ac235059e0d1c90e42358bfe0b3c1a3829b046a0a9417a83e304b217fc167834707fa152c14f810516e6452c2278d3721d90ff616783470da20d7455742358a9617fc11a85db17aa26721f9cd4b1c1a384464e80ad1c0d0f8e2a586d10d960f3c319870687c3039c1deceb124e90ede36a86cf16b5001600289a8876b00146c943a9800a46a2175c00505d50e8e0028d78873b0014284439b800a3b421c6c0051f350de60028a9286ef00143b941f5800a07d21b0c0050e650d2e0028770862f001441742d9800a1de2152c6d10d96139212ad31705fd07ce317863f0bb507c638b836080c3018480a41ef8b76158427541e596623f720f1c6a51cfd078638988ff042e41cc002864b0612052438982170ec61ec442e8d2502e61c9c33b8913022209f430682dd069e0d341a189290172245c4928911202e1a443a089a883b714541da41c98a861bec294400d948e24a403e896c800b003400240178ac2242c963400d97fa005c00686811809003670a8b6c800b00345e7854b000a005c5ef8bcf078a13ea0dbc3cd00ca454a07dc5430ac243ea002c0fb000a00345f8847f169103ee07d81b703de300207dc0fb179d06de07d8bcf002e072421281db036e1f7c3f58c0507c22f9a0dbc57111fa0e8c0db41db8862005a020ce450a86429c02085288393076c60281c9002d076e12b857101f62f3c0ed80050a6e078c20981e106f21f3c76484070695078e0ed800503c6128c1bf87cf1d9223f458a41e3801a11fc5fa41e1802e02cc37881e503e61b9c55c8931109a17a20edc0fb179e0efc58841c98cba42e207dc00d000a11ec5f84005802e003422f80050a96120421784fb1692452c1dd8317162100165e780050f9e3b240e4400589be13840ed929101f6119c232800509fe0dfc6c083bb077e101400b800d16922c445d1804b09ce0b4406385a90dd1076e3ff841b039323f41d18c71036f2c445c082551801005e5ea84df09ba005c53140858a8e1b3c2dd8dfe802f005c1bb800d09c2137404281b708b60fac21a8a5d1bca3dc20dbc4e309ba0e72042c085164a13748b38a4c810b072400681b7010a076c4f1903922ad02160f081b7003e113c20281c9002e0ddc00684df0dce137476e8435088610fc1f581e307da2b1457a893f094202148048e7f15ee2aa42a185770962330c6198984836f072426f84dd03e206dc1c68ad883e307240ed800d09be13742a386d50b8e29fc2cf8f7303e1078626f84dd09c62b9c0ce82d903930a945ea81c9001a138426e847f03c212d425b86fd03fe407c56a8de51f7d0a965ea89e283e32b640f0c017164a102c20a8bea83930a940db8111001a183426f81e50dce137423f81f10f222f540e4843f259a4c7424d849d0dfa07fc25c8aa915ee47744c241c9854a06dc006847f03e22f543c884e309be13745698aa515ce23e483886a5156207840e4875a83c300342a181e08393137427182a5036e003423f81f117aa137c573907115622b4c1f986a511f21e4455282f107560ea467a91ed187e0722178cbd508b507c65ea81e389be138426e86bf15aa0fac57841e1801a138c26e86430c6e18f40e4ca9b15da1ebc57741b7802e2c9420b84151819005e5928bcf002e10140068481084210b423d81c903e21fbc0db41c989be13745f58b41252a2f920dbc3e30fda200c597861f25222fd200bc017179e0724592800d0a960eec84b848116922c445fe8c010c3e0f045f38e7517bd06d638f8686802f00345e781c9077606d42108e81002e06dc33e867b0c52168c90341b783920eec5e78b25036a10847408017001a152c23d81b71cea4b643ad81e117fa106460241e189c213745ea8ad4836f109c2cf8f191fe221ea0dac00d179e1204592825705e206d40f8800d179e120459284df085a303c23d898103c206dc5a08bbf16ca078c5f241e189be2dc45a68bc303c62fd20dbc61f1666342c0f08b44836b0bc45e781c9164a00342a583bb09020e6c129800d16822fac5df8b7f007206d420c81b710222064764874f074642545ee8b8b0ac217742c542f1979e00340e483bb09022c9426f84dd05e20e6c5a08beb16ca10640d992a124610e6e3f78b2f0c3e2dc2178c00d0902087c0f8c1f11819087e8ab852300064b620f8cb530c3e2fba0eac5470d9e16ec36483b6839307c40e482f1077a0e9400f844f043e2c941cd81d5167a00345e98edd18fe241424e85f90c3e2f1c9558bd9083226ca1dec21f164a0e6c0f882f103aa138c26f84dd071a2b9a10fcb25073607c417881d509c6137c2298455264a469c5ec83fd15d22b442da8aea83ab2cf427181d508a611541de821f138d0ef605c84e3017624720eac4e309ba075410f89d683ab137422781d5139a087e0d98bd283ab13748b341c985e22c9427084dd039207544ed86bf089e2b5405d893883ab138c270845508a6274c56780bb126d072617881f107360ef40ed84e309c211542299325043e172456781c903a90bc61cd8b2509c6137c27084dd05e22b045618abb08a22acc49980bb137e0ff60ce8f1a85e30e6c0f88b3d164a003427184df09c20ff45e981b305e226f44e088971376103c20c8bc717b20fdc2a390990d9e1a7420643fd83e22c9400684e309be13745e983fd07fe2b1455f88f7257e)) (q (ReplayFast.packedGroup 6 0x31e16f8b910d0a1f42053c7030c02113204cc0a7070208840eb8098814f20b422d822106c61be406380a70306011c1f78155013230d409843ef8442029c0c1882d08b6110c023827308ba0fbc0438008814f05dc05380c7905a117422d822106c61be41398425018e456c04c40c78442004c0c184e702aa031c5aa802c82ab019426940c7818e03047cc401380262eb2053cfc1013308841b180990116021c37a882d04e611740aa80090046029c5ab842f09ce321c7fc8b94814f20b422e845b0132021c045822104e6055400483ef00460d8c37b837b00e64af485580b908123d3c0bf80a7081610342578c0b1f7d10362068a1c88170264416845d02aa021c045822104e6002405c840908b60fbc7a790848813088443f81771d450556416845b04e60e8204cc09904420d8c37c882d04e63cf40c1883502aa10248468eb307e7116c1f9845c8813088441a86f9136e3cf40c08cc3009e116c22e916b07e70fbc22641619a1e25446594153a3a6137a04cc16104420d8c37a882d257a42ac0a981811e7a3b7c0c1868902aa014c3d68d5701320cc485a8dcf054e0fcc02580c5019602942028f8b1c36120416b84bb0d290fce6ab80531b9e0a9c65391af141e1f1c7ae409987e6096496c809904d50fce04c90b082a7014c0b0822106c61bdc41690ab02ce095c12880871aae0dec7178da307e605fc6858153057e3ebc2cc878117221ee418682e31b9e17fc04c82a087e701cc13981771b4e329c8d78d53194e355c6d98aad148e02e45208a4313f2133c1ee4161a15605844168099916622dc48c8a41148602644fc40a784420d8c37a827302fe060c4d286df0aa6029c19843a1835e1d2a1c5c2c10ce646420f7c5bd003e1b3c36a84230c5a176c22681fb06c507261c581ef215620b438d801f0b12160457983a713da07221c5c1ef1dfe07ec855871b003e16242c083a70716166c61f438ba076167c0e441ef9dfe07ec416871b003e07bc001887a83df150400f8a9f23a207bc25943858d9214da054c0a920490dee34482511ee90dae11084e10e963ff21b3c0bb0171082617a8a9681df15fc4c840998eaa49d2029c20900a6026462280ef07e6452a104cd4b01de38446fc91050f061f5c1048367193908266a58099188a37e488287830fae010c0778e11008a22d41b540ef8d0202646228b271a863d7a04cc20900a6026427d80ee86d7460c70340ef9bf208243408d4b1c22385470640998132383c1b580ef07763ada1b5c681041302647078c9d00a608244cc8e0706da37e4205836a86db10b42d0436b80a6266470383b31b5e352c6fc8c65220a0eec3bd8ecd217a2f541bd42098132383c07791cb1ebd03be1f985a081330264029820909f637e407787c11b42352c2078e11221631947a184091c0216ac703420981de352c04c840f1c2232740fe8df907e6127c51e40ef8f8236846a580350132103c708805307820f0c1b68e011bf2381c61584fb086e242464e40998132381c1dd840f1c2214b45d880af1a9636bc11480350b26442c3bd87830efa3b243a2884301de38041b4805b0aaa432442d838b041244741d084910136142c10a85e10bbe035c324814b0bea0e8a077c3bb1c2239d46fc838518c902662078e110b220dac2b880730a5a352c1148035091e38041eb855509263274885841101321dec077850a8927016c6a580350452103c708859106d602cc4e78daf22160274864838b0ef608541308ec90e46026c41383a1029e0ea2247c3bb1c220f146fc840918c9103e247842d1a96014c1d989990d0236bc7038407193a1ad42078e0c891f014c6fc83c31332381c3ae8c6486db0f041e18e011cea37e2077c5ed00b60da47648ecd0e460db41d0849301de382c24784a487e7108421783f28bf310842d041cd908a30820e3c1c7039a082a2fbc1591f5117764f98a1912264b8c50d45c79db2185a2e1c911124610f449245a992d223fc4aa92e312cd16861e784a885970b2c2338e128b2f139419287a28af70b348b445799bca1b3c37d80848acb07ec77f44078aca0f3c5938407085a435c2e4924f0d3202345ea8459162608040fd8f3d1e9a1bcc77f932506be1f6c97a925916c62a746e880f88acb10b42e4924f0d322f5458981fb24a11526151924c8a77023c76f429385263eac2c3413182622892207c77b1d9a103c4c190bc8a6f1b3c272452386420aca277c21d09dd0a961528c9a8a2b00f401b80431821079631981e482bf092c0af43918296085403e83908a1334b477744ff9dde2f8227ec57125c50e060fb838089d7011c0178b0322e619e2271c219263d0ece2d0826b205e008c055808d0b821a7c1a3871b1e021684119836303f21b6c32085470c66484411883b289c308847eb44df8842113226ec6f90e0620da26cd1930c9d135e24186051bad13561528ee089a7017c22641e183c2245225cd15d00c2405402f8526896f361c258c02b1cb1128e24086d6893f3844706841919391276493891503c2248a24dc6191156250c261894685030a0405c4477a2ba01148a991730ff2153a233c2bf159111964ae8a4514421ecc520445787e225f220dcacd141d105660b8c5f184e319c0568c62882723ac8984069854e441c034440d922628644f9821921d21fda115c0990456427c27e90de880f0f3c12c43ffa3c6) (ReplayFast.packedGroup 6 0x16ec0d2845f08e60bb42948a290cc60dea0d2c483084e449a0b9c17312d206941d28133017246ec23e812b026e12047758791053a286c37b84f914d6078c6e843a582e625a40ac8d3684df4cac8cf41e3834a05cc4b4801f099a130c5278a65070e078c8dc41a582ea05cc4b482dd017214940b9896908de069453283a507563bac22f846d091a044426a85bd04de0cd44ec8767101a46fc1a38a3689ab05cc4b481590756128423784ed003e149c00f85170b761c6c4e5446d82e625a40ac84a1071e3bac29291bb08de007c31e847f08da13541c285370d361e5a29bc46f0c7a05cc4b484ed003e149e9778ae108b51356783925c88db18cc69586410c7a249410c801f09aa172c2ed8a0514ae035485443ab88de007c37b86fd0e06199432c86610b063d5c5148a7124723ef436b8a1b046a0c1c4a78a3704fe371a1d2c0b908de0694532818f0a4a05cc4b484ed124a0564527865f08ba11647f392bb074a1bdc37e8d2b263a3ad4658845f103a0cd440688e50dba46fc31e864123ca449478b8a36834b05cc4b4892502b2007c2fb8df5237211b43268201034a1bdc3818661224e120c2428527187e17d481283f11f7a0eac03285fd165a2dbc521452582e625a4237801f05ba02e426684c3149e29948dc86a522fe198461f446f88de05cc4b48221017229cc38781591a6e20940888137011e286c04c833d06aa081c4958a6488df05cc4b482dd843625220b9c05305ba29ac0b98a7122ee20743fa8525061228a43328163140a11bc63f8a568a4b249416e8a6b02e634ac10b8a4300fa41844118eaf095b03ac06a8a0488df265c7c0417385ba07645358a4302e64c9453981d324f2286a19fd32514e50b76390817284cf0c2419f417397aa05cc5398a6b017211bc2568a7110e620743dd882110ba1ec43b182a30e1e149451482670e4e192c184811104fa19dc30682dd0de22492292c7070a0d12b632c863b0e3e1a0a237ca6b017205cc5398a1b2456074c5388a4303b3196438f807e82e705cc50d81d90e2e18d413a41d982ea29c40b98a1b03b202e2133c309149107660ec8a2922ee2074406825f0a9228dc532818d0d2e130c256845f0f210766320852506121d8c3d88a490e4e044413e834f05b905d65ea8a6a82e72f5415180b902ce14dc19a8337146e1a7c2e281730cca07620b9c9250e322f54535871b017214dc19a8337146e1a7c2e28d2b02ea290c5388119041e007c1338a65098622a42788173028617f4786846f1eae1f7238cc305061628a497c8a708a6f29ac08c82a30a6e29941038d2b0cb241ba29bc1670a6e11b43c881d88e0f09f41469037146d1bc646b88d3143616dc37846fb811e47d4344805314360c1c51446f1868628da373cffb0f6a496a300c33d0d3117f61b38a4e8b23164450842b3856617f416086008db725e450e46d1a2e21a1a367c1e920cd1afe38f81ac8d6b1cdc7f082788d331c3c4a590288d2b07dc0ff8da71dcd1a061678c3a8cbb3b6c32e467988b2116c21783d68cbf116492c845c8cbb30648a78c6c8c9f3e44788925a891f123c180463f8de639bc1274637887e10d2317c51f1b56168a314c9af194d180e8b28052872f41641cb41a7866e069a1b9c33d06e511c632b899e880311c42004235846a36e2219c04b086503ce626917c812b0254079417d8c0605f22c1c5bb0b050ed62f083b4835b06b46a3461f8546337230cc2331aa5148e29182c88c0b240c17a85968c030aac1618cda8bfb34846f582a9056517d637d92aa8bdb396c8728d888baf288c1838a508b872d7c5d4459986ce249a2c8c3671225155649383071229152634e898c83cf132c79d41bb8e1e47aa0b9c821103e1d8c41c817303ce06ea29bc65904cd1456319837489f72f54270c40708b9137e15c8c1a838b0afc15c8d0a824f03044da821b038a049c43b41cb808a0ff45c381cb0261134e06a849e894b1d5479c449fa5c649d42b8881d16ee30c412c44938ba61d443ab8b77109609ec2f482411f95123e78a865f1675110e494896d148e29cc4658a74802f0f1c00b44118a2a41a4611803118f5090e38b824309c901860bb8060881f2b74907403fa42e00fc63e4153803e116c0a9845c88131c5c1218fb688033e4c63d803919c10fbe581801f204201144da847687a7196c75c42038c52176c27441ed803e481a0e9c0530e1e0a8c0b3830503a6175c83088231d5e29ec06a89f483a70c2c0e9821709da249c2e1857125e9074e387807d20c23e24647881d104602cc05c87bb1d5e29ec0f481ed01aa2b6c08882a90576074c83389f682eb05d483041d994d629c41018a1a834f06348064103a21a3cca063c82d018e0f4422d40c787a2012413983ef03b20f4c84b850f0a22152c08180c7025606bc36f81370d0a2e4450e85490346069c466840102a9031e0ec90970a96031a081c1d921f22c9c0ec90970a960f4c7168e31194e355c7198b9100a61adc20c810283b307642178421164e095c20441d9964e108422883ef02aa0124048842f03b210dc20782732156088495e8363111a102a207ce371952389c88787f10f0a48c46ac43ef87de110427d8b271c5a38c46538e25015a355a205c79d11a215dc49644099c7632ac7148e35015a356a1f7c38711b502a604380a8818f095c06341319e16028c0e286e916cd))) (q (q (ReplayFast.packedGroup 6 0x382441a8f3d0a760eec00f81670ae2161c759862f01622e6c20285dd08de11cc6938d9d054e367a239d0c31a5111be2378ceb2186309a237c3e71ac911b61688b8887ab0f540c0445f8d4e0cba21dc4c71ac5109e4208ec2832f09cc0cb44098ba21f9c7b743c788fe0b521dbc5d30e2217a21d5c66b047d0e961228736874734bc341933904863c3a1cac0d514b10e46325830923ed0dee10c916f08762b6a1bbc6e30dd617a21b9c0df14d223b219fc5c9076e032a19bc8cd06610c764fc8a4112ba246452380d5042e3ba46c741e183c2249a17fc33d17550bbe2a283c721e50bb682e835485cb428c76f8be88537176c259421f8616014a020c71f0da1006600c8c39187900661df83c31bc1000e00180410b02006482d801f14660edc2dd80ca80330064001834d0082000c10f801905a61b542e482a3080a02e41dd90f107c606cc65990e5190100660208003043e0eec15185430c8209242e491410ed20b4423f84050031087e02080030c822e82020c00305ca087c93690a70c56010210fc21f04e5000e14d821f05360b94001810285cb21ec36a800384e6000a14dc58916c607246054291884a113213fc6550c1503ae0758eaf06ed09de2e887152025079696f910920fe344a0f1cc2921ca31520e0c18d0d220e8a0d3d0ed202a35a43e141a592fe014a0ccc09102aa116a0cac0af23f205520bac5391d2d05ce5a38dee8297435414d413984e646b2094c2590233158485341158abe429a03fc07f0356045449285fd149e05d40d580cb099a332203fc0b9067e02e408c8a7124f2286c094896920d629ac0e98a4300a602e408c8a7124f2286c38f812900fe25a208cc0b902321c845354119867e1c4c0948969042e05cc52f8115149e052c44984cb104221744d88a1b069a046451483090dce13c4738864e823304a44b48115149e224c0b98a5f0e26208442e89b1143620248cc838f103a203426582170296097c93b8a370df20d5c08c8a6505ca3ddc0ca8a5707b233041b0411982e6297c09489690e2604545278893104221744d88a1b24ee1bd4404905f08be420208ac119034a29cc0f18a6b022a1c4c0b98a5f0c9204a44b4814b003e0c2c1848a1b1452097c51b8a0506ae04e405c8873099e063440e87890f760de413b8f9e8273147493b834d027206645f941a5822a04a44b4801f02320c2c1848a1b14520d3c4c69263180e3bfc34d85bd03f20a4208cc115025225a40f18a6b02e6297c3898217029641d44e488fb0222183422f8486822b29c408a8a73023228dc0b8c3471c3d046608a8a7314e204640e08a1a823329c413f80b9022a29cc0f18a6b02321d8c0b8851514850466538827f01720cdc094896902320694371811514e6078c535801f0ed61efc4ec81a7063a2994514827d0c66102417e82530c21069608a8a7314e209fc05c812912d2078c535801f03ca286c17684c314ca1c9452181710ec620848b74171825225a408c817314be085c0a581a502e10bb610b84f314960bba0f2ca71022a29cc0e0c34f031749a40e481e4822b29c413f80b9025225a40f18a6b080a1c3c80b84cf103a207c3dd8839107e0454177833b0d2240dc43c8d9b1f3e21b42f8862121fe35fa08ac17314be405c41088090e1e28dc08a8a1b0686097c514892506b20bb422f817314be04a44b4814b140a03548f38a6519763db208aca3702e6297c0948969202e207c41c881d16ee20843b184cf0e3e085c0a588d711a604641b9833d03a6241c80c81710382299408a8a43060a07a40c580310d5228a437785890b9646844928a0504f2183435a85930d8d09fe93c8a1b025225a40f18a6b264a29cc0e98a430e3e014c03fc3051452196c03f41e383c6115452141e3825225a40b98a5f08a224941c88a56834b01f4492412997aa088413f8a1b034a29c447a871f097a137431d81290fd23dea0d2c27f14363b3c539822103c606944928a6b04321fdc40e88230f763abc1d283630dee0dec514815702f6097c17f8073146e09f436780ea86f709fc50d892514d63b3c539817314be0e940d281e31a161fdc4118eaf1042202440e821911ae234c1ac81510baa0dec5218395140a0354997836101d600c404a43a594360d3437880b886f70694923427f94d605cc52f827f14e234ac0d289250432418441088230f622174757837b145205ec03984ac86f70c1c68293131ff509fe0d2818100e609fc4118eaf124a29ac10c84ac84ff0dec0d2871f11ea2494535821904fe18cc7d18a7286f70694110817f0e3e23d4535801f04fe18cc53984cf099602e46638a4e84ff0a8c69790330565078e19a81a50302023c04c41a5826604dc05c8a1b034a0cd419e90ab14e506961108137143604cc05c811114d606940f1827f14e624943008a4f099e086400f9017103e20e475989d90dca299451b86a91ff109fe09980b90442249400f8eff068e28dc0c68cb1149e09fc37d8a7084ff1afc829906e83c706945358d2b0e1e145453941a5826e286c0958a6b034a1c24695870f11ea4af443a8a731452014c1a3863320b228dc13f8d3a834b29ac08881330172081c5328221026e286c00f81e314e6069423f8f231d65078e53589250c0213d45278a371eb6116a0d2c92502e6297c8308821101204cc05c801f0d3a1c6c4408fb7146e06346588a4f1eae) (ReplayFast.packedGroup 6 0x2600f800889bf007c60344d5803e21a225ec01f13e112e600f91aa895b007c35044a7803e4aaa24dc01f22d5126600f8f4e8917007c828447b803e176a239c01f198d11be00f85528883007c759443d803e3aaa1d5c3ab15fd06ce68f8ccd03663a22205c3451d4223c21f7c0250d0d0f1e1ab83c6870b102c4b9849a85c7151c80e85db07090176171805d1a7d006600c8ddb1baa0f0461b421b8436331c7b087490e0a0fba21dcef91f4510e638f87348827009412c440f85c242ca136c5eb04da36647fb440990623122098c04b02610cde00f804503720cda1ffc37910390d2609e82df05b60d24340432984420ca2190c32107fd0fe68cd81b31acd0fde7318ddd0dc234521f8c4b90266139c81041cb839609621f6c54b04690f9e080860487bf146412691688633441411b92df007632da165cfc91e41088e20381b5885a12a20d7c01f0a5105fe110817582ea491c18c817582ea088c22e845b084205fc240801f0d0a151423e81af23620f7c44f417f84461174210842f08b6007c0bf818101da01241658f4f046606d21eac01f00460074676417582ea04040278223090211f43428d2f23620f540a983df8ac20b921eac175063312041ba41758e9605d4165c319030105d67eb863b1ff9051e1658d04828b14f40ba400f828a051c00743c7831a07d21d1caa11d3d0dfe00880fe806f00dc1bf437b97f642ca1b8c8c301610ce62bf8684865f39f47458ccf015a3622150ccbd1cd239b40568d6e84e71c7432d802520d9080e03e837a83e715142c541df8abe15745cc926c83ab19b43388673073506de04b8f7d04c506a67a990111e7105761e68065202a12340ae83cd22ba01948768091202a06dc721801f03aa151c0ef8de52612170412486a503520d7c1ae849883bf057472183cd00ca007c0ea926d0f9905765ea81b70c6e0f3422d415b948e28bc6cd8a40829b485412b91468207007c0f9857903dd03ee38b83a281c303ec01280e1091903f61f6844c81f7161438f836303ee20b401280e104e609d499c8d2f0d0610e424184d70c2e195420983f707e21162070c257004a1c7c1b181f903ee1e4c4168545257a19a413982530b1215fc47980e108fa2be48478df70746195430f873d06da17e420a84c701fa0034742899b1b060dc474540e18e7a092206bc57b0e96445a038cd3b05563622016c0d71e823d64204402597aa080c19780e107be009407d815d22c20a84799802d078e431a016c02d08b2009400f80e101f6116c8b085870d4a3ccc1518405079e0eec1a6843a805b038400f802501f6150c016820308fe431c1ea875a805b00940a6860d0ae200b41e78102805b0cbc07083df003e095c01280fb0a86094c0ad844f03be01c40ae8d7b22c20a84799858705aa0d34065805123a60fe4016415b829a009430685710207056c01285430b16157c0708103221a0cbc1ef80fb207e30b42e3835f05a90cbe01280fb029a18342b883e7105a056c863847b08fe00942a18339065e113c2c592d9003e0f9c20785db105a095c07d8d03040a0a441f9805111710cbe01280e107ce103c79982a30a8620b419c84050006007c22d83bb079e161c353832f08da13bc816843a865f146c19782d5015e07dc0ff819b1b4e3efa207c51f0bf6103a1f3c33901c200942a1835f0686040c322844f0b4d0ce607083df000600940a685430b420ce41af83450686032c08186451a6a169c220845310be324a19cc5a101c2007c12b8543004a094c416845d08b210f41f38ee50a363ccc236829303fe066c19c80cb00a2233221ec6ff0bb2176c207c5ff22990f9e057882d08ba11640a6802501f618342b8903b03f608141b186f70942056a070c02524ca0f7c0a6860d0ae2014c070834f12fe24044b892e31f8d03860298eff041a01fc7e3843d01c10f7e1298fdf04050f5616990ce852f16d42658f4684571a747fc420397aa077e012814d0c1a15c40adc07f0b5203844ca8a6d14ba1c4465240e19222280c33a8a06807f0a9c67e40258c762f542bf801f0cfa19ec0ef85a3007e16241198257000605342b8847f0902076c01284b71aca34c46138d831aea35f401b918316f2221a012c05303b600ac2ee82b907ce117470d8025086900fe00f8233052e094c12b85890a8615c422580e1040634b40ad803f08f62f5422e8405005640142ee403f8b12094c00f85430cfa19ec2bf81df01c2080c696815b086e095c14b844b0006014c5a585390b4618cc2b883df06c60d540d5906b08ba10141ea803f176a374c11587830e9a42546dd43df844a0d7426f85dc81c30384112845a87ab1cf424242338afe19ec33e82330b4a077a14bc29709da05342b885a8852f05340cfcbd512cd05360a6819f052e0f54381906f24150f560cf829707aa4b6434d84e887ab0a5c0cf801f094e2cb404c429784ae067c129829725a638242bf8edf0266007c2a1809905a60f7c1aa4297826e040a0cfc3d50902067c129840e833f0f542c4825708fe1a2479e853b0b02000c099801f0a863c2c057829710be04dc5ea904908b240ec2ed862d033e37ec2eb8a10881f0f542c482570a761604001854308de103c099840501963a62207c6891c12007c5dc8133026e2f543228761098e0d5420780b909163cb2237c62d07aa16241108eff0e3613e476782570d12)) (q (ReplayFast.packedGroup 6 0x962005cbd5004a00f42a380030016002400e871b0b763bfc0fc898b003e169c0f78085a166096200fc54700062f5401e801d0b763bfc0fc898b0016002410680250af206d436480990b5e02140f78cc3034a014c5418f4b1105007600581b501da009400e80a70dfa17ec777801e81db1c7c605401d8006151c5ea91410a36002c04c8009007a10140128b5b06c607dc05384370862108c25d80ed1986111460184e521c2196400e8125172903b64d688d11c4e36d46548e4f1c39029e5ea845b00172f54012803d0a8e000c6f2822300160f5c2278cdf065a0dec12c400b97aa37941dd803d080a002c2648c0b0b3e1c7c3c9836303ee12ec045c4c707c5002e0018bd50a8e00f42dd8eff03f2262c0128579215601cc6e480528007000c005829d24220a644408d768017000c04580a7003a093c8668519001649b206bc4071de1029e5ea803c81170404082808b014e000c0ee8413090d029e0048e4d21d9022e001808b17aa00f41c191e481172f5401e810100060774244402992ee119c672400380062f5401e80290116035c053801500460414086810102120f4c087848881af16a412982f525ea023485f8c7906be0e9a053c08d00520a7c0018bd5007a022c2d480a711e642fc1d3835d00062f54014829f007a022c8a0888b0b52035c05388f3217e0e9c6718141041642448fe40d780062f5401e802901160a7c05388f3217e4762053d14124da07fc17b8bc106be31e2045c5bd0b7606bc1268ec503f204142894029800616a46bb85ff0c124c94045400b87922202001c029044a000c88f8028800700a4001871d014e3e9c2dd84df001607e41188300814f00a4001871d217e002a045c4830c36121a005c42d084611441d8907c800709cc853811525b2158c18081f900063e9c2df40038232002c001836d084641f2014c03d086200a4004803d0a8e00942ff808b25ea2e22045c3c904b100a60148365005200f419c854b1aee07740454029876600a49928d77014e222c59d40a7a64a35dc10e839e811745a424340298052182401e842d090500a60148099014e25bc0458afc814f0024014809924da429c12c8bdb01160a7c7b684c70239022e00a8d231a1203e2014c0091a6609641ae835f0c0e093417a87fb011a06ba004c0a700524574095808b0012035c817835f06aa43b493682571aee00f42a38b63191a475497a92ff053a13a410084b281af04ac0458029034e11dc01e80a716c6455c81c88ed06ba0fbc0da8659020d029e00480290256022c0d38625091900a6095803d005204cc1c0821a8053116c095808b001235dc936825706aa00a45b1835f007a3d6c1d08b27011a120c6eb8c79092a0a6a014c35d0d0a3bbc97a854722b220ac06b80290b49022e004812b007a116c5938423011a0d741af8c7901da022c964925e811700f4211845b00120234095835f18f203b41288b2723aa055480a848d24da095c5a1823505f635dc0ae84b90c1a191c1a6807300a60c746b3852b070a24b2004c19902560d742208053007a16f422d85bb033204ac3668ecf0da6160c36a835d1182094427380092016108c5938483118603ec0538cb500e6022c5228aab141d022e5d490590819002601e812b0daa16f435d81990116021c1ae874b07020024218842306e10666095834f034e1b54593848c825700f409585bb0b7a01cc22d82570af2026477f90ed04a207e476280531b92040c78f82d6825700f4095813588620922095c047007a108c04691d50132066208ec2bd09f6287201ec5c9026a11741ba811d098a4c941a790b9007a164404e8a1c807b131422e808d026a0dd44cc803d013a04ac26d849682570a8c89385eb10de1c2a04ecbf9193900f6262845d011a04d486b8375085206bc2c6899908b210dc4a084e1067e014c1dd830b025619cc1388e5b1cfa36fc01e8531013a0df41f2412b91b204ac4af44fb9c1a47bc74344c588ba04d40468f2f06ea04744cc842908b2138412b903b04023cf49928881069e3d3485c84c50b320cfc28084fb1ba11406241805310de0c2c280895e8b3304d422e808d1e5e0dd422c8999264a04741a7903b04023d3485c84c5110210a4270870b09f72cec7b444c58b221314664433f8b32294209ac45d0b9218cc02981350b921b5419f900104921204138413589f61724320833f2002151c892802522f604ae923808f026a04ac4f082591cba0f5a2e8c4b301fa151c8d044b98536080425c45c78c4e1b2404281ee8b8b145414d45a9811e1a22136c0af04d90fbe38f83ee88f705fc1eb434b9346341207ec1af08f603f2162c35b01aa0d2a0e3c1c716b50aee2d482c51a9a0aec6ac42c5858a0afc6f845a999ce071468242e3943233a44f9401f803e0b8a10dc01f04350dce00f83728083007c02045a5803e268214dc01f053503ee00f80fa824f007c0934243803e090a054c01f0151004e00f80128b47007c31c43a1803e0e82284c01f0a110a4e00f829288af007c22b4085803e02122c5c01f18d107c600f81f08b0f007c2c34583803e25122c0c01f119915e600f88328277007c09d455d803e1cb22a9c01f16f5152e00f8c608a77007c7c14537803e39ea294c01f13a1149e00f8a788a4b007c64b41ad803e06b228ac01f23a513e600f8cf489e3007c8ad44e9803e2ee2273c01f175d) (ReplayFast.packedGroup 6 0xbdc067932508c1033e17382f7122601fc50c842b227a392450f80b30996008c50880cf039d0b9e4ab82f71146229c489807f14324c9450f84cb05cd0bde50c80b914fa13342618a17142208ac17b822108810bde45188a7122601fc50c895705cf049c4f9409b80fe174c50c82191e7233a41ee881d104644dc7a488470a5a01fc2e98b770e6e016476b8593045a1eec01882f70e3e286438a80b9114e287c17390dd01362d6c1bc8335063d0bde0c5835101710bb62b985cf22750af6162859301350ad62128e46839f13c40e7427787b209da04dc73700b2025c018809a834f043c0d38792853b101422e429b86ca009497a414d8b860532142cd950db109d622283b8803300646124273921e121a138c5d31fb509be1e8848c84cb0acc15185230f55090e2c083328477335c78942318696347202ac27b0e6e015200dce05056a370a008c0110036021c24d422f87de1a0a112c43507d6116a111c63708b904a6094827a82571c5475a8823108e3abc40e87bb16ee20a40c784c304320d6c2e9836f01aa0b1413d8ed726620f7454a913700ae155c04b80b70a5a04ac05f421b8dee122a109c6b7047614147e841f981aa08541ce41ef8b6a0d9c49441eb80fe081c89d85d31401077e03f8a4d13f6246c45d812712bd0736072876c839310f417d41b7899a09ba0dac42f019506963af87450343000404041998d2617b20cac4250bd506266fe8d4f1c2e07f46504187a21e31420adc5d90b590066153801882ab0b942b085690d0d04fe2bf86570d0d04e62498a7a826b00c403a872a824f174c06a835b0432465c6de859525c6008c40e882900ea01e45bb8ed70e6e164c04b812b0137026c09381ea82570e341b09113001e1e3a093c0d5024d04a602c80be824f06340c486b4824b0f6c64240bf8b26025c018808105621cfc3a182610a1602fc1428264823f133c79c881f107e20e440e87bb10521c3c1ab86c5206e06340df869110e202d436185f1045e0b141b080d3036d0476004830282331d542794115967e36ba00ac01507a9043e0238ff48213006c0ca41078186049a06bc50f01ad0416151800282070f0424840fb8fc60aca077c10110e9025601c809481db307c0e640d78a2e115a046c8c307e5022e0bf81f2807b2f54004401d8426084449140098006002401e808b011a1704352842d01ae0a8c20284c70039035e001803d069a422a045c003069e3bfc0fd803d0392162c767871b0b7a0024082813923a20e9c25983ad08b500260048002804f0d0c1af835d004d008e1de932e8013040c07780ed007a002493680230706375c012841300c6035a011c03d001203bc1c183bb01da1014011813d0115008e01e800907061234004803d01da0e0c07d8023172903ee0778009099200f4076810324da095c5a1825107063c9c7b286670ff60d7c08f82d48013002407780ed007a16bc0838343069a0d7c1ae8027021210b466180fa8213040c01280ed007a10b46eb410781de041c07092b2820f0234004825912a603bc08180ed007a101408381350546120409e8cc311a20072083c03d05ae0b7c080813f0b8a116a081cd7701df041c077803d089e03bc01e85650212000c08191d1001212cc4a98128821300f42b285bd0b76171c2a98e3923a215842be84b281df03bc00191f508b503be01e85bb0b7a000c08380ef020a0e9c22d41058c82000a077c63501de154a076c0ed020a000c08491f506ea0e9a084c0ed020a00f4084838324da35dc0128de5097a3fe40d08f2713c9042600186410d3a3f748fa83a6820b000c1a78d77007a108c076800306be04142c48587004a094c2a087fb0a6e36ac0ff8acb23b10416076803d06be02349368d77000610b4211926b0a6e31e47fc81a116863c9c333825904963bc2076c03d01da150408481df095a34cc01280090006152c3b491e106ca12ec0c38f730bd60412084c0ed01c2150496c81c90b8103b607680030a9249b46bb803d0212043c25384b508fe04d2087c03d01da000c2a481091ff235dc816800904b2435416f824b09f10426046926a81db03b4083c34f000504162d7807f01722b9444785d31e9629bc51a8a5d1246289c3868691072903ee0ad80b881db00f4076859f0b3a12ec100859b001209644a984b281db02342e0401d8a7e360a005c35f0b2d000e005800300e200745ea803d089e16bc50c807f1226138c509401d97aa00f400e85410016000c004825301da473c08c811505fa12cc0678f3d00a6069403886db1202127c4b840ed97aa002c99c803d1a5e090c6bb800b06724ce45ea803d1a5e090c00e8541035e167c38f80e104ea0db44978dd6803b000c0058071003a101c00e83bb17aa00f4202800b0d0a287407689a71f160944001828881db00745ea803d0006101c22783d70596096200ec0fb01da002c3428bd500120d741af8259003a0fea07dc0ed00161a1404c83fa81db002c001807180a60e5c03840a7849e0dfc379401d9dbe1a245f093050c7d002e5ea80a70006007411183bb00162d8c0128669007a101412880ed0862014c2ad80fb0f0e36143e28de681f732cc6b28e570fa63692076c01d079a029e00e822300162d8c01292f5003f02141eb401d97aa002c5b191570daa456401280030012007422d8d7724da00f421885d104020dcc176401d8d56)))) (q (q (q (ReplayFast.packedGroup 6 0x44e09980cb0096031411582211b4e42ac38d815902ae05dc5ab825902262f8428c86cb085e375a08bc00506aa02642578383004a326c7784113974a0962019c13d013e04dc1a780cb17aa044400980b306ba369c0a180b9003a00cc50189231a220ea204fc09f01f703845a1409f827a00f40658bd5002610bc09b80cb080a0a8c08880b300fe498c0198a0312ce29b44918d8b06563d72019c0b9006624a45c68916806701fc38a80b9080a218c26788e311be2824093896c8027028c1a2834706862d548a1800500661c7c00991d70a12027c07d83330536484446440fb8e3e04fc1fe80fb082608cc97a8ba4813f1c7c1a1800503fe160419192d7008a2a5c20982b2802700cc38f80a306860d1447a822116aa004c2848b5703720314199882b24222f42019c0a306860d1c019802f16060884050809f118e1b7c0898c9b0de6104a089c0a3068600cc0178b030142027c36f8221190e0d140658bd516aa012c7859143022630741218cf30dfe11e47bc8fa50119044e01782211606028404f86df118e032c8a1857b03ba3de43d64033814600cc1a280cb085e1232019c0a3068a450c5aa834300660c8c11a92110a86044c12c82f305ea0d7400588610892082a089c0a3068a4084089835d0e09044e0518345068600cc065832520423fe45aa921107da058c5ca403381460d140198221261a2d54065842f032a2e52019c05301460d1c1a190cf00663074306811d068600141a38345066a02cc03f80b902261c3408b830b13ce299a08ec0a3068e0d0c0028113061629d2051c11f033623c437a833100661bdc2058793023a0484051825f055e0a5400290cf02622a441324121823e066c47886f5066200cc28f850f0a2e102c3c9811d043a1bcc09081cb08da45a439e8348824313bc08fcb552286047c7f48f0b009602843c583310dea14241b1822123ae0a8c12f812104ae1cf4149882d1eda032c20280b300fe02e408984c708861c340914121823e2d547858fe901420cc437a83630442475c35186ff0dfa3eac8a1882d0012032c32181af0242405412883cd0add048608f8b551e163fa405083310dea0d8c11091d704be1bfc04f882d0196096485982910cf1047e5aa8149004a047c38f836303ee39ac09092f52421048645e811f8292009441680b3023a047c37a86a906c60884090825f033e0964039805300fe131c24e88491f8d067e4168149023a047c37a86ff0d520d8c110812103f608340cf4121824200120cfc241105a032c12f90b3052202cc03f8113093a067c06a89e904f5067e50389fd044e27d20a4c2c905be001208fc82d228604740128337029200cc08f8259219e1bdc10488068293450c19b80cb205a101408e80b3066207dc0ff85810d2a0d8c6d3804d0e121bdc0908005075e02e408984c7024712746fd81e31f8e05bc4314121898e0aea08fd1430066096428b90cf075e093a08ecbd50012253a08cc25f0009045e490892917fe249a089c0b312aa067c47f80d500fe174c2768219266200243a88eaf129e2ddc411896d04f2419480b825b12ca3b8c05c40f987860f8204dc09b00fd03d642c8004819f0d34002409b8136067a05fcb8312b9026e47f88851112026c10c871512aa174c90d896d06a210ac4b284bf10ca04644ad409b91fe02e41b78954812b074416b400597aa001203ac0750226370203cceef004a4ce201ccf39103e20fc41c881d0f76086438a8691037e1b143728871206e0cec4368eed016e03d413182830f361e643af88310242188401c87b280eb3ce440f88390432047c08b86e48073192c1ac8f39103e20fc410885d0f621d8c40e871506121c9c82291b5072246342f880f500f215d4123878f0f1a1d7c41887390246188c14583b50d89001603f800512ae033c50c8039143a02fc5058309236a0524489809b00ea3ce441482191146229c4f982e3012a0b1205fc07f1432244c002803901f2033c79c881d16ee3f7c7f589f2813701fc50c8913019e0f744f940399432244c03f80cf0432228c45387150136047401c83351e5a04644f94039823a287c1738c5b013602e4334800512ae2864489807f019e3ce440f8839103a1eec10c88a3114e02fc50b8277141a40dc37280f5037e00e408f4277922601fc50c8f5b0bd609dc50940bf8b6a16c42d98f39103e20fc41c881d101a1fd44ec89d50d1e48847b58039022602d477686b10bde213c76687fd0a161c8c88d84690732321204dc913019e06ac04d89f2800b002411080050e3e10e40ba80bf057a02e44bd8fc31f2a283c0aa847304ae316c65742bd817e287c0028439142a23d45058151257a0cd450c891300fe033c79c8823108e20745bb88290432228c45387150d3227cc17185d307ba3b5c15e8a94817f0474002c005142e287417381671432244c03f80cf1e72208c423881d0f762ddc45188a713e60b8c2e983dd1dae1cdc1db92350166155c02c85751c920d9c05f4005943a2864489807f019e3ce441188471146229c00280b913e648d409542e79432244c03f80cf1e72208c4238715152a27ca0e7c5b50b620bb438a87770eea1d1c76081cf2056409c068911a839f3ce44118eaf103a1fd410c80b721c62b7c64290e714a500169928a1f0d1e04cc50e82211432244c03f80cf1e721d0438a930d142a192400289f2819f) (ReplayFast.packedGroup 6 0x5f2042ca03002201c401c800700ea27e421c89ff11ea27d41a280b900fe022c0a88653047a0e3c267822102ea359a038c07112a901d62c488f5011e021423d40718072001c1a1800500221c7c50180df0b121a1c32d8053060a27d2003ca0300e2001c5e48075140601c400380d10e3e1e4c1b181f7017225540028039000e037c17f81ad01de117a06fc1d313f10346501807101f6001a03aca0300e24af40034071807200440b88a088023280c00880d1151500e64fb807501ce2554110807117aa1c7c21c88f5257a27fc4fa8335140601fc0458a0912221a440f389fb007202e44bd89f90ca227f44c98b39088100e627a84cf007101c607380710022037a073cbd50012280c18180d080eb01c406884ed001201d41818a0880eb27dc5ea807f00ea280c3488007042e1c7c93c8793000a0cd40e981e713f227ec2c481d9035a4bd44ff903913ea118c5004075817227dc5ea807f14060cec450889d00ea244206fc0071519034e5ea80091fa903465038011800e0044504407b869a087c0024011802201ec0024011843e0044059d325017100463898955044242ac4628335002227dc5008207037a044498689fe80231a7438d822109da00247db862d004a045c059801109460602008c221104a117400886891de502ce276808f08b901ee276800924cd001e4888a07000e01ec03f813324ea208c7578759016612ac073407b80f6001410f895480f7001c4aa805300fe45dc40e834d0e1e034406986b900f619d412f85df0cde0de44fb40d3a2ee208c423881f107e0864387904f0bca179c2bb86730dd60c5462384c10a3a06745448a87089e2a12068c07f22ee208c423881f107e1c3c06885e50bce19cc36040d180fe45dc40e87bb043a0d341b186f7035616d4450889d00f6097c4fb813520ce09f409e8254800f02e4003800501a2281c267807f11423ce4176881d103e1eec41f80d313ee0d0c8fa819513f1034e267870f0d220cec5c688711b3640dc361861310cd0346003800501a2034c4aa88a1113a27dc19d807481a7239c47485b7150103461a1825f140e01ee0df8954800f001c03f8a070432133c19e843b0dd648dc4fc868d20aa16cc91589fb114222740e781a9089e27f2003c07f0e1e0564814800701a6034405d902b099e218c30082190376207c3f98821101216d414b93290746107c20e80f90dd6173444c87cf0fb201ec7648ecd0ffa1d1c307881b07d202048cc9181101d035e93c8004815740d4002408d8432085c47f408b92220864038cbd51405005e1e78257004a005c2b88bd500e201fc2258147000a0234520891925c627e2038c5a10e7a2f541298257002e00940628149030215142b8807f11fe259c4ae808d000a051c045896b0afe04b4457838900e1022e10c86750dda0b0c67240298052014a038c1dd238614941fa83d280db14f411f877f1aba1e0c3a6877b04c20eac6459119212a43ac0e64017802e01b40978bd500e213749044071809e054a036c54517aa001400b804f090201b48e78153020201c2036c00509021c7c1b280ef00e1005e240854508fa0bbc00b806d0ac2013c0458af9022215c42168529023e4ce419a827f03da035c228807f015604f404680b9098e290438a81ea815703fc452406d85de070c17784811a5e01b438f9032811b0db42fc85450776009422d808d018a047c027847d025e14ec0a9856105de4ce413f81ed0b5a037c05588a481bf0d0c134408d8776116c15185f90a8a094c012815b05de07cc44891cf011a157c10280df0602128446e84f9090d056e1dd845b000a0db42fc854504a600942bf93391a5e077c046844d040a037c486815b09f204b20efc3bb08b60db401293390afe00142fc854500da056c09681c3859a03820adc47d0386056c8e141d18712054a036c58904a6095c90088f300da3e920e5ca2d12da29bc1748a74837f0ba44fa41b992b60cec4b641b7891e402a00dc0ed1ca20efc0db90590035006600c8c40836f310c6a282ab1a7106be0028a2b05c2002403f80a522f60c2c32e8cd1124e281c536824524ea174c75640fd81fa116a0cfc8bf03bd066e03f8a7514de24a44778a08832b0eec04c4193854e379a078c0f10291051e233814683233a3c7468ccb1d0e39e429a86b71d8d0476004811c82ef0d64329831682d303546de4163801208920acc219036d03c693780c281c7038c1b0816901e2178a09ac1e90322064c01181351b7901d60c6870d099e13d403a415789a249d202dc211041e23fa02bc2b100ae016c11e414d865e3a42098c34f000904b6012848682470d0c0024121a5fe053208fc2d71a82001208ec22308b5045e1158440820f041c3ac40c986860be2020c50d0a2e158c2b3856b00820a92061c2d5055a0012060c0c301823c4a062c2db05660012050c0c9019602844c440a58136257a033c06705520afc69e406799fe0a9c673403394560012017c033018a29dc0968033018a10cc53b821d005e2d6c37b800500260294382852708de019c1578413095d0296062803314ee00bc3c9803d022e29dc0178005009610f406080a500a640d48bd848103b5045e00281139456014a062c1330442369c0ac815702ee00cc8a180cb002603141aa92bd022d031609982211b4e056402580c5019600f438d822b022600942178bbd09ad)) (q (ReplayFast.packedGroup 6 0xfc401980531f1a119a019c02b07e2015a015c021000a012403082510056005c029848120b21a14080803301522f542d28179036e21fc0d18370805701240108067006602640338049004200cc02e8065004201240338033010e0d7c023825100c200ac0db86e906420c8c02f80a9016100ae01080050056394202fc6e917aa230a019c04704a201848ae8091021e017c0e380530dee3ae401940678092011c1288061004201e447981a70266095c83c8685257a38241aa80870c32090a024c0210006001402b804904a2014c15382bf08ce07146d8807507da3cac0338c73015a108467d407582fe0084002805308ce0afc153804921da45741e9921119f9015e010800500ae01c60e2805280af0084002805700e20dac5ea829d0ea501c6038825704a20d7c02990ed0042001420d82bf1456466c7ef930723fe165c86d407180e2095c5ea829d00ae1c7c010800506d61a1c0298121054e0afc8c740718042001412b90ed00ae1c7c97a868700a6484409082bf21e1019620284a880bb008400180a91f7e12a202bc021028e0012022cb011a0d009e339814c8043008409b8bd5004e01141e8845c808b009c12b8045077600246b5825105463f3c1e68459086e08e45a79022808b1174013c02708aa009c1c18021027a01cc010840504ae094401383bb007a014c1518f8b000e02245a1926709f200bc66b804500fe131c02b8fc707ba127202bc02f05460c643c087b905c244cc18782d11cb2066441e4045859a0b4c144402797aa008480a806507e24574876825104ae011c08880730012009c029848108b610840a984370276168c5de8191063a3f1c24e8b831a56080a013c02108b6002480a83f104ae101408882a300e62d0c8729267021201fc80184b719660c746db85e11706322c1018e208043009c1e88027011e009c02280a504ae00f4137860d00a60eec1518251079a3f3c0104045804e0eec15184051f16095c137860d007a014c12883cd002a008672b8d6b00e6484c6878e3f1cb23694022823f166a05b42f0826700410116909855b1f5900e610a802c806f1c442e99260804f2f5422e8027085e009c0248257006e2d0c69b809906860ca42108498806f094403980530092457400380370c76092416781c900ad00de8c4915d04a2012400482df069a0d0c1ae82690a9e0e1c243827302161572013c0270072095c15181e50ef61e0c76687d7091a059c20280091136116c21b8099080a095c1a682cf20420fdc049911b0569009e01c82a304ae3b3c24680091ad6100411f87830fae10140b1889b004e11ac05c84c7036238b2013c257001235ac1518401047e1e0c3eb889b00a6088498682511d9e1dec75e834d059e009c01b4039a1da457401c8045204211dc0099277043603c201cc07304ae00246b582a3080208fc202878302ba00e41a7834d01720c741fc8d6080af12747e3816900fd00e687281611b9900de8018da51c7e01746ec402d86b603540754023976a0604052401f8c82001200acbd50012008c00d93251d9e2314002808f0d12088438d8015248e0a6400f8383090237447db87da803f008c04782210306050c923802f003623147678689002a0a645ea8009264a02e400e80050e360eec0038411005a009400f402d80fe174c1ad8fb71ca203b40c280370fb21d1c041808101aa016439b87a5078e23840fa402380362f5400388ff00fe259c1ed871511122214052800907764c9405c812b12ca113c115838312c204940168f53071e15c41ec8435204219e200dcbd500120eec0038023014a23fc04d807f00ae259c4b68885111225ac04680310172087400d84c112ca0e0c23a91cd033a09b47c7851d1dc6001414f895b0f5e25640af80c10475006e2e99329003633a2018c4cf00720cec0184057800e008c5ea81d900ae0cd438f866900fe23fc05283bb12c6259c4b688851112023401c80b9068a256c34880710982259481c81ac80e31c542e9932907ba3ce489c85b3103a1d045bb8177074900e638a80d506b6133c80b803107ba00e481340578e3e01fc00388ff01aa2f541dd835b06c62d6c10680b912ce25b444288890e2a133c2528ed500620f7481381b9007320740c680b7016a038c6e0402380ea01fc5ea8057004629bc0388039017101c609984ee8073248c009800704423f345268923042229b40049247088247d41c18111000a335c3b740238046015a018c5d301aa4ca41ee8ce91e7216c4018881d16ee09ec13c80591dea45d404040238626001c1dd803901aa086493a802302ae36f42ca881d0b263bd40188b770f3609ec3a290ee8073023c34480530aaa00e202bc0070ba63f945ea83bb06b601c438a80851476298446f8a7511c624a432480d5043249d401181571b7a207412e803105b2015c18d814f06c102160038bd500e21c542e98fe507760d6c04288ad146222c448b8a3924ea035410c80230c92207490d859505b21acc00d4085810a25ec05c40858e2a133c19d818d248e04446e04071811e1a245378d5f007347d4002401b81aa174c79c913707ba2074296857316ee1eec0948ed6800f2f54003401196860012003c00700720d1c504800700720d0c00280110e3e280c0388221087223d403a807f1222022c4ff817513ea27e40a88653047a0e3c0428571004a095c970801b0b96) (ReplayFast.packedGroup 6 0x3452020c021030200fc5b5809b007e2dac010800b030200d400182a3046e1e0c3af895f085e347c6f481b3023500fe00182a30082012401a82370f061d7c3a281a100160314010841304a60eec01080410092002c0628413007e013401a8003054608dc3c1875f0016005c02988571bcd00fe02080490042060400580c5082615c404d803f008a0eec026c6ab198501160208049008900fe0208049004206044af842f007e0112024c16f00a5011601a8003054608dc0d28782807f00840208181001603142098053078205bc4af8421007e0a82020c0410042002c062841304a63472020c00b0186000c0208405008a011e1a680ca808b010463b84191a35010601a8003054608dc3c187d70aa2343c0018041009a10bc05040419a3614e400580c50042104c0208c771a0a00d400182a3046e1df442187830e8a1dec76480ad1a3239d467e8d1707264444081870100d101061dd83c11f1a345c63b8d1b0b5602b468c4029812a06d200cce95015a3a0a001c00500520114001802f001600840278047004a104c00c8193031100a60028049004215c412c8533000a002c1ae804f003200a4017804717aa0104028815f0a0e1a2497a8053035e3bc420d40518c7e029a027c00500521204023404580160acc01280448033002c01083bb0d560062024c00b00a60ae41538dce808f002c1cb403f878a1aaa014c00b11aa00fc029400b8092011c002802f00e2011c024802f0016001400b802106ba0d7c12c860725ea0fb401440498092011c0058481000a01c402485ff008e002c00b802107da0d741af8ce304b24bd427f4049808e02ac02380050016005c010835d06be096430381470d12092c179804f0202050437484d5158e0374557404780a2002c02380490146027c5ad821d05be1bdc0eb81970bfe080415790b48093011c0da800a808f014491680510172011c1688ea2808f0144005814901a618940058051002e2d0c01091e1008e001c416804900a5011e151800b002e051411c877f1aba01440a480d3051a001c41680471722329c7188e33042638b202ac0d501b202f2028c03d0016005c16782cd0546051411c87810f72014c0108181002e1a14151805105c2001c5ea804880a30c34187823102de1eda024c07f00423f1c269849c8087174c02a400b80860124005802116b61e4c10e93250dea017c055841316e6382486782f31e4a17ca021c049027a0a8c02481ab000e002c0108149004a104c0f287810f9220b43c9807f0302015c1a0804300a242cc24e8cc307ae0182028c00b051e092c0608050808700840c0807f001202940cf80430b6a2f3486140518042014454c404980ba002c0248e090156019c02e80491c12002c01e80750107059c00a809880eb20b40708571000e09f403a89ef0106096c41680e10ae201fc24e85d31dae2ddc4208ec30395020e7b6807f0172127426385d3226e289c536896714c6063c0fc4075905a03842b8800704fa052c28c8511221a01d400a807f017212740e58271144e29b468881f880cf012401082592166090402e8e09001620b43428cc307ae026423240498016012401280ab0092094c012805d0222001c005827d05464c6c04f882d007a019c023806d9dfe111c90c40678042312c8348067015e38cc6538e311c3636cc20b806c80cf328c6e6404980ba002c010804905a22dcc0028003105a11fc838894f098e03cc15c805280930174005804900420964126803d0a9a01d4017882d05c2001c151931b008e14bc01090691ba61e043dc87830fae019c03f4049800a012486182c713d6388a03ac71b1299019e0108e2f00ce0c3c551883d0aee19cc0fe8e3c80cf312c71788531bd901760058149004a017c02e82a30042104c859882d0302330c1eb895d053a3e2c0214063923201862698a4080bf01c4002405d851a002c0a480250042001c416817b00ae19040234057a41a05cc00a895c808f01fc010914909a6362a009c8ff09a6259a005c04704a60094009800b059a00141ae80570af6443400a81670225015e010800b059a00147ef868900ae0eec86180530582396a02bc00b059a0014010910d00a6338c160910123e6106a023c00b059a008412c804700c60f5c002810506be0f9c0178275019a10d45cf404780420964009800b059a015c704847f0d12011a02bc00b059a008412c83df00ae47ec1ae86f280af002c1668049000a00840098689159a014a024c0050042163c16080528027002c1668013009207740128482809300941b2401380161a1497a8e0880171234167800b00260122005c35f06ba0084028848d004a060416785ff19c6104c30392f505e60bd411a820b0016043479889c5008d002e00585152405011e0108c891986106c0294043a48a314a019c0e90e22124a015c65d21c90086010800500a600cc0e2802f0056014c010800500660ae4063803d077618a2019c02b07a2008401984eb000a00ac029825104ae005418580430042001402982a7007a0eec0238e992105010e07b8345137100ce0158053004200142338025057e0a9c1dd8251002a0c2c01980130092011467b8cef008638aa024c86f090900ce01580530042001400a830b04a2119c01282bf007a0eec01940479bb632443e98d9c806700cc83b9082806731d468987d319e100ae01080050056))) (q (q (ReplayFast.packedGroup 6 0x8e06a8dbd00e6134a00fc011005200540298a6d042a001c004800b004e00ac00f80f500f629bc00186bd0045007e00f80b914da19cc0b38fc7023201fc3888d8b008205ac016402980fe00a448c80110076249a014c0070022011c0b380290106033c05c8027008a01cc01f803c808f01fc02592e3017e01fc0ab822d0092011a025c07f1482259c1958a6c8093085403e8042808f0a7445b8126808b01fc00a801d008629044598919116e00c4523404380fe174c0218923246e249a021c07f0ba603546de863114d9010603f85d306b6248c5378a6d1f8e03543378119038228d201cc9231a2200e201fc07f1c4215dc2698926807b018c03f4013802601fa01dc577004d00d690d8126800b0a1400240338546029a000c001175100be000844a805b001400092ec8057000497b40299d9e0012013c0011b09008e0008d82804300046c4400f800235ba005c0011b0d000e6ab8001807a003c0058001005e030a000c001001e011c00140018042000400182a3080a009c01483bb1f16315c01183cb0016008412c844f0595008e00182a3080a0eec7c580010042002c61b83d704a600940118c5918aa10243c64029804e101400580210056096435580288057003c0058025005e0312014c0210002000c1518cc31f16314a013c42f001f00f4010800f002e000462980270776430a013cbd5004e003c00b811c804f003c012801704a6008483480030546061411f877b1d7a008c000802a804700840008053001630bc61b8403189d003e01e802104b2000400182a30016003c01383190ef61e0c76687d700460eec1658021086e10fc60a912d18ae061c6094027801e0f14011c00f004200fc12c400f8042000c151800f0632330c1eb87830fae008c032912c804700840008c52801f003c014848109520eec005811f0006008c5ea834f069a0a040244023804200040298c1918de31ac62e803b0715003e010800100a6000c151800b0452030c0c08c0f046e1dec3c18261005201fc052802700462d2c08a8ebf012e44641a7834d0172016c0c681ef117e246c007802c8053008400084210829009e01082590192000a00cc3ff09ed000601e8027004a00a40138003003201141518fcf005200d400080270032010423f8032804f00a4005811f004e00042028b9b1d31010600c80210052263c00182a30e5d00fe00586aa8067000c1518d6b047e1dec3d3802104b2002c6ee8e53081e3f4a014c027080a000424080170d0a006430180290006333409e833e80530004001800b00521f2a013c027003212c2013c0010902005c00c86030d0a009c1c18a50804f005c34280190c06002c0108259148a1aac8694019804e00640008033009622d40ed4033804200cc20980250032009c20284a907ae002c7e4806b10bd00ce005811f004e01fc2da8405000600842548375000e00541a6834f02ce02e4494904300b6035405d8032804f009c00c8001007e15c412980250016047c19a800305463e2c01a92410f061d34003802f068632cc02a804f008201fc13585d30b1a09e415b8b77084d00fe01082590032002c01f806f0ada1aac7e490b30596114c7788689033d00fe0008007004201fc0138019000608a41eb88b7123200fc1698083105a25740938a40807f008412c802700320f5c51e803500060a8c92087830e8a01fc120804316ee2104000802f1f16002c08f8685069e2914523804d076d009e00c800100a2009c2b88253004a002c08f83bb0006001c1ae802f06be0d0c1a680570016047c19a803500060a8c92087830e9a1dec3d38ebd00fe02e42e9803f00aa010413c8dad0f422ddc0298d970f7a210402c828706ee410202bc993064d009e00c802680a3001c00c802119860eec00080030016094c012811f005e0d741af834300a2002c08f83350042330c2b8803f008232e4027405193260bc2027c02104b236dc2b88040809b10d472083d901b61482020c03500060a8c92087830e9a01541ad877f1aba1dec75e82610a72446484a8d7f0756322c348818d0ba63b0c38680e510820e6c5bb87bb04f6419c1758559203500fe01a8003054649043c187d70a72360465940278776002c010804d04b10066001800b0f96009c01f8021002e096401a800305464904000800b05a600a400c83830d0a01fc12087830e8a001c6658043069a2ddc19f8841076d00a616980288033000400182d3002e00fc0138685148a13ec01a82a324821e04418800b013a01040568a3d084200646248de2804f000c00587cb002e000401f803500060b4c3428027078a013c2028b9b008201fc2da8003054649043c088310a7246447d989272086140c1a9861d06ce32fa027c001007e009c1c1804997aa00540b3819e804f005c00182d30d0a29140138a3d17360102013c01709f610bc210809d015a009c7034041813a106427d403f8042005c12c80010006002c5a184810f9601041dd824100160084355803f069e39948e286b7125101060018017168600d4151853900a601fc2bb892700fa0c4201fc07f000e174c06a834f0e6e1e7c5bb842714e900060108181007e2dac04d80030546002c062803f008201140008f8b004a398a022c021004a2f32000c021030200fc5b5809b006a000c1518021046e1e0c3a2803f16d601042b88bcd01021f5c3af85510002) (ReplayFast.packedGroup 4 0xc2c0118a6c8027001c06a800b00fe00140118a6d148218543cf8895006e090452e864b1b890046025801125c601245c1401180fe174c009400b8d5a002c008816700350046005858906be1ab403c92f508e20d740028007003603540088259006600ba008c07f000a01cc02983051b7a289a005c35f001610e41ae815502ea059c03f80070ba6003c0128001148222cc45b8219243600c451e81070171003e1af807908e210e41ae81550d0a1a0c12b85850caa3cf407e84a880170d7c03f870d0012001c09f80171b221a1c32c81650016003c2da836900222904459812712b9004622e8011000243b40e84017800e095c008803c8027290445988b712ba023401a401181aa01fc09c8012800b2f540048011004a094c002800700fe174c2b8800b0042005c49189290d6e136200bc0090022009412980050042002c029800700fe174c2b8835b25c229bc00b86af03aa29b2002c1310e3601b44f78004802f01fc38680110ae2001c2e992e1119e03540128009002e061412b858901c2035c01e8335024602e42f48493146a344400e88411d4e2ddc3dd837900ee0c7c39b4011800e0d6c004807f0ba600a400a8167003e248c008892703c204640298917042e01fc38a80270cde45dc00c881d12520b64098868b0f2d007e03f801f000e)) (q (ReplayFast.packedGroup 3 0x2c00a8003000a162497a9079145a0c14029400b801a002c003800300fe00440299325017200740118007000a29b452083070086289c03986888023066c523400d8016011c003400b800e0354001807f0016062c95e800c80171c7c003800306ba004c32c800b02aa05d400780250c660004523400b8cb2196c03f800b09fa0042009c71f045d004606a807f002218cc006ca6f001a36f2008c71f01aa002403f887d0cfe002c6de81f10019002e5378a4112ce2a9c992834700fa00e2001c0030032000c00580070106004403f4003800a002c3c980b9067a000a005c01300160066356801b002f001c03f800500a6) (q (ReplayFast.packedGroup 2 0x246400487a9125200740594009800a000c00089270c2a001c491807f1232074c3d4889511fe007448f82dd017100060018009000a0034000800a801b00542c4816725ea16e402940018e3e04fc0018923000a24640e988ff044210e40ba92bd05ca0004012800e80170c0c49440038006002c00b80148007) (ReplayFast.packedGroup 0 0xbd50006248c03f8005000e0004493821f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28618 : (runProg 6 (evenMask 217) (s28618,get4 s28618 0) p28618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h92 h96 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5322 u22 22) u86 86) u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,(R (R Z6679 u44 44) u108 108),Z1922,Z1922⟩,⟨(R u113 Z2952 113),(R (R (R Z7655 u44 44) u92 92) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4034 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1247,(R (R Z5451 u87 87) u120 120),Z1247,Z1247⟩,⟨(R u106 Z2182 106),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3119 u92 92),(R Z7813 u110 110),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4737 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5871,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2514 49),Z7104,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5017,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1737 u42 42),(R (R Z6275 u44 44) u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2683 84),(R Z7281 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5342 u22 22) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z1951 104),(R (R Z6752 u82 82) u92 92),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2989 u42 42),Z7695,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4255 u22 22) u86 86) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z5581 u120 120),Z1287,Z1287⟩,⟨(R Z2240 u108 108),(R Z6979 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4794 u22 22) u72 72) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1478,Z6063,Z1478,Z1478⟩,⟨(R u113 Z2535 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5083 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,Z6428,Z1789,Z1789⟩,⟨(R u113 Z2733 113),(R (R (R Z7338 u44 44) u92 92) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R Z5378 u22 22) u86 86),Z917,Z917⟩,⟨(R u104 Z2006 104),(R Z6819 u92 92),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3010 106),(R Z7737 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z282,(R (R Z4280 u22 22) u86 86),Z282,Z282⟩,⟨Z1303,Z5774,Z1303,Z1303⟩,⟨Z2351,(R (R Z7011 u44 44) u108 108),Z2351,Z2351⟩,Z3199⟩,⟨⟨Z506,(R Z4896 u72 72),Z506,Z506⟩,⟨(R (R Z1526 u22 22) u32 32),Z6139,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u113 Z2568 113),(R Z7226 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3352⟩,⟨⟨Z696,Z5152,Z696,Z696⟩,⟨Z1828,Z6512,Z1828,Z1828⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7567 u92 92),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1044 u22 22),(R (R Z5407 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2096,Z6861,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z7765 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4310 u22 22) u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1341,Z5813,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7043 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z3229 u110 110)⟩,⟨⟨(R u79 Z556 79),(R (R Z4944 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z6195 u82 82),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2623 113),(R Z7248 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3432⟩,⟨⟨(R u15 Z727 15),Z5183,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,(R (R Z6584 u44 44) u108 108),Z1892,Z1892⟩,⟨Z2870,Z7602,Z2870,Z2870⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z755 79),(R (R (R Z5326 u22 22) u86 86) u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1930,(R (R Z6687 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u113 Z2958 113),(R (R Z7663 u92 92) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4059 u22 22) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1259,(R Z5483 u87 87),Z1259,Z1259⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6916 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R (R Z7844 u44 44) u108 108) u110 110),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z5991,Z1404,Z1404⟩,⟨(R u49 Z2522 49),(R Z7117 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3264⟩,⟨⟨(R u15 Z619 15),Z5050,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 Z1756 106),Z6316,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u84 Z2693 84),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1957,(R (R Z6760 u82 82) u110 110),Z1957,Z1957⟩,⟨(R u106 Z2994 106),Z7709,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4260 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1291,Z5643,Z1291,Z1291⟩,⟨Z2303,(R Z6988 u110 110),Z2303,Z2303⟩,(R u127 Z3166 127)⟩,⟨⟨Z488,(R (R (R Z4798 u22 22) u72 72) u86 86),Z488,Z488⟩,⟨Z1482,(R Z6087 u110 110),Z1482,Z1482⟩,⟨(R u113 Z2540 113),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3320⟩,⟨⟨Z669,(R (R Z5087 u22 22) u86 86),Z669,Z669⟩,⟨Z1799,Z6444,Z1799,Z1799⟩,⟨(R u113 Z2744 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R (R Z5384 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2013 104),(R Z6828 u92 92),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3024 63),(R Z7744 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4294 u22 22) u86 86),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1307,Z5784,Z1307,Z1307⟩,⟨Z2358,(R (R (R Z7027 u44 44) u108 108) u110 110),Z2358,Z2358⟩,Z3208⟩,⟨⟨(R u15 Z518 15),(R Z4903 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1532,(R (R Z6151 u44 44) u108 108),Z1532,Z1532⟩,⟨(R u113 Z2573 113),(R (R Z7230 u82 82) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3372⟩,⟨⟨Z705,Z5159,Z705,Z705⟩,⟨Z1848,Z6540,Z1848,Z1848⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7575 u92 92),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5411 u22 22) u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2107 u42 42),(R (R Z6877 u44 44) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,(R (R Z7771 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4359 u87 87) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,(R Z5829 u120 120),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7050 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3237 63)⟩,⟨⟨Z567,(R (R (R Z4949 u22 22) u86 86) u120 120),Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6211 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7254 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3452⟩,⟨⟨(R u15 Z732 15),(R Z5187 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R (R Z6612 u44 44) u108 108),Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7625 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z5331 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,(R Z6714 u82 82),Z1934,Z1934⟩,⟨Z2972,(R (R (R Z7680 u44 44) u92 92) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4127 u22 22) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1265,(R Z5518 u120 120),Z1265,Z1265⟩,⟨(R Z2212 u44 44),Z6961,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z7848 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87),Z459,Z459⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R Z6011 u44 44) u108 108),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2527 113),(R Z7133 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5073 u22 22) u86 86) u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1770,(R (R Z6332 u44 44) u108 108),Z1770,Z1770⟩,⟨(R u49 Z2706 49),(R Z7290 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5357 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1966 104),(R (R Z6774 u44 44) u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3002,(R (R Z7725 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z244,(R (R Z4267 u22 22) u86 86),Z244,Z244⟩,⟨Z1295,Z5683,Z1295,Z1295⟩,⟨Z2321,Z6993,Z2321,Z2321⟩,Z3183⟩,⟨⟨Z496,(R Z4859 u72 72),Z496,Z496⟩,⟨(R Z1497 u95 95),(R Z6104 u82 82),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2544 49),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3324⟩,⟨⟨Z688,Z5110,Z688,Z688⟩,⟨Z1812,(R (R (R Z6473 u44 44) u92 92) u108 108),Z1812,Z1812⟩,⟨Z2755,(R Z7433 u92 92),Z2755,Z2755⟩,Z3575⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3843,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5388 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2058 104),Z6840,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3036 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4300 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1324,Z5791,Z1324,Z1324⟩,⟨Z2368,(R Z7031 u110 110),Z2368,Z2368⟩,Z3216⟩,⟨⟨(R u15 Z531 15),Z4919,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1542 96),Z6159,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2595 49),(R (R Z7236 u82 82) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3392⟩,⟨⟨Z714,Z5164,Z714,Z714⟩,⟨(R u104 Z1857 104),(R (R Z6552 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2814 63),(R Z7584 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨(R Z1075 u87 87),(R (R (R Z5415 u22 22) u86 86) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2113 106),(R Z6884 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3084,(R (R Z7789 u44 44) u108 108),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z408 1),Z4404,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1366,Z5853,Z1366,Z1366⟩,⟨(R (R Z2476 u40 40) u44 44),Z7058,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z587 u44 44),(R Z4953 u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6219 u82 82) u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z7262 u82 82),Z2647,Z2647⟩,Z3460⟩,⟨⟨(R u15 Z738 15),Z5192,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1905,(R (R Z6655 u44 44) u108 108),Z1905,Z1905⟩,⟨(R u49 Z2921 49),(R (R Z7639 u92 92) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R (R Z5336 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1944,(R Z6727 u110 110),Z1944,Z1944⟩,⟨Z2983,Z7689,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z201 1),Z4154,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1282,Z5555,Z1282,Z1282⟩,⟨Z2235,(R Z6972 u92 92),Z2235,Z2235⟩,(R u127 Z3151 127)⟩,⟨⟨Z471,(R (R (R Z4789 u22 22) u72 72) u86 86),Z471,Z471⟩,⟨Z1465,Z6031,Z1465,Z1465⟩,⟨(R u113 Z2531 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5078 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1785,Z6348,Z1785,Z1785⟩,⟨(R u49 Z2719 49),(R Z7320 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5361 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1990,Z6809,Z1990,Z1990⟩,⟨Z3006,(R Z7729 u110 110),Z3006,Z3006⟩⟩,⟨⟨Z260,(R (R Z4276 u22 22) u86 86),Z260,Z260⟩,⟨Z1299,(R Z5758 u120 120),Z1299,Z1299⟩,⟨(R Z2344 u110 110),Z6999,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3195⟩,⟨⟨Z502,(R Z4890 u72 72),Z502,Z502⟩,⟨Z1507,Z6120,Z1507,Z1507⟩,⟨(R u49 Z2548 49),(R Z7218 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3331⟩,⟨⟨Z692,Z5128,Z692,Z692⟩,⟨Z1817,(R Z6492 u92 92),Z1817,Z1817⟩,⟨(R Z2778 u22 22),(R (R Z7456 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z5396 u22 22) u86 86),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z6847,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u127 Z3050 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1337 u92 92),Z5807,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2372,(R Z7038 u82 82),Z2372,Z2372⟩,Z3225⟩,⟨⟨(R u79 Z545 79),(R (R Z4939 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6175 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),(R (R Z7244 u82 82) u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3399⟩,⟨⟨(R Z721 u110 110),Z5178,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1871,Z6563,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R Z7592 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3641⟩⟩,⟨⟨⟨Z152,(R (R (R Z3986 u22 22) u72 72) u86 86),Z152,Z152⟩,⟨(R Z1153 u24 24),(R Z5423 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,(R (R Z6905 u82 82) u92 92),Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R (R Z7809 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4634,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1387,Z5865,Z1387,Z1387⟩,⟨(R (R Z2503 u108 108) u110 110),Z7098,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,(R u127 Z3250 127)⟩,⟨⟨Z602,Z4975,Z602,Z602⟩,⟨(R Z1733 u42 42),(R Z6228 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2670 u20 20),(R Z7269 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3467⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5317 u22 22) u86 86) u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,Z6668,Z1913,Z1913⟩,⟨(R u113 Z2940 113),(R (R (R Z7647 u44 44) u92 92) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R (R (R Z5323 u22 22) u86 86) u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R (R Z6680 u44 44) u108 108),Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z7657 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4042 u72 72),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1248,(R Z5465 u87 87),Z1248,Z1248⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R Z6913 u82 82) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7816,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4738 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1393 u95 95),(R (R Z5934 u44 44) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2515 49),(R Z7107 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z5031,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u106 Z1749 106),(R (R Z6276 u44 44) u108 108),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2687,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),Z2687,Z2687⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),(R (R Z5343 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1953 104),(R Z6754 u82 82),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2990 u42 42),Z7696,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4257 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,Z5613,Z1288,Z1288⟩,⟨Z2241,Z6982,Z2241,Z2241⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4795 u22 22) u72 72) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1479,Z6071,Z1479,Z1479⟩,⟨(R u113 Z2536 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3317⟩,⟨⟨(R u79 Z658 79),(R (R Z5084 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,(R (R Z6431 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u113 Z2738 113),(R (R Z7348 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R (R (R Z5379 u22 22) u86 86) u120 120),Z935,Z935⟩,⟨(R u104 Z2007 104),(R Z6820 u92 92),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3011 106),Z7739,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z291,(R (R Z4282 u22 22) u86 86),Z291,Z291⟩,⟨Z1304,Z5775,Z1304,Z1304⟩,⟨Z2352,(R Z7012 u110 110),Z2352,Z2352⟩,Z3200⟩,⟨⟨Z512,(R Z4897 u72 72),Z512,Z512⟩,⟨(R u96 Z1527 96),Z6140,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2569 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3353⟩,⟨⟨Z697,Z5153,Z697,Z697⟩,⟨Z1834,(R Z6519 u110 110),Z1834,Z1834⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z7569 u92 92),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R (R Z5408 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2099,(R (R (R Z6874 u44 44) u108 108) u110 110),Z2099,Z2099⟩,⟨(R u127 Z3062 127),Z7766,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R (R Z4311 u22 22) u86 86),Z354,Z354⟩,⟨Z1343,Z5823,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7044 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z4946 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z6196 u82 82),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2624 113),(R Z7249 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3434⟩,⟨⟨(R u15 Z728 15),(R Z5184 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1893,(R Z6587 u110 110),Z1893,Z1893⟩,⟨(R Z2880 u40 40),Z7609,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5327 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1931,(R (R Z6688 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2961,(R (R (R Z7673 u44 44) u92 92) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4060 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1260,(R Z5504 u87 87),Z1260,Z1260⟩,⟨(R (R u106 Z2187 106) u110 110),Z6921,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3124,(R (R (R Z7845 u44 44) u108 108) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4763 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,Z5995,Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R (R Z7123 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z620 15),Z5052,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u106 Z1758 106),Z6319,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2694 u120 120),(R (R Z7287 u82 82) u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5350 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1960,(R Z6761 u82 82),Z1960,Z1960⟩,⟨Z2995,Z7710,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4262 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,Z5649,Z1292,Z1292⟩,⟨Z2304,Z6989,Z2304,Z2304⟩,Z3175⟩,⟨⟨(R u106 Z489 106),(R Z4813 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1494 u95 95),Z6095,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2541,(R Z7187 u82 82),Z2541,Z2541⟩,Z3321⟩,⟨⟨Z671,(R Z5092 u87 87),Z671,Z671⟩,⟨Z1800,Z6448,Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R Z7411 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z951 84),(R (R Z5385 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,(R (R Z6834 u44 44) u108 108),Z2015,Z2015⟩,⟨(R u63 Z3025 63),Z7745,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z4296 u22 22) u86 86),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1308,Z5785,Z1308,Z1308⟩,⟨Z2362,(R (R Z7028 u44 44) u108 108),Z2362,Z2362⟩,Z3210⟩,⟨⟨(R u15 Z519 15),(R (R Z4905 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1533,(R (R Z6152 u44 44) u108 108),Z1533,Z1533⟩,⟨(R u113 Z2575 113),(R (R (R (R Z7233 u44 44) u82 82) u92 92) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3375⟩,⟨⟨Z708,Z5160,Z708,Z708⟩,⟨(R u104 Z1850 104),Z6547,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2806,(R Z7576 u92 92),Z2806,Z2806⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R (R Z5412 u22 22) u86 86) u120 120),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R Z2108 u42 42),(R Z6878 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3073,(R (R Z7782 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4386,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,Z5831,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7051 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3238 63)⟩,⟨⟨Z568,(R (R Z4950 u22 22) u86 86),Z568,Z568⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6212 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7255 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3454⟩,⟨⟨(R u15 Z734 15),Z5188,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1899,(R Z6615 u110 110),Z1899,Z1899⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7626 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R Z5332 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1941,Z6721,Z1941,Z1941⟩,⟨Z2976,(R (R (R Z7681 u44 44) u92 92) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z194,(R (R Z4128 u22 22) u86 86),Z194,Z194⟩,⟨Z1268,Z5522,Z1268,Z1268⟩,⟨(R Z2214 u44 44),Z6963,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3136 63),(R Z7849 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z460,(R (R (R Z4785 u22 22) u72 72) u86 86),Z460,Z460⟩,⟨Z1447,(R (R Z6012 u44 44) u108 108),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z7134,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z632 15),(R (R Z5074 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1771,(R Z6335 u110 110),Z1771,Z1771⟩,⟨(R u49 Z2707 49),(R Z7291 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5358 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1969,(R (R Z6788 u44 44) u108 108),Z1969,Z1969⟩,⟨(R u106 Z3003 106),(R (R Z7726 u44 44) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z247,(R (R Z4273 u22 22) u86 86),Z247,Z247⟩,⟨Z1296,Z5755,Z1296,Z1296⟩,⟨Z2339,(R (R Z6996 u44 44) u108 108),Z2339,Z2339⟩,Z3185⟩,⟨⟨(R u106 Z498 106),(R Z4862 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1499 u95 95),Z6111,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2545 49),(R (R Z7215 u82 82) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3325⟩,⟨⟨Z689,Z5111,Z689,Z689⟩,⟨Z1813,(R (R (R Z6475 u44 44) u92 92) u108 108),Z1813,Z1813⟩,⟨Z2764,(R (R Z7439 u44 44) u108 108),Z2764,Z2764⟩,Z3578⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5389 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2061 104),(R (R Z6843 u44 44) u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3037 63),Z7757,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4301 u22 22) u86 86) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1333,Z5792,Z1333,Z1333⟩,⟨(R Z2369 u42 42),(R Z7032 u110 110),(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3218⟩,⟨⟨(R u79 Z539 79),Z4920,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1545,Z6163,Z1545,Z1545⟩,⟨(R u49 Z2596 49),(R (R Z7237 u82 82) u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3394⟩,⟨⟨Z718,Z5166,Z718,Z718⟩,⟨Z1860,(R Z6555 u110 110),Z1860,Z1860⟩,⟨(R u63 Z2815 63),Z7587,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1141,(R (R (R Z5416 u22 22) u86 86) u120 120),Z1141,Z1141⟩,⟨(R u106 Z2115 106),Z6888,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,(R (R Z7790 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),Z4408,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,Z5856,Z1381,Z1381⟩,⟨(R Z2477 u44 44),(R (R Z7077 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z588 u44 44),(R Z4964 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6220 u82 82) u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R Z7264 u82 82),Z2652,Z2652⟩,Z3463⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5313 u22 22) u86 86) u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1906,(R (R Z6656 u44 44) u108 108),Z1906,Z1906⟩,⟨(R u49 Z2927 49),(R Z7642 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R (R (R Z5337 u22 22) u86 86) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1947 u40 40),Z6729,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2986 u42 42),(R (R Z7692 u44 44) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z211 1),Z4174,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1283,Z5562,Z1283,Z1283⟩,⟨(R Z2236 u108 108),(R Z6974 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z480,(R (R (R Z4790 u22 22) u72 72) u86 86),Z480,Z480⟩,⟨Z1467,(R Z6035 u82 82),Z1467,Z1467⟩,⟨(R u113 Z2532 113),(R (R (R Z7163 u44 44) u108 108) u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5079 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1786,(R Z6404 u92 92),Z1786,Z1786⟩,⟨(R u113 Z2727 113),Z7321,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5362 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),(R (R Z6813 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3007 106),Z7730,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z262,(R (R Z4277 u22 22) u86 86),Z262,Z262⟩,⟨Z1300,Z5762,Z1300,Z1300⟩,⟨(R Z2345 u110 110),Z7000,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3196⟩,⟨⟨(R u106 Z503 106),(R (R Z4891 u72 72) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1510,Z6128,Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3335⟩,⟨⟨Z693,Z5148,Z693,Z693⟩,⟨Z1818,Z6495,Z1818,Z1818⟩,⟨Z2787,(R (R Z7463 u44 44) u108 108),Z2787,Z2787⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R (R Z5403 u22 22) u86 86),Z1023,Z1023⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z6851 u44 44) u108 108),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3051 127),(R (R Z7762 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4306 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5809,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2401,(R Z7040 u82 82),Z2401,Z2401⟩,(R Z3226 u110 110)⟩,⟨⟨(R u79 Z550 79),(R (R Z4940 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7245 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3412⟩,⟨⟨(R Z722 u110 110),Z5179,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1873,Z6568,Z1873,Z1873⟩,⟨(R u127 Z2849 127),Z7594,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3642⟩⟩,⟨⟨⟨Z154,(R (R (R Z3988 u22 22) u72 72) u86 86),Z154,Z154⟩,⟨(R Z1154 u24 24),(R Z5425 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2170 106),(R Z6907 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3099,(R (R Z7810 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z426 1),Z4701,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5867 u120 120),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u49 Z2509 49),Z7099,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z612 u92 92),(R Z4976 u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1734 u42 42),(R Z6232 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2671 u20 20),(R Z7270 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3488⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5318 u22 22) u86 86) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1918,Z6672,Z1918,Z1918⟩,⟨(R u113 Z2943 113),(R (R Z7648 u92 92) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R (R (R Z5324 u22 22) u86 86) u87 87) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1924,(R (R Z6683 u44 44) u108 108),Z1924,Z1924⟩,⟨(R u113 Z2955 113),(R Z7659 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4057 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1254,(R Z5468 u87 87),Z1254,Z1254⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6914 u82 82),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R (R Z7833 u44 44) u108 108) u110 110),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4747 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,Z5955,Z1397,Z1397⟩,⟨(R u49 Z2518 49),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z5047,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u106 Z1752 106),Z6311,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2688 84),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5346 u22 22) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z1954 104),(R Z6755 u82 82),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2991 u42 42),(R (R Z7707 u44 44) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4258 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1289,Z5628,Z1289,Z1289⟩,⟨Z2295,Z6984,Z2295,Z2295⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z485 u42 42),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1480,(R (R Z6083 u44 44) u108 108),Z1480,Z1480⟩,⟨(R u113 Z2537 113),(R Z7177 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3318⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,(R (R Z6432 u44 44) u108 108),Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R Z5380 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2009 104),(R (R (R Z6824 u44 44) u92 92) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3013,Z7740,Z3013,Z3013⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4284 u22 22) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1305,Z5779,Z1305,Z1305⟩,⟨Z2356,Z7013,Z2356,Z2356⟩,Z3201⟩,⟨⟨(R u15 Z513 15),(R Z4899 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1529 96),Z6147,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2570 113),(R (R Z7228 u82 82) u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3357⟩,⟨⟨Z702,Z5156,Z702,Z702⟩,⟨(R u104 Z1845 104),Z6535,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R (R Z7573 u44 44) u92 92) u108 108),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5409 u22 22) u86 86) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),(R (R Z6875 u44 44) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z7767,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,(R (R Z4312 u22 22) u86 86),Z364,Z364⟩,⟨Z1349,Z5824,Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨Z562,(R (R Z4947 u22 22) u86 86),Z562,Z562⟩,⟨Z1659,(R Z6203 u82 82),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3437⟩,⟨⟨(R u15 Z730 15),Z5185,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1894,Z6607,Z1894,Z1894⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7623 u44 44) u108 108) u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R (R Z5328 u22 22) u86 86),Z758,Z758⟩,⟨Z1932,(R Z6695 u110 110),Z1932,Z1932⟩,⟨Z2965,(R (R (R (R Z7678 u44 44) u92 92) u108 108) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4125 u22 22) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1262,(R Z5508 u87 87),Z1262,Z1262⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6959 u92 92),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3125 63),(R (R Z7846 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4764 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5999,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u113 Z2525 113),Z7127,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z621 15),Z5053,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1761,Z6328,Z1761,Z1761⟩,⟨Z2700,(R (R Z7288 u82 82) u110 110),Z2700,Z2700⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5351 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1962 104),(R Z6763 u82 82),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u106 Z2997 106),(R (R (R Z7723 u44 44) u108 108) u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4265 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1293,(R Z5650 u120 120),Z1293,Z1293⟩,⟨Z2318,Z6990,Z2318,Z2318⟩,Z3177⟩,⟨⟨(R u106 Z492 106),(R Z4822 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1495 u95 95),Z6100,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z7190 u82 82) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3322⟩,⟨⟨Z676,Z5105,Z676,Z676⟩,⟨Z1808,(R Z6456 u92 92),Z1808,Z1808⟩,⟨Z2750,(R (R Z7418 u44 44) u108 108),Z2750,Z2750⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R Z5386 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,(R Z6835 u110 110),Z2029,Z2029⟩,⟨(R u63 Z3030 63),Z7746,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R Z4298 u22 22) u86 86),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1320,(R Z5786 u120 120),Z1320,Z1320⟩,⟨Z2363,(R (R Z7029 u44 44) u108 108),Z2363,Z2363⟩,Z3212⟩,⟨⟨(R u15 Z524 15),Z4916,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 Z1538 96),(R Z6155 u110 110),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R Z2593 u82 82),(R (R (R Z7234 u82 82) u92 92) u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3378⟩,⟨⟨Z709,Z5161,Z709,Z709⟩,⟨(R u104 Z1851 104),Z6548,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2808 63),(R Z7577 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z5413 u22 22) u86 86),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 Z2110 106),(R Z6879 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3075,(R (R (R Z7787 u44 44) u108 108) u110 110),Z3075,Z3075⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4392,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1361,Z5833,Z1361,Z1361⟩,⟨Z2454,(R Z7052 u82 82),Z2454,Z2454⟩,(R u63 Z3241 63)⟩,⟨⟨Z577,(R (R Z4951 u22 22) u86 86),Z577,Z577⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7256 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3456⟩,⟨⟨(R u15 Z735 15),Z5189,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1900,Z6619,Z1900,Z1900⟩,⟨Z2912,(R Z7633 u92 92),Z2912,Z2912⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R Z5334 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1942,Z6723,Z1942,Z1942⟩,⟨Z2978,(R (R Z7684 u92 92) u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z199 1),Z4136,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1273,Z5550,Z1273,Z1273⟩,⟨Z2229,(R (R Z6966 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u63 Z3137 63),(R Z7850 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z465,(R (R (R Z4786 u22 22) u72 72) u86 86),Z465,Z465⟩,⟨Z1452,(R Z6015 u110 110),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z7135,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5075 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1774,(R Z6336 u110 110),Z1774,Z1774⟩,⟨(R u49 Z2713 49),(R Z7292 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5359 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1975 u110 110),(R Z6806 u92 92),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3004,(R Z7727 u110 110),Z3004,Z3004⟩⟩,⟨⟨Z249,(R (R Z4274 u22 22) u86 86),Z249,Z249⟩,⟨Z1297,Z5756,Z1297,Z1297⟩,⟨(R Z2342 u110 110),(R Z6997 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3189⟩,⟨⟨(R u106 Z500 106),(R Z4870 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1500,Z6112,Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R Z7216 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3326⟩,⟨⟨Z690,Z5122,Z690,Z690⟩,⟨Z1814,(R (R (R Z6476 u44 44) u92 92) u108 108),Z1814,Z1814⟩,⟨Z2767,(R Z7440 u110 110),Z2767,Z2767⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1006 84),(R (R Z5393 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2067 104),(R Z6844 u110 110),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3045 127),(R (R (R Z7759 u44 44) u108 108) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5803,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2370 u42 42),(R Z7033 u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3221⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4937 u22 22) u86 86) u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1551 u86 86),Z6164,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2597 49),(R Z7238 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3395⟩,⟨⟨(R Z719 u110 110),Z5167,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z1863 104),(R Z6556 u110 110),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2824 63),Z7588,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3637⟩⟩,⟨⟨⟨Z146,Z3886,Z146,Z146⟩,⟨Z1142,(R (R Z5417 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2116 106),Z6891,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3092 u44 44),(R (R Z7803 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4420,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z5863 u120 120),Z1382,Z1382⟩,⟨(R Z2478 u40 40),(R Z7095 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z590 u44 44),Z4973,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6223 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2658,Z2658⟩,Z3464⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5314 u22 22) u86 86) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1907,(R Z6659 u110 110),Z1907,Z1907⟩,⟨(R u49 Z2929 49),(R Z7643 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z5338 u22 22) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1948 u40 40),(R Z6731 u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2987,(R Z7693 u110 110),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4253 u22 22) u86 86) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,(R Z5574 u120 120),Z1285,Z1285⟩,⟨(R Z2237 u108 108),(R (R (R Z6977 u44 44) u92 92) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4791 u22 22) u72 72) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1470,Z6043,Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5080 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1787,Z6411,Z1787,Z1787⟩,⟨(R u113 Z2731 113),Z7322,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),(R (R Z5373 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2002 u40 40),Z6815,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3008 106),Z7732,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4278 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1301,Z5763,Z1301,Z1301⟩,⟨Z2347,(R (R Z7004 u44 44) u108 108),Z2347,Z2347⟩,Z3197⟩,⟨⟨(R u106 Z504 106),(R Z4893 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1519,Z6131,Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R (R Z7223 u82 82) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3341⟩,⟨⟨Z694,Z5149,Z694,Z694⟩,⟨Z1821,Z6496,Z1821,Z1821⟩,⟨Z2796,(R (R (R Z7479 u44 44) u108 108) u110 110),Z2796,Z2796⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R (R Z5404 u22 22) u86 86),Z1037,Z1037⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z6852 u110 110),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u127 Z3056 127),(R Z7763 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4308 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1339 u82 82),Z5810,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7041 u82 82) u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R Z3227 u110 110)⟩,⟨⟨(R u79 Z551 79),(R (R Z4942 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z6187 u82 82) u92 92),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2621 113),(R Z7246 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3417⟩,⟨⟨(R Z723 u110 110),(R Z5180 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1885,Z6571,Z1885,Z1885⟩,⟨(R (R Z2855 u87 87) u120 120),Z7595,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨Z159,(R Z3998 u72 72),Z159,Z159⟩,⟨Z1235,(R Z5427 u87 87),Z1235,Z1235⟩,⟨(R u106 Z2171 106),(R Z6909 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3108,(R (R Z7811 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z434 65),(R Z4733 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5868,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u49 Z2510 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z613 u108 108),Z4978,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1735,Z6255,Z1735,Z1735⟩,⟨Z2681,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2681,Z2681⟩,Z3489⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5319 u22 22) u86 86) u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1919,(R (R (R Z6675 u44 44) u108 108) u110 110),Z1919,Z1919⟩,⟨(R u113 Z2946 113),(R Z7649 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R (R (R Z5325 u22 22) u86 86) u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1929,(R (R Z6684 u44 44) u108 108),Z1929,Z1929⟩,⟨(R u113 Z2956 113),(R (R (R Z7662 u44 44) u92 92) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4058 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1257,(R Z5476 u87 87),Z1257,Z1257⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6915 u82 82),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R (R Z7843 u44 44) u108 108) u110 110),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4749 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,Z5959,Z1398,Z1398⟩,⟨(R u49 Z2520 49),(R Z7115 u92 92),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z618,Z5049,Z618,Z618⟩,⟨(R u106 Z1755 106),Z6312,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u84 Z2689 84),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5348 u22 22) u86 86),Z811,Z811⟩,⟨Z1956,(R (R (R Z6759 u44 44) u82 82) u108 108),Z1956,Z1956⟩,⟨Z2992,(R Z7708 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4259 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,Z5639,Z1290,Z1290⟩,⟨Z2300,(R (R Z6987 u44 44) u108 108),Z2300,Z2300⟩,(R u127 Z3165 127)⟩,⟨⟨Z486,(R (R (R Z4797 u22 22) u72 72) u86 86),Z486,Z486⟩,⟨Z1481,(R (R Z6084 u44 44) u108 108),Z1481,Z1481⟩,⟨(R u113 Z2538 113),(R Z7178 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3319⟩,⟨⟨(R u79 Z660 79),(R (R Z5086 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1798,(R Z6435 u110 110),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R Z5381 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2010 104),(R Z6826 u92 92),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3018,(R (R Z7743 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4290 u22 22) u86 86),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1306,Z5782,Z1306,Z1306⟩,⟨Z2357,Z7014,Z2357,Z2357⟩,Z3203⟩,⟨⟨(R u15 Z517 15),(R Z4900 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1530 96),Z6148,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2572 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3359⟩,⟨⟨Z703,Z5157,Z703,Z703⟩,⟨Z1847,Z6539,Z1847,Z1847⟩,⟨(R Z2804 u86 86),(R (R Z7574 u92 92) u110 110),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1049,(R (R Z5410 u22 22) u86 86),Z1049,Z1049⟩,⟨(R Z2105 u42 42),(R (R Z6876 u44 44) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,Z7768,Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4357 u87 87) u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1350,Z5828,Z1350,Z1350⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7049 u82 82) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3235 63)⟩,⟨⟨Z565,(R (R Z4948 u22 22) u86 86),Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6204 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7253 u82 82) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3451⟩,⟨⟨(R u15 Z731 15),Z5186,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,(R (R Z6611 u44 44) u108 108),Z1896,Z1896⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7624 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z5330 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1933,Z6713,Z1933,Z1933⟩,⟨Z2966,(R (R (R Z7679 u44 44) u92 92) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4126 u22 22) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1264,Z5517,Z1264,Z1264⟩,⟨Z2189,Z6960,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R Z7847 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R Z4767 u72 72),Z455,Z455⟩,⟨(R (R Z1416 u20 20) u32 32),Z6007,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u113 Z2526 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z622 15),(R Z5054 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R (R Z6331 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R (R Z7289 u82 82) u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5353 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1963 104),Z6769,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2998,(R (R Z7724 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4266 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1294,Z5671,Z1294,Z1294⟩,⟨Z2319,Z6991,Z2319,Z2319⟩,Z3182⟩,⟨⟨(R u106 Z495 106),(R Z4836 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1496 u95 95),(R Z6103 u82 82),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2543 49),(R Z7192 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3323⟩,⟨⟨Z680,Z5106,Z680,Z680⟩,⟨Z1809,(R Z6472 u92 92),Z1809,Z1809⟩,⟨Z2753,(R (R (R Z7429 u44 44) u92 92) u108 108),Z2753,Z2753⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5387 u22 22) u86 86) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2057 104),Z6839,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3031 63),Z7747,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R (R Z4299 u22 22) u86 86),Z300,Z300⟩,⟨Z1321,Z5790,Z1321,Z1321⟩,⟨Z2364,(R (R Z7030 u44 44) u108 108),Z2364,Z2364⟩,Z3214⟩,⟨⟨(R u15 Z525 15),Z4917,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u96 Z1539 96),(R Z6156 u110 110),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2594,(R (R Z7235 u82 82) u92 92),Z2594,Z2594⟩,Z3380⟩,⟨⟨Z711,Z5163,Z711,Z711⟩,⟨(R u104 Z1856 104),(R (R Z6551 u44 44) u108 108),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2811 63),(R (R Z7583 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R (R Z5414 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2112 106),(R Z6880 u110 110),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3080,(R (R Z7788 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z406,Z4400,Z406,Z406⟩,⟨Z1364,Z5834,Z1364,Z1364⟩,⟨(R (R Z2475 u40 40) u44 44),Z7055,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u63 Z3242 63)⟩,⟨⟨Z579,(R Z4952 u87 87),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2645,Z2645⟩,Z3458⟩,⟨⟨(R u15 Z737 15),(R Z5191 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1901,Z6623,Z1901,Z1901⟩,⟨(R u49 Z2920 49),(R (R (R Z7638 u44 44) u92 92) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R Z5335 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1943,(R (R Z6726 u44 44) u108 108),Z1943,Z1943⟩,⟨Z2980,(R Z7685 u92 92),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z200 1),Z4150,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,Z5554,Z1280,Z1280⟩,⟨Z2230,(R Z6971 u92 92),Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z7852,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z470,(R (R (R Z4787 u22 22) u72 72) u86 86),Z470,Z470⟩,⟨Z1464,Z6019,Z1464,Z1464⟩,⟨(R u113 Z2530 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5076 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,Z6339,Z1783,Z1783⟩,⟨(R u49 Z2718 49),(R (R Z7302 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5360 u22 22) u86 86) u120 120),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1977,Z6808,Z1977,Z1977⟩,⟨(R u106 Z3005 106),(R Z7728 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z258,(R (R Z4275 u22 22) u86 86),Z258,Z258⟩,⟨Z1298,Z5757,Z1298,Z1298⟩,⟨(R Z2343 u110 110),Z6998,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3194⟩,⟨⟨(R u106 Z501 106),(R Z4877 u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1506,Z6119,Z1506,Z1506⟩,⟨(R u49 Z2547 49),(R Z7217 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3328⟩,⟨⟨Z691,Z5123,Z691,Z691⟩,⟨Z1815,(R Z6483 u92 92),Z1815,Z1815⟩,⟨(R Z2776 u22 22),(R (R Z7448 u44 44) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3849,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),Z6846,(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u127 Z3049 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5806,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2371 u42 42),Z7034,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R Z3224 u110 110)⟩,⟨⟨(R u79 Z544 79),(R (R Z4938 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3397⟩,⟨⟨(R Z720 u110 110),Z5168,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1868 u108 108),Z6559,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2826 63),Z7589,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩⟩,⟨⟨⟨Z148,(R (R Z3911 u22 22) u86 86),Z148,Z148⟩,⟨Z1145,(R Z5418 u87 87),Z1145,Z1145⟩,⟨(R u106 Z2119 106),(R (R Z6896 u44 44) u108 108),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3094 u44 44),(R (R (R Z7808 u44 44) u108 108) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4574,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,Z5864,Z1383,Z1383⟩,⟨(R (R Z2479 u40 40) u44 44),Z7097,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3249 127)⟩,⟨⟨Z593,Z4974,Z593,Z593⟩,⟨Z1712,(R Z6224 u82 82),Z1712,Z1712⟩,⟨Z2664,(R (R Z7268 u82 82) u110 110),Z2664,Z2664⟩,Z3465⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5315 u22 22) u86 86) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z6663,Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R Z7644 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z788 79),(R (R Z5339 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1950 u40 40),(R Z6751 u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2988 u42 42),Z7694,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4254 u22 22) u86 86) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,Z5577,Z1286,Z1286⟩,⟨(R Z2238 u108 108),(R (R Z6978 u92 92) u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4793 u22 22) u72 72) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1471,(R Z6056 u92 92),Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5082 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,Z6412,Z1788,Z1788⟩,⟨(R u113 Z2732 113),(R Z7333 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z889 u22 22),(R (R Z5374 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2004 104),Z6817,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3009,(R (R Z7736 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4279 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1302,Z5764,Z1302,Z1302⟩,⟨Z2350,Z7008,Z2350,Z2350⟩,Z3198⟩,⟨⟨(R u106 Z505 106),(R Z4894 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1523 u32 32),Z6132,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u49 Z2551 49),(R Z7224 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3351⟩,⟨⟨Z695,Z5151,Z695,Z695⟩,⟨Z1822,Z6503,Z1822,Z1822⟩,⟨(R Z2800 u120 120),(R (R Z7482 u44 44) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1038,Z1038⟩,⟨Z2083,(R (R Z6858 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z7764 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4309 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5812,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7042 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R Z3228 u110 110)⟩,⟨⟨(R u79 Z555 79),(R (R Z4943 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z6192 u82 82),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2622 113),(R Z7247 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3418⟩,⟨⟨(R u15 Z726 15),Z5182,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,(R (R Z6583 u44 44) u108 108),Z1886,Z1886⟩,⟨Z2860,(R (R Z7600 u44 44) u108 108),Z2860,Z2860⟩,Z3645⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4002 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1236,(R Z5441 u87 87),Z1236,Z1236⟩,⟨(R u106 Z2172 106),(R Z6911 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3118 u108 108),(R Z7812 u110 110),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5870 u120 120),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2511 49),(R Z7103 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4988 u120 120),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1736 u42 42),Z6263,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2682 84),(R Z7280 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3491⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5321 u22 22) u86 86) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,(R (R (R Z6676 u44 44) u108 108) u110 110),Z1920,Z1920⟩,⟨(R u113 Z2947 113),(R Z7651 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3699⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28618 ok28618)
