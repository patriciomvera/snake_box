import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s29850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 103914654638221) (lf 819738698689380376) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 1004423673115541524) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 15570108496) (lf 16175145189) (lf 16175145189))) (node (node (lf 1253513) (lf 3424567) (lf 1253513) (lf 1253513)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 129757137682572) (lf 1004411580500721714) (lf 129757137682572) (lf 129757137682572)) (lf 13577380161132323209296)) (node (node (lf 720655664502898824) (lf 3195235) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094107699) (lf 136351656640566) (lf 4094107699) (lf 4094107699)) (node (lf 15101272279) (lf 9002641686692668473352) (lf 15101272279) (lf 15101272279)) (lf 66528306077753)) (node (node (lf 48932092846101) (lf 6715299469142098378768) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010609527555859234970) (lf 138554572243056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564909216) (lf 127554489745446) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 141304224653533))) (node (node (node (lf 1409359877) (lf 3408145) (lf 1409359877) (lf 1409359877)) (node (lf 221207) (lf 8265006119719660945432) (lf 221207) (lf 221207)) (node (lf 15503843527) (lf 1004421475300212774) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 7748515314347014651954) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 1908921) (lf 1116994970222805036) (lf 1908921) (lf 1908921)) (node (lf 1071978770998050958) (lf 1004421476776607804) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846332147)) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 9298122885732774887482) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694811) (lf 9002920909869565952008) (lf 67626072694811) (lf 67626072694811)) (lf 141303956283577)) (node (node (lf 119307280490633) (lf 9297861653864642740240) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 1004393985495842824) (lf 4362575917) (lf 4362575917)) (node (lf 1089999768121016514) (lf 108863597101106) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 1056831))) (node (node (node (lf 2617319431) (lf 3440925) (lf 2617319431) (lf 2617319431)) (node (lf 1564823) (lf 9150593950447406153752) (lf 1564823) (lf 1564823)) (node (lf 127557845958852) (lf 12819251250) (lf 127557845958852) (lf 127557845958852)) (node (lf 139104396091627) (lf 9003056044246666379320) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246853) (lf 3359055) (lf 10537246853) (lf 10537246853)) (node (lf 1053944579064422538) (lf 16643981356) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092909203) (lf 1004423676470984774) (lf 133605092909203) (lf 133605092909203)) (lf 139104933028083)) (node (node (lf 702645114753925252) (lf 3416479) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655833) (lf 8855446067257749012544) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846489067548) (lf 134149814779916) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 8255332411)) (node (node (lf 6107127819) (lf 7896026197850478526480) (lf 6107127819) (lf 6107127819)) (node (lf 1135012671898730652) (lf 1004393985764278284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 2007269) (lf 127555697705016) (lf 2007269) (lf 2007269)) (lf 2023647))) (node (node (node (lf 9739988966106397196292) (lf 3375405) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10805813401) (lf 8264979100320919928860) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 14967046232) (lf 129207314800843) (lf 129207314800843)) (lf 16040943823)) (node (node (lf 11745222791) (lf 3277145) (lf 11745222791) (lf 11745222791)) (node (lf 855780147877691534) (lf 123156980039726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 1004421478253002834) (lf 119311441649815) (lf 119311441649815)) (lf 16712130803)) (node (node (lf 10268893319) (lf 138546786959395) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 9298167932724164952142) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 127553281785876) (lf 1843423) (lf 1843423)) (lf 68727329366077)) (node (node (lf 51129237020685) (lf 119856431841296) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 1062926485121916940) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 118760409858116) (lf 15503777959) (lf 15503777959)) (lf 17249050873)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 121508719730837) (lf 1080947480969183256) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 1004396186532397094) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908965) (lf 134154512400466) (lf 1908965) (lf 1908965))) (node (node (lf 5033271307) (lf 3391803) (lf 5033271307) (lf 5033271307)) (node (lf 11745419399) (lf 9298275991627431346204) (lf 11745419399) (lf 11745419399)) (node (lf 44535523139655) (lf 1004411580903374904) (lf 44535523139655) (lf 44535523139655)) (lf 1153054011731837160)) (node (node (lf 87970662170760) (lf 3211625) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852236851) (lf 9150666024534118629430) (lf 7852236851) (lf 7852236851)) (node (lf 16711950553) (lf 97865662087176) (lf 16711950553) (lf 16711950553)) (lf 113643749955258445950943288)) (node (node (lf 84628054252200188107210772) (lf 8264825971336519286800) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 9150566962934502342742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843843) (lf 101166478721066) (lf 843843) (lf 843843)) (lf 139104664527037))) (node (node (node (lf 4630683653) (lf 3522833) (lf 4630683653) (lf 4630683653)) (node (lf 778263) (lf 8265069170114444247064) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 14966669354) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 7305757431078695960632) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740152582149) (lf 3293509) (lf 24740152582149) (lf 24740152582149)) (node (lf 32438747504683) (lf 963875879145439276) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434513) (lf 1004411581708681284) (lf 62127843434513) (lf 62127843434513)) (lf 16577880243)) (node (node (lf 14161207443) (lf 3277173) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 8265069192104676802624) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 91268860657676) (lf 121510733439179) (lf 121510733439179)) (lf 141303956054201)) (node (node (lf 6789122479188201341064) (lf 864770297587662864) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311917) (lf 1004400582565707784) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 120958225186866) (lf 7047258181) (lf 7047258181)) (lf 974959))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140627507527822) (lf 864776894657429532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127557845958792) (lf 12819333180) (lf 127557845958792) (lf 127557845958792)) (node (lf 16175177957) (lf 9002893916859104002108) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 3211601) (lf 3154255887) (lf 3154255887)) (node (lf 59927477723149) (lf 1080987063388209196) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089990970752647314) (lf 1099000917913403462) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 138555110105330)) (node (node (lf 85771907383428) (lf 3383707) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 9298276011418640646208) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 1098955282677628940) (lf 14832853149) (lf 14832853149)) (lf 16980599003)) (node (node (lf 12550643867) (lf 102264245534736) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 14966423564) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 108864268189756) (lf 7986815079) (lf 7986815079)) (lf 9445859000902036996286))) (node (node (node (lf 1188963496839159814) (lf 3506477) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10805780625) (lf 7600923335263932383260) (lf 10805780625) (lf 10805780625)) (node (lf 15906463941) (lf 15571083368) (lf 15906463941) (lf 15906463941)) (lf 16040714415)) (node (node (lf 1187857) (lf 3244381) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9150593962542034059310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1099000918718709842) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577880279)) (node (node (lf 14429642899) (lf 1008911876090232867) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 846758099175309332) (lf 1843297) (lf 1843297)) (lf 114852675792889672658288700)) (node (node (lf 85837127537679366701088780) (lf 138548129792016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 869299194305118368) (lf 1004393986301149204) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642341) (lf 134153572876356) (lf 66528037642341) (lf 66528037642341)) (lf 17249018097)))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1204357) (lf 1204357)) (node (lf 8117414157133615939732) (lf 7600878297068635340824) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613957) (lf 1004400584578973734) (lf 1613957) (lf 1613957)) (node (lf 2040041) (lf 127558113624156) (lf 2040041) (lf 2040041))) (node (node (lf 10403029131) (lf 3350935) (lf 10403029131) (lf 10403029131)) (node (lf 1035927981531652230) (lf 12214255660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100948774286038799349235726) (lf 1004421476508172344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140753663525096)) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (node (lf 7852204053) (lf 8855301948771138011194) (lf 7852204053) (lf 7852204053)) (node (lf 1117015867454570648) (lf 9127460872) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 113643749955257345633878072)) (node (node (lf 84122774184073) (lf 702640709660016656) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026781) (lf 9298240000213807661152) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 118758665027626) (lf 1892581) (lf 1892581)) (lf 9445872513900345131196))) (node (node (node (lf 10000375941) (lf 3227927) (lf 10000375941) (lf 10000375941)) (node (lf 1319055) (lf 119856968712216) (lf 1319055) (lf 1319055)) (node (lf 13356277897) (lf 1004411579963850794) (lf 13356277897) (lf 13356277897)) (node (lf 62129722712109) (lf 8560136028093227171896) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9887652990688889487364) (lf 3227975) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 1135012667535654956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271053890756624) (lf 1004423676336767044) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 9224480056519836713138)) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 119859653066816) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 103363488743436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9187586568371679461560)) (node (node (lf 7969822190145161576584) (lf 981863889644126224) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 1004411577682149384) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 103366441533496) (lf 15906709733) (lf 15906709733)) (lf 2105591))) (node (node (node (lf 13355835527) (lf 3522847) (lf 13355835527) (lf 13355835527)) (node (lf 4362346525) (lf 1080949679992438812) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 14966882372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 8707908145663846449220) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3227987) (lf 5301723143) (lf 5301723143)) (node (lf 1351139265865949196) (lf 1135043453861691436) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 48934106587159) (lf 1004423676739420234) (lf 48934106587159) (lf 48934106587159)) (lf 2023543)) (node (node (lf 1677910023) (lf 3539327) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023577) (lf 131955220676686) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 97866467393556) (lf 139103322218653) (lf 139103322218653)) (lf 16846250203)) (node (node (lf 12550627467) (lf 8265006115321614434320) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 882810539720867852) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 118759872987196) (lf 16040927463) (lf 16040927463)) (lf 8658067553))) (node (node (node (lf 10268778631) (lf 3457327) (lf 10268778631) (lf 10268778631)) (node (lf 15100813457) (lf 9150449837458353291292) (lf 15100813457) (lf 15100813457)) (node (lf 15906463885) (lf 15839518828) (lf 15906463885) (lf 15906463885)) (lf 62129856946257)) (node (node (lf 18143082815497) (lf 3375457) (lf 18143082815497) (lf 18143082815497)) (node (lf 63225878437907) (lf 8855301946572114755638) (lf 63225878437907) (lf 63225878437907)) (node (lf 1777753) (lf 1062970465587028060) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 7896026202252887867526) (lf 15033172003) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 123159932829786) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537184) (lf 97867675353126) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 139105067245789)) (node (node (lf 85837127663781805736230924) (lf 9298239956233342550032) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 1004400583371014164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621361844068098148) (lf 134153707094086) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 17248952513)))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1204363) (lf 1204363)) (node (lf 270363) (lf 9150404799263056248856) (lf 270363) (lf 270363)) (node (lf 12027736550504854511682) (lf 1004411579695415334) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 134155988795496) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3473729) (lf 13624270987) (lf 13624270987)) (node (lf 12416508041) (lf 927843783054671916) (lf 12416508041) (lf 12416508041)) (node (lf 113813078204559) (lf 1004411581171810364) (lf 113813078204559) (lf 113813078204559)) (lf 7852679219)) (node (node (lf 3422773267) (lf 3342701) (lf 3422773267) (lf 3422773267)) (node (lf 1387172460931514388) (lf 123157785346106) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 51133398278171) (lf 129751499767816) (lf 51133398278171) (lf 51133398278171)) (lf 136905775456441)) (node (node (lf 88520954912905) (lf 85771570872336) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389107771) (lf 122610042732607) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 9002920928561263624234) (lf 1925351) (lf 1925351)) (lf 9445872510601273245884))) (node (node (node (lf 13221666949) (lf 3473689) (lf 13221666949) (lf 13221666949)) (node (lf 1269903) (lf 138548666662936) (lf 1269903) (lf 1269903)) (node (lf 15638143173) (lf 1004421475568648234) (lf 15638143173) (lf 15638143173)) (node (lf 68726792429613) (lf 9002902921859335503928) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10537246859) (lf 3195211) (lf 10537246859) (lf 10537246859)) (node (lf 102266259726474) (lf 14362001452) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512451469747699730) (lf 1004413780866187334) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8389566579)) (node (node (lf 1946361877) (lf 3187075) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 138551351017536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 118756651761676) (lf 53332555816989) (lf 53332555816989)) (lf 8389615731)) (node (node (lf 3959660571) (lf 1134986279256424464) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 1062972116733624328) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 12348686392) (lf 16443613413) (lf 16443613413)) (lf 2056439))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6509830169) (lf 100066027552796) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 1564752) (lf 15772278987) (lf 15772278987)) (lf 16175194347)) (node (node (lf 11745239183) (lf 3490135) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 8265006131814288850990) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 122609640030288) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121147447)) (node (node (lf 5838659591) (lf 102259078152236) (lf 5838659591) (lf 5838659591)) (node (lf 12416639129) (lf 8265123242996786741326) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 111060607123476) (lf 794719) (lf 794719)) (lf 2072701)) (node (node (lf 15944730714125) (lf 113259361976336) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1004418175020449804) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 134153036005436) (lf 16040911047) (lf 16040911047)) (lf 8658034753))) (node (node (node (lf 10268778629) (lf 3391797) (lf 10268778629) (lf 10268778629)) (node (lf 352291) (lf 8855364982673246896156) (lf 352291) (lf 352291)) (node (lf 15906611341) (lf 16376389748) (lf 15906611341) (lf 15906611341)) (lf 70926084186193)) (node (node (lf 10035389081661512728588) (lf 3490145) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 102266796662930) (lf 117659958689846) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526963769369) (lf 1099008064269221996) (lf 66526963769369) (lf 66526963769369)) (lf 66528440295513)) (node (node (lf 48929945346057) (lf 16107044931) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399583387) (lf 131956428636256) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564942040) (lf 108862791794726) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 139105067049149)) (node (node (lf 103914386186381) (lf 85772107743256) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 1004413777510744084) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 134153975529546) (lf 16712016103) (lf 16712016103)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 90117) (lf 90117)) (node (lf 121506840682637) (lf 864774695634173976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 1062930883168428052) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 15838576720) (lf 16175145189) (lf 16175145189))) (node (node (lf 1138699) (lf 3506487) (lf 1138699) (lf 1138699)) (node (lf 10847144907794593103878) (lf 136349911810076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970471896088716) (lf 1099000916571226162) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13577380161132188991568)) (node (node (lf 720655664502898824) (lf 3309923) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825623061) (lf 138550679928886) (lf 3825623061) (lf 3825623061)) (node (lf 16711885015) (lf 81372987424776) (lf 16711885015) (lf 16711885015)) (lf 66528305946681)) (node (node (lf 48932092846089) (lf 7084234350616960499728) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029098) (lf 138555109113976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 129753513033766) (lf 843877) (lf 843877)) (lf 141304224653501))) (node (node (node (lf 4630585349) (lf 3440913) (lf 4630585349) (lf 4630585349)) (node (lf 221199) (lf 8855301930079440338968) (lf 221199) (lf 221199)) (node (lf 13893165191) (lf 1004423674323501094) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 8560172053591711318066) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3195205) (lf 15944059559947) (lf 15944059559947)) (node (lf 1908873) (lf 1135009369000722476) (lf 1908873) (lf 1908873)) (node (lf 1071978770998018190) (lf 1004423675799896124) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16443662547)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9150566947541339553850) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 1098953083654373384) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 136905641238745)) (node (node (lf 119309428007061) (lf 783705503087034384) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575901) (lf 1004396184519131144) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 111062620389426) (lf 1876069) (lf 1876069)) (lf 1007735))) (node (node (node (lf 4764803079) (lf 3473693) (lf 4764803079) (lf 4764803079)) (node (lf 1826967) (lf 9150666008041444212760) (lf 1826967) (lf 1826967)) (node (lf 118760544960648) (lf 14966734898) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177963) (lf 9003074058645175894072) (lf 16175177963) (lf 16175177963))) (node (node (lf 702640716170477700) (lf 3440975) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124898317) (lf 16912449580) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970954113218) (lf 1062958376529264710) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 139104933028069)) (node (node (lf 702645114753925252) (lf 3473789) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8120639543) (lf 9150593972437638709312) (lf 8120639543) (lf 8120639543)) (node (lf 15101305051) (lf 9002839847275296391180) (lf 15101305051) (lf 15101305051)) (lf 8255135803)) (node (node (lf 6107389979) (lf 8264961079325340647440) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 860280996711710732) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876165) (lf 129754720993336) (lf 1876165) (lf 1876165)) (lf 2023615))) (node (node (node (lf 9739988966106397196292) (lf 3391789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10805813393) (lf 8855274910680699322396) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 14967079004) (lf 129206509461643) (lf 129206509461643)) (lf 16040943791)) (node (node (lf 13892706439) (lf 3359067) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260774) (lf 131953073193006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1004423677276291154) (lf 135804116164807) (lf 135804116164807)) (lf 16712130791)) (node (node (lf 12282175639) (lf 138546787147820) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184537) (lf 9150666037728258162766) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827035) (lf 129752305074196) (lf 1827035) (lf 1827035)) (lf 68727329235005)) (node (node (lf 51131384569877) (lf 123154966773776) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 1062972117002059788) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 120959433146436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 17249050865)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121508719730829) (lf 1116976278525018136) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459221259480481796) (lf 11140587558) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081641) (lf 127557845188696) (lf 16712081641) (lf 16712081641))) (node (node (lf 2885902347) (lf 3473723) (lf 2885902347) (lf 2885902347)) (node (lf 12282290311) (lf 11677319212) (lf 12282290311) (lf 12282290311)) (node (lf 61028331806795) (lf 122607895183416) (lf 61028331806795) (lf 61028331806795)) (lf 132507124990184)) (node (node (lf 87970662154376) (lf 3260777) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852154901) (lf 7600923351756606799930) (lf 7852154901) (lf 7852154901)) (node (lf 15101272217) (lf 101164197019656) (lf 15101272217) (lf 15101272217)) (lf 113643749955258445950812216)) (node (node (lf 84628054252196339615170568) (lf 8855121781696298680336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 8855446081551400173658) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 103365502009386) (lf 843811) (lf 843811)) (lf 139104664395965))) (node (node (node (lf 9463472261) (lf 3178773) (lf 9463472261) (lf 9463472261)) (node (lf 86441664369572614215221262) (lf 8855364980474223640600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1004403883382341674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 846777890384609336) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3342661) (lf 24740957921293) (lf 24740957921293)) (node (lf 58827026571307) (lf 1008911876090232876) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192721) (lf 122608700489796) (lf 62128917192721) (lf 62128917192721)) (lf 16846315731)) (node (node (lf 12013756563) (lf 3309941) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 8855365002464456196160) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 93467883945996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445854497302812360920)) (node (node (lf 7969714099905612644488) (lf 927820693310373904) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 68723839311901) (lf 1004403881100640264) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 127555295051826) (lf 7852630117) (lf 7852630117)) (lf 974943))) (node (node (node (lf 10134560903) (lf 3440927) (lf 10134560903) (lf 10134560903)) (node (lf 1318945) (lf 927827290380140572) (lf 1318945) (lf 1318945)) (node (lf 127557845942408) (lf 14966816828) (lf 127557845942408) (lf 127557845942408)) (node (lf 16980517101) (lf 1098981670956695612) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3244369) (lf 5301739535) (lf 5301739535)) (node (lf 1351112876580225036) (lf 1117015860944044076) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8929206034056095482002) (lf 122609103142986) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136355885498596)) (node (node (lf 85772108734596) (lf 3408255) (lf 85772108734596) (lf 85772108734596)) (node (lf 4362543129) (lf 117661569302606) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 9003056020057410568204) (lf 139103053766813) (lf 139103053766813)) (lf 16980598971)) (node (node (lf 14698127515) (lf 9297996761853464100880) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 860288693293219852) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 111063291478076) (lf 7047274567) (lf 7047274567)) (lf 2105473))) (node (node (node (lf 1188963496839159812) (lf 3359023) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12953329817) (lf 105563585773596) (lf 12953329817) (lf 12953329817)) (node (lf 13624713357) (lf 15838576703) (lf 13624713357) (lf 13624713357)) (lf 8855513644349823500462)) (node (node (lf 9346855575561) (lf 3277149) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 7600923349557583544374) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1004423677678944344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577880247)) (node (node (lf 12282159239) (lf 1008911876090257472) (lf 12282159239) (lf 12282159239)) (node (lf 67623924883483) (lf 131955757547606) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555800657) (lf 1098959680724140052) (lf 53332555800657) (lf 53332555800657)) (lf 114852675792889672121417788)) (node (node (lf 85837127663781805736280084) (lf 9150593946049359642640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151800) (lf 1004396185324437524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621357445551800420) (lf 13288210502) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 17249018081)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 8117414157133615939724) (lf 100065759117336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1004403883113906214) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 129757136912476) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3375425) (lf 11476770955) (lf 11476770955)) (node (lf 1515687) (lf 963870381587218476) (lf 1515687) (lf 1515687)) (node (lf 100949364644900102929465358) (lf 1062972119954849848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1990771)) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (node (lf 7852236821) (lf 9150449853951027707962) (lf 7852236821) (lf 7852236821)) (node (lf 1794139) (lf 118756383326216) (lf 1794139) (lf 1794139)) (lf 136905775554793)) (node (node (lf 101715094462613) (lf 6862891436130552741904) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311931) (lf 9298276037806919712880) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 127554758180906) (lf 1925349) (lf 1925349)) (lf 9445872513900345000124))) (node (node (node (lf 1155205) (lf 3375385) (lf 1155205) (lf 1155205)) (node (lf 1564833) (lf 123155503644696) (lf 1564833) (lf 1564833)) (node (lf 15638143175) (lf 1004413778987139114) (lf 15638143175) (lf 15638143175)) (node (lf 68727060930661) (lf 8707709980683172020280) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997285959254020) (lf 3260743) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90068884532266470469812234) (lf 13825065004) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 1062957277017636932) (lf 1728595) (lf 1728595)) (lf 2007157)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 107761535320076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445854497302006923448)) (node (node (lf 7969822190145161560200) (lf 1008885487811002384) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 68723570745373) (lf 1004418174752014344) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 107764488110136) (lf 16443580645) (lf 16443580645)) (lf 2105583))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11208417415) (lf 11208417415)) (node (lf 6509830173) (lf 1116978477548273692) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 13289119814) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 9003056050843736145988) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3277139) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 100067235512366) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 1062960575552520266) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147507)) (node (node (lf 3691192343) (lf 9664225296) (lf 3691192343) (lf 3691192343)) (node (lf 12953526455) (lf 136353267253326) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 101165002326036) (lf 16980353181) (lf 16980353181)) (lf 16846250171)) (node (node (lf 14698111115) (lf 8855301925681393827856) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 1004411577950584844) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 120958896275516) (lf 16577798375) (lf 16577798375)) (lf 8658067521))) (node (node (node (lf 1122439) (lf 3506479) (lf 1122439) (lf 1122439)) (node (lf 15101075617) (lf 9298023790048298139676) (lf 15101075617) (lf 15101075617)) (node (lf 15906611397) (lf 16375513151) (lf 15906611397) (lf 15906611397)) (lf 62129856913489)) (node (node (lf 44531361882121) (lf 3408225) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 9150449851752004452406) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769431) (lf 1062972122370768988) (lf 66526963769431) (lf 66526963769431)) (lf 9150697582724241866934)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 131956025983066) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095471648) (lf 101166210285606) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 139105067245757)) (node (node (lf 86322065875085) (lf 9298275985030361579536) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1004403881905946644) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 115462277578826) (lf 136905372803303) (lf 136905372803303)) (lf 17248821441)))) (node (node (node (node (lf 873778601320824964) (lf 3293453) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 270359) (lf 102264782405656) (lf 270359) (lf 270359)) (node (lf 12027736546106338197510) (lf 1004413778718703654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 134156257230956) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3506497) (lf 11476885643) (lf 11476885643)) (node (lf 15637880999) (lf 12482723884) (lf 15637880999) (lf 15637880999)) (node (lf 131405532717199) (lf 1004413780195098684) (lf 131405532717199) (lf 131405532717199)) (lf 8255332435)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 131953878499386) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 134149546344456) (lf 67626206978123) (lf 67626206978123)) (lf 136905775325369)) (node (node (lf 101715631349909) (lf 8264843985735028801552) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064438813) (lf 860264503768612872) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 101167015591986) (lf 1990887) (lf 1990887)) (lf 1056887))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 1564827) (lf 8043744270026546003992) (lf 1564827) (lf 1564827)) (node (lf 14564237449) (lf 1004423674591936554) (lf 14564237449) (lf 14564237449)) (node (lf 13429788193594314408036) (lf 1098979471933440056) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720901) (lf 3244363) (lf 86321394720901) (lf 86321394720901)) (node (lf 128655344124075) (lf 14630469676) (lf 128655344124075) (lf 128655344124075)) (node (lf 12470512453668770955282) (lf 122608834707526) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8389599349)) (node (node (lf 10182728842672787832836) (lf 3219847) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 8043744292016778559552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 120955675049996) (lf 68725718605853) (lf 68725718605853)) (lf 8389615723)) (node (node (lf 6107144219) (lf 95667175669776) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472861) (lf 1099000913752653832) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676933) (lf 115461069619256) (lf 15906676933) (lf 15906676933)) (lf 2056431))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 4362346513) (lf 7084387479601361141788) (lf 4362346513) (lf 4362346513)) (node (lf 13893197963) (lf 778320) (lf 13893197963) (lf 13893197963)) (lf 16175194343)) (node (node (lf 13892722831) (lf 3539287) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971431) (lf 113261375242286) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 122610042732624) (lf 119311441748167) (lf 119311441748167)) (lf 7986896951)) (node (node (lf 5838921751) (lf 105557411594275) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 8855419053356566134862) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 9932767252) (lf 778331) (lf 778331)) (lf 68727732019293)) (node (node (lf 51129237069845) (lf 9150512881256066826256) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806208975238779568160) (lf 1004421473555382284) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 108864805060676) (lf 16040911015) (lf 16040911015)) (lf 8657969249))) (node (node (node (lf 1122437) (lf 3424565) (lf 1122437) (lf 1122437)) (node (lf 417827) (lf 117658213859356) (lf 417827) (lf 417827)) (node (lf 129757137682628) (lf 1004406082942500914) (lf 129757137682628) (lf 129757137682628)) (lf 13577380161132323242088)) (node (node (lf 10035389081661512728584) (lf 3514795) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133053390700723) (lf 119858981978166) (lf 133053390700723) (lf 133053390700723)) (node (lf 1549304248956297302) (lf 1099008066416705644) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 66528440295481)) (node (node (lf 18143619751945) (lf 16643981347) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393259) (lf 136354475212896) (lf 138001394393259) (lf 138001394393259)) (node (lf 1013431976714764448) (lf 11140726822) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 141304224719085)) (node (node (lf 121506572230797) (lf 8264843990133075312664) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 122605479264276) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 14093533264) (lf 16712016103) (lf 16712016103)) (lf 3195139))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 103914386137229) (lf 10200907800) (lf 103914386137229) (lf 103914386137229)) (node (lf 178127595151426) (lf 1062972117538930708) (lf 178127595151426) (lf 178127595151426)) (node (lf 16712016101) (lf 16375513168) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812045835) (lf 3522871) (lf 1812045835) (lf 1812045835)) (node (lf 10847144912192639614982) (lf 138548935098396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129757137633420) (lf 1004406083345154104) (lf 129757137633420) (lf 129757137633420)) (lf 132507192107241)) (node (node (lf 79724123619464) (lf 3342691) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852204083) (lf 8265123229802647207990) (lf 7852204083) (lf 7852204083)) (node (lf 14564384921) (lf 91268592222216) (lf 14564384921) (lf 14564384921)) (lf 66527500640313)) (node (node (lf 84626873552489231146975240) (lf 7600743184681767469072) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 8265123247394833252438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 134151559610406) (lf 876647) (lf 876647)) (lf 141304224522429))) (node (node (node (lf 1409392645) (lf 3457297) (lf 1409392645) (lf 1409392645)) (node (lf 778267) (lf 9150449835259330035736) (lf 778267) (lf 778267)) (node (lf 15503909063) (lf 1062972118746890278) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 9002893911361545863218) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740152582155) (lf 3227973) (lf 24740152582155) (lf 24740152582155)) (node (lf 127555698213000) (lf 927847081589604396) (lf 127555698213000) (lf 127555698213000)) (node (lf 62128917192783) (lf 1062972120223285308) (lf 62128917192783) (lf 62128917192783)) (lf 16443662515)) (node (node (lf 14161191059) (lf 3506545) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 9298276008120105762874) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 81373255860236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905641238713)) (node (node (lf 119309428072601) (lf 819734300642869264) (lf 119309428072601) (lf 119309428072601)) (node (lf 8389140541) (lf 12818907144) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 11946033202) (lf 7315726437) (lf 7315726437)) (lf 1007727))) (node (node (node (lf 2617434119) (lf 3490077) (lf 2617434119) (lf 2617434119)) (node (lf 1564815) (lf 9298275989428408090648) (lf 1564815) (lf 1564815)) (node (lf 127556637982856) (lf 12819300408) (lf 127556637982856) (lf 127556637982856)) (node (lf 16980484331) (lf 8560172059089269456956) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3490127) (lf 1171471) (lf 1171471)) (node (lf 59927477723179) (lf 1135024762163740716) (lf 59927477723179) (lf 59927477723179)) (node (lf 981902380672499858) (lf 1062958370959122502) (lf 981902380672499858) (lf 981902380672499858)) (lf 1135043461982863588)) (node (node (lf 85772108734610) (lf 3539325) (lf 85772108734610) (lf 85772108734610)) (node (lf 35737953558553) (lf 9298167925027583557696) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 9002902897670079692812) (lf 139103322218715) (lf 139103322218715)) (lf 16980599027)) (node (node (lf 10537361555) (lf 9150404794865009737744) (lf 10537361555) (lf 10537361555)) (node (lf 138551150198940) (lf 9395757068) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 134152767569976) (lf 1892455) (lf 1892455)) (lf 1958111))) (node (node (node (lf 1188959098322862084) (lf 3440941) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12953329821) (lf 9150422815860589019164) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 15570821224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040911055)) (node (node (lf 13892968591) (lf 3391835) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260750) (lf 136351119769646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 1062964968028889170) (lf 118211661586583) (lf 118211661586583)) (lf 16712130775)) (node (node (lf 14429659287) (lf 11677319203) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 9298239990318203011150) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 134150351650836) (lf 1827031) (lf 1827031)) (lf 68726792364093)) (node (node (lf 51131384569869) (lf 131951059927056) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557171361) (lf 1098983321835044876) (lf 106115557171361) (lf 106115557171361)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841)) (lf 17249050849)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 6936696433977169445004) (lf 95667712540696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 12819152934) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081641) (lf 129756868477016) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033517067) (lf 3506491) (lf 5033517067) (lf 5033517067)) (node (lf 15503646887) (lf 1008901980485435436) (lf 15503646887) (lf 15503646887)) (node (lf 44535523139599) (lf 1004418177973239864) (lf 44535523139599) (lf 44535523139599)) (lf 140753663541484)) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 4094107669) (lf 105565599039546) (lf 4094107669) (lf 4094107669)) (node (lf 136904298930329) (lf 103363220307976) (lf 136904298930329) (lf 136904298930329)) (lf 113643491687329514818043960)) (node (node (lf 84628054252200188107210760) (lf 9150269686876188377104) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362575931) (lf 9150593986731289870426) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 107763548586026) (lf 942187) (lf 942187)) (lf 139104127525053))) (node (node (node (lf 10000343173) (lf 3195157) (lf 10000343173) (lf 10000343173)) (node (lf 1319067) (lf 9150512885654113337368) (lf 1319067) (lf 1319067)) (node (lf 14564253893) (lf 1004406082405629994) (lf 14564253893) (lf 14564253893)) (node (lf 1941613) (lf 7748479288848530505784) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888517) (lf 3162439) (lf 24740957888517) (lf 24740957888517)) (node (lf 32438747488267) (lf 1080969471201902636) (lf 32438747488267) (lf 32438747488267)) (node (lf 1513271053890756686) (lf 1004418178778546244) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16846315699)) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 9150512907644345892928) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 97865930522636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445854497302812360888)) (node (node (lf 7969822190145161576596) (lf 9664036880) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094009373) (lf 1004406080123928584) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 129754318340146) (lf 7315693637) (lf 7315693637)) (lf 115457138689183988937637950))) (node (node (node (lf 13355786375) (lf 3473695) (lf 13355786375) (lf 13355786375)) (node (lf 2214830105) (lf 10469343260) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 13154902084) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 8707854098070271393852) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723147) (lf 3162451) (lf 5301723147) (lf 5301723147)) (node (lf 1351139265865949226) (lf 1135030259721961516) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1761367) (lf 1004418179181199434) (lf 1761367) (lf 1761367)) (lf 138554908754148)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 119860592590926) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 91269397528596) (lf 16980386013) (lf 16980386013)) (lf 16846315739)) (node (node (lf 12550627475) (lf 7600923328666862616592) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 1004403881369075724) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 12617121852) (lf 7047274535) (lf 7047274535)) (lf 8658067577))) (node (node (node (lf 9731907719) (lf 3408175) (lf 9731907719) (lf 9731907719)) (node (lf 15100813465) (lf 8265006121918684200988) (lf 15100813465) (lf 15100813465)) (node (lf 15906611403) (lf 15839256684) (lf 15906611403) (lf 15906611403)) (lf 1974385)) (node (node (lf 44531361898509) (lf 3342685) (lf 44531361898509) (lf 44531361898509)) (node (lf 3959873587) (lf 105565330604086) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1062968266563772504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 14429642887) (lf 13825064995) (lf 14429642887) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 136353804124246) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 70925010313297) (lf 8117540251321749930004) (lf 70925010313297) (lf 70925010313297)) (lf 114852675792886373586534460)) (node (node (lf 85837127663781805736280076) (lf 9298167898639304491024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445602264933595545760) (lf 12819005460) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843598311524) (lf 127556637229126) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 17249018049)))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 8264961083723387158552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 1004406082137194534) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 134155183489116) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3408193) (lf 13624254603) (lf 13624254603)) (node (lf 1368201) (lf 1008906378532012076) (lf 1368201) (lf 1368201)) (node (lf 100949364644900102929432590) (lf 1099000916973879352) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8255348851)) (node (node (lf 5570207763) (lf 3244397) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460931514418) (lf 8855364999165921312826) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 51133398278219) (lf 120955406614536) (lf 51133398278219) (lf 51133398278219)) (lf 136905775554777)) (node (node (lf 119307280507029) (lf 7084252365015470014480) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124077) (lf 122606687084582) (lf 4094124077) (lf 4094124077)) (node (lf 1990885) (lf 129753781469226) (lf 1990885) (lf 1990885)) (lf 9445872513899808129212))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 1826977) (lf 131951596797976) (lf 1826977) (lf 1826977)) (node (lf 14564253833) (lf 122606955659306) (lf 14564253833) (lf 14564253833)) (node (lf 62129722662957) (lf 9002857885863061717048) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86321394720907) (lf 3293511) (lf 86321394720907) (lf 86321394720907)) (node (lf 90068884532267569981440010) (lf 1008919572671741996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618214931) (lf 1098986074036666436) (lf 50033618214931) (lf 50033618214931)) (lf 68727597867123)) (node (node (lf 15944596496403) (lf 3506553) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 131954281152576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 108861046964236) (lf 1810525) (lf 1810525)) (lf 9445854496202495295672)) (node (node (lf 1269787) (lf 1080943082922672144) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 1004421473286946824) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 108863999754296) (lf 15638241477) (lf 15638241477)) (lf 2105567))) (node (node (node (lf 13355901063) (lf 3211559) (lf 13355901063) (lf 13355901063)) (node (lf 2214797329) (lf 1134992876326191132) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 13557555274) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 9003074065242245660740) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3359063) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852366) (lf 102266258800686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103366625961301253300994070) (lf 1062960569982378058) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8121147495)) (node (node (lf 5838675991) (lf 13087473688) (lf 5838675991) (lf 5838675991)) (node (lf 106115288719513) (lf 138552290541646) (lf 106115288719513) (lf 106115288719513)) (node (lf 1135030266232520860) (lf 103364025614356) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16846119099)) (node (node (lf 14698373275) (lf 9150449830861283524624) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 1004413776973873164) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 127555966140476) (lf 15638257863) (lf 15638257863)) (lf 8658034801))) (node (node (node (lf 9731907717) (lf 3522863) (lf 9731907717) (lf 9731907717)) (node (lf 8265006124671490523280) (lf 113260167282716) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14832672909) (lf 16376127604) (lf 14832672909) (lf 14832672909)) (lf 70926084186217)) (node (node (lf 10035172900632860393480) (lf 3440993) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 113261912113206) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348761) (lf 1099000919389798492) (lf 53332287348761) (lf 53332287348761)) (lf 2039929)) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 136354072559706) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471083827036192) (lf 103365233573926) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 139105067180253)) (node (node (lf 103914386186389) (lf 6862891440528599253016) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 1004410478975811604) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 127556905664586) (lf 16175145191) (lf 16175145191)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 270351) (lf 7600923333064909127704) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 122606687223846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 6936804531906789441586) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3522881) (lf 13624500363) (lf 13624500363)) (node (lf 15637733513) (lf 963872580610506796) (lf 15637733513) (lf 15637733513)) (node (lf 1071978770998051014) (lf 122608163618876) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7718199347)) (node (node (lf 5570453523) (lf 3375473) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 136351925076026) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 9002839845076273135624) (lf 51133398212635) (lf 51133398212635)) (lf 141303956283625)) (node (node (lf 119307817394325) (lf 8855139796094808195088) (lf 119307817394325) (lf 119307817394325)) (node (lf 68723570860077) (lf 1004379691844468744) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 103366038880306) (lf 1990891) (lf 1990891)) (lf 1056879))) (node (node (node (lf 1006706695) (lf 3375389) (lf 1006706695) (lf 1006706695)) (node (lf 1826971) (lf 8265123213309972791320) (lf 1826971) (lf 1826971)) (node (lf 15637979273) (lf 1062954526829281322) (lf 15637979273) (lf 15637979273)) (node (lf 13429734148749317144620) (lf 8707854095871248138296) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731940485) (lf 3293515) (lf 9731940485) (lf 9731940485)) (node (lf 128654538793098) (lf 15033172012) (lf 128654538793098) (lf 128654538793098)) (node (lf 133605361377491) (lf 1004418178912763974) (lf 133605361377491) (lf 133605361377491)) (lf 8389566565)) (node (node (lf 86321931657363) (lf 3375485) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 127552744914956) (lf 68725987057693) (lf 68725987057693)) (lf 8389615707)) (node (node (lf 3959644179) (lf 7084369458605781860368) (lf 3959644179) (lf 3959644179)) (node (lf 105565801365660) (lf 860268902083624972) (lf 105565801365660) (lf 105565801365660)) (node (lf 1941733) (lf 118759604551736) (lf 1941733) (lf 1941733)) (lf 2056415))) (node (node (node (lf 13745036271623) (lf 3244331) (lf 13745036271623) (lf 13745036271623)) (node (lf 6509830161) (lf 7600896313666168111132) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 1826896) (lf 15772377291) (lf 15772377291)) (lf 16175194319)) (node (node (lf 11745222795) (lf 3178841) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 117659421818926) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 122610311200848) (lf 119311441748119) (lf 119311441748119)) (lf 7986798647)) (node (node (lf 84023517546404981246148614) (lf 105557613084716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614297241) (lf 8855446074954330406990) (lf 136901614297241) (lf 136901614297241)) (node (lf 778327) (lf 118757188632596) (lf 778327) (lf 778327)) (lf 70926889492573)) (node (node (lf 18143888187405) (lf 9298086833846011674640) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601592) (lf 1004423672578670604) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 13153992772) (lf 16577781959) (lf 16577781959)) (lf 8657969217))) (node (node (node (lf 10268844169) (lf 3359031) (lf 10268844169) (lf 10268844169)) (node (lf 1876101) (lf 119857237147676) (lf 1876101) (lf 1876101)) (node (lf 120959836651660) (lf 882810542271004722) (lf 120959836651660) (lf 120959836651660)) (lf 13577312605488510992464)) (node (node (lf 10035389081661512712200) (lf 3539297) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 133053122240658) (lf 123157516910646) (lf 133053122240658) (lf 133053122240658)) (node (lf 1549304248486510616) (lf 76974940848136) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 70926621122665)) (node (node (lf 31337759285257) (lf 5756068777307456864272) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 138553498501216) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005191840) (lf 118758396592166) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141304224719069)) (node (node (lf 88521223348365) (lf 9150287705672744402968) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 1004418175557320724) (lf 1630403) (lf 1630403)) (node (lf 1908967) (lf 14496235600) (lf 1908967) (lf 1908967)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 90119) (lf 90119)) (node (lf 121506572181645) (lf 1008889885857513496) (lf 121506572181645) (lf 121506572181645)) (node (lf 178125514752004) (lf 1099000914557960212) (lf 178125514752004) (lf 178125514752004)) (node (lf 16712016101) (lf 129756465823826) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885787659) (lf 3359035) (lf 2885787659) (lf 2885787659)) (node (lf 12282355879) (lf 8855446047466539712540) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 1004410481391730744) (lf 1695823) (lf 1695823)) (lf 1153054011731837160)) (node (node (lf 87970662170764) (lf 3178857) (lf 87970662170764) (lf 87970662170764)) (node (lf 4094058517) (lf 9150593966940080570422) (lf 4094058517) (lf 4094058517)) (node (lf 136903762043033) (lf 93467615510536) (lf 136903762043033) (lf 136903762043033)) (lf 113643749955258445950943320)) (node (node (lf 84628054144109948558278664) (lf 83572547584016) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150619963546) (lf 8855419057754612645974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 97867943788586) (lf 942183) (lf 942183)) (lf 139104664527069))) (node (node (node (lf 4630618117) (lf 3490065) (lf 4630618117) (lf 4630618117)) (node (lf 188431) (lf 113259898847256) (lf 188431) (lf 188431)) (node (lf 14430036103) (lf 1099000915765919782) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 1098976173398556722) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3260741) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400875) (lf 12885426220) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1099000917242314812) (lf 53331750412305) (lf 53331750412305)) (lf 16577880275)) (node (node (lf 12013723795) (lf 3539313) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 113262583201856) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 6789068428839538032652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905641107641)) (node (node (lf 119309428007049) (lf 837748699420786704) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738221912093) (lf 14966390792) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 118759201898546) (lf 7852597349) (lf 7852597349)) (lf 1007711))) (node (node (node (lf 4765048839) (lf 3522845) (lf 4765048839) (lf 4765048839)) (node (lf 1826959) (lf 837755296490553372) (lf 1826959) (lf 1826959)) (node (lf 1044953874094915720) (lf 14966784056) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 139104396091621) (lf 8707746011679214305340) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973579) (lf 3539279) (lf 1140973579) (lf 1140973579)) (node (lf 59926403964941) (lf 1135026961187029036) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089988771729391762) (lf 1062972120894373958) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1135043461982863588)) (node (node (lf 83572884127876) (lf 3359103) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023607) (lf 9150666030031676768320) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 9002920912068589207564) (lf 16980353243) (lf 16980353243)) (lf 16980599019)) (node (node (lf 10537361547) (lf 9297978747454954586128) (lf 10537361547) (lf 10537361547)) (node (lf 138551351550108) (lf 12818939916) (lf 138551351550108) (lf 138551351550108)) (node (lf 7449944167) (lf 107764756545596) (lf 7449944167) (lf 7449944167)) (lf 1958079))) (node (node (node (lf 1188963496369373188) (lf 3457325) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15100813469) (lf 9297996768450533867548) (lf 15100813469) (lf 15100813469)) (node (lf 14832722117) (lf 15570108511) (lf 14832722117) (lf 14832722117)) (lf 16040911023)) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 138550143057966) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 1062972121699680338) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130743)) (node (node (lf 12282159251) (lf 11677491246) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780440) (lf 119861129461846) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827023) (lf 801722102901522452) (lf 1827023) (lf 1827023)) (lf 114852675792889672658419772)) (node (node (lf 85835946946058649289785356) (lf 136349106503696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 141300197728441) (lf 1099000914021089292) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642343) (lf 129755526299716) (lf 66528037642343) (lf 66528037642343)) (lf 17249050817)))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1138821) (lf 1138821)) (node (lf 8117288054694580748428) (lf 7084369463003828371480) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1876165) (lf 14966636582) (lf 1876165) (lf 1876165)) (node (lf 1974505) (lf 134154915053656) (lf 1974505) (lf 1974505))) (node (node (lf 9597722763) (lf 3522875) (lf 9597722763) (lf 9597722763)) (node (lf 100617059360903) (lf 864791188308672556) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465414) (lf 972882535221231672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140753663541480)) (node (node (lf 1543675923) (lf 3342697) (lf 1543675923) (lf 1543675923)) (node (lf 7852236857) (lf 8265006138411358617658) (lf 7852236857) (lf 7852236857)) (node (lf 16711884953) (lf 107761266884616) (lf 16711884953) (lf 16711884953)) (lf 113643749955258445145505848)) (node (node (lf 84628054252200188107194376) (lf 9297843639466133225488) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35738222026797) (lf 9150666047623862812768) (lf 35738222026797) (lf 35738222026797)) (node (lf 106994141370981130044981282) (lf 11409162282) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872513900345131228))) (node (node (node (lf 1122437) (lf 3326229) (lf 1122437) (lf 1122437)) (node (lf 1319063) (lf 117657945423896) (lf 1319063) (lf 1319063)) (node (lf 15637995717) (lf 1004410480452206634) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930667) (lf 8117414170323392626744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887580933094851559428) (lf 3211591) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827831894059) (lf 1116998268757737516) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513262256791076880) (lf 1004421477313478724) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16309182643)) (node (node (lf 14161436819) (lf 3375481) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 117660629778496) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 101164465455116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445854497302812229816)) (node (node (lf 7969822186296669536392) (lf 963849490866208784) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107757) (lf 1004410478170505224) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 134152364916786) (lf 7852564549) (lf 7852564549)) (lf 2105595))) (node (node (node (lf 11208351879) (lf 3490079) (lf 11208351879) (lf 11208351879)) (node (lf 2214830097) (lf 1008892084880769052) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 13154115652) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399416036) (lf 8560262135479863541828) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154239495) (lf 3195219) (lf 3154239495) (lf 3154239495)) (node (lf 11068532865973856059404) (lf 1117024657037197356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48934106587207) (lf 1004421477716131914) (lf 48934106587207) (lf 48934106587207)) (lf 138555110105316)) (node (node (lf 1677910035) (lf 3506559) (lf 1677910035) (lf 1677910035)) (node (lf 8120639513) (lf 123159127523406) (lf 8120639513) (lf 8120639513)) (node (lf 15101304989) (lf 93468420816916) (lf 15101304989) (lf 15101304989)) (lf 16846315707)) (node (node (lf 14698111123) (lf 105562780467216) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 1004406080392364044) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 115461338054716) (lf 6912794663) (lf 6912794663)) (lf 8658067569))) (node (node (node (lf 10268778631) (lf 3440943) (lf 10268778631) (lf 10268778631)) (node (lf 12953329809) (lf 8855301932278463594524) (lf 12953329809) (lf 12953329809)) (node (lf 14832722061) (lf 15838576735) (lf 14832722061) (lf 14832722061)) (lf 62129856946281)) (node (node (lf 44531361898505) (lf 3318163) (lf 44531361898505) (lf 44531361898505)) (node (lf 7717969971) (lf 8265006136212335362102) (lf 7717969971) (lf 7717969971)) (node (lf 9076798001593970114710) (lf 1062972122102333528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 14429905047) (lf 1080977167783411747) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 138552827412566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106389051217826615441096736) (lf 93469628776486) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 139105067245805)) (node (node (lf 85837127663780156267462668) (lf 9150666003643397701648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151776) (lf 14966489108) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621361844068098150) (lf 129755660517446) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 17248952545)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 8117414157133615890572) (lf 8855256894083166552088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834057990151) (lf 1004410480183771174) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 129757942218856) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 1908903) (lf 1116992771199516716) (lf 1908903) (lf 1908903)) (node (lf 131405532717255) (lf 1004410481660166204) (lf 131405532717255) (lf 131405532717255)) (lf 7852679251)) (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (node (lf 11363716799950966112276) (lf 119859250413626) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626206978131) (lf 127552476479496) (lf 67626206978131) (lf 67626206978131)) (lf 136905775554745)) (node (node (lf 119309428007063) (lf 7600761199080276983824) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094124061) (lf 122608834625599) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 134151828045866) (lf 1876163) (lf 1876163)) (lf 9335178535360133824700))) (node (node (node (lf 1220741) (lf 3424537) (lf 1220741) (lf 1220741)) (node (lf 1269911) (lf 136349643374616) (lf 1269911) (lf 1269911)) (node (lf 15637995657) (lf 1004418177033715754) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930605) (lf 9002893914660080746552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940491) (lf 3162443) (lf 9731940491) (lf 9731940491)) (node (lf 102816082649227) (lf 1080977167783411756) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 1099000917779185732) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8121131123)) (node (node (lf 1677893651) (lf 3539321) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925142) (lf 136352327729216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 9395896332) (lf 68725987057755) (lf 68725987057755)) (lf 2056315)) (node (node (lf 1946378259) (lf 1116971880478507024) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472891) (lf 1004423672310235144) (lf 139101174472891) (lf 139101174472891)) (node (lf 1908965) (lf 111063023042616) (lf 1908965) (lf 1908965)) (lf 2105535))) (node (node (node (lf 13356032135) (lf 3309863) (lf 13356032135) (lf 13356032135)) (node (lf 4362346521) (lf 95667980976156) (lf 4362346521) (lf 4362346521)) (node (lf 14698537163) (lf 14966931530) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 9003074085033454960744) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3424599) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594819598) (lf 105564793733166) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151126) (lf 1062972121162809418) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147479)) (node (node (lf 5838659603) (lf 102258474057763) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184567) (lf 8855401038958056620110) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 9298289549712696230074)) (node (node (lf 1286173) (lf 9298023783451228373008) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 122604942393356) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 129754989428796) (lf 15638257831) (lf 15638257831)) (lf 8658034785))) (node (node (node (lf 10268778629) (lf 3375413) (lf 10268778629) (lf 10268778629)) (node (lf 319523) (lf 8265069172313467502620) (lf 319523) (lf 319523)) (node (lf 15906414733) (lf 16375513183) (lf 15906414733) (lf 15906414733)) (lf 62129722695761)) (node (node (lf 82209907356971112272592904) (lf 3473761) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 9150512902146787754038) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 1062977068226936936) (lf 66526426882073) (lf 66526426882073)) (lf 66528440393833)) (node (node (lf 31337759301641) (lf 16107044899) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393267) (lf 138553095848026) (lf 138001394393267) (lf 138001394393267)) (node (lf 141302345474265) (lf 107763280150566) (lf 141302345474265) (lf 141302345474265)) (lf 139105067180221)) (node (node (lf 121506572230805) (lf 7084252369413516525592) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 1004411578487455764) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 129755928952906) (lf 16175145191) (lf 16175145191)) (lf 3162371)))) (node (node (node (node (lf 872488965) (lf 3375377) (lf 872488965) (lf 872488965)) (node (lf 778273) (lf 105563317338136) (lf 778273) (lf 778273)) (node (lf 14430101703) (lf 1004418176765280294) (lf 14430101703) (lf 14430101703)) (node (lf 15906726091) (lf 846774591849726002) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515657) (lf 1008908577555300396) (lf 1515657) (lf 1515657)) (node (lf 999912930287337614) (lf 1004418178241675324) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577896691)) (node (node (lf 10134659219) (lf 3441009) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 138550948364346) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 9002902895471056437256) (lf 50033349713947) (lf 50033349713947)) (lf 141303956283609)) (node (node (lf 101715094446217) (lf 9150287701274697891856) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 1004384089891045384) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 107764085456946) (lf 1990851) (lf 1990851)) (lf 1056863))) (node (node (node (lf 1543577607) (lf 3391773) (lf 1543577607) (lf 1543577607)) (node (lf 1237135) (lf 8855446045267516456984) (lf 1237135) (lf 1237135)) (node (lf 15638143113) (lf 1099000916034355242) (lf 15638143113) (lf 15638143113)) (node (lf 13429788191944845590572) (lf 9003002001051137835064) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537279629) (lf 3342667) (lf 10537279629) (lf 10537279629)) (node (lf 128655344099466) (lf 16107044908) (lf 128655344099466) (lf 128655344099466)) (node (lf 120410953375891) (lf 1004421477447696454) (lf 120410953375891) (lf 120410953375891)) (lf 13724936103172250681444)) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543159) (lf 8265123235300205346880) (lf 4362543159) (lf 4362543159)) (node (lf 1567320846287716380) (lf 129751768203276) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 8389615675)) (node (node (lf 6107127827) (lf 100065222246416) (lf 6107127827) (lf 6107127827)) (node (lf 138551351550138) (lf 1004384090159480844) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443547845) (lf 120958627840056) (lf 16443547845) (lf 16443547845)) (lf 2023663))) (node (node (node (lf 13745036271621) (lf 3309867) (lf 13745036271621) (lf 13745036271621)) (node (lf 6510092321) (lf 102265050841116) (lf 6510092321) (lf 6510092321)) (node (lf 14698504331) (lf 14966997074) (lf 14698504331) (lf 14698504331)) (lf 16175194287)) (node (node (lf 13892706443) (lf 3211609) (lf 13892706443) (lf 13892706443)) (node (lf 131403384938639) (lf 119858445107246) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 129755190755408) (lf 135804250415303) (lf 135804250415303)) (lf 7986667575)) (node (node (lf 10268893331) (lf 119852807774252) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 9150593980134220103758) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 120956211920916) (lf 778319) (lf 778319)) (lf 68727329366109)) (node (node (lf 33537050976269) (lf 117657408552976) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 1044940126306500620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 115461874925636) (lf 16577781927) (lf 16577781927)) (lf 8657838145))) (node (node (node (lf 1187977) (lf 3408183) (lf 1187977) (lf 1187977)) (node (lf 1867908) (lf 123155772080156) (lf 1867908) (lf 1867908)) (node (lf 129755929673868) (lf 1004410480989077554) (lf 129755929673868) (lf 129755929673868)) (lf 13577380161132323242064)) (node (node (lf 79724190736521) (lf 3162467) (lf 79724190736521) (lf 79724190736521)) (node (lf 133053390676114) (lf 131953610063926) (lf 133053390676114) (lf 133053390676114)) (node (lf 1549304248956297240) (lf 7231754255613330292744) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 66528306077785)) (node (node (lf 48929945329673) (lf 684626311150501904) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001260109979) (lf 136355548954736) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 120957419880486) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224719037)) (node (node (lf 103914654638229) (lf 783709901133545496) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 1004421474092253204) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 14764703824) (lf 136905372803301) (lf 136905372803301)) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p29850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100426544c588021312277c56509dd13b62b284ec89d71594275433387aa0cca19bc3d5066d28961e98a2488570ff421544c988021322273c56509cd13a62b284e887d70f441f543ed87a20fb21f4c3d107d115f62b0857c9f07197457945338ac614ca297c5630a5d14b62b1852c8a63158c298457b8ac215ea2bcc5610af115fe2b0857e9ee70ff47b94f6f86ba3dba7b3c5051ecd3d162008f449df3099477c4e9b8aca3a6a74fc3d51d3d3e062d986c69eff197c3474f7d83123dee47a8837926620da7bcc22303cd3dde0fa82489eeb00a475348d991f62362440c933110124ae0e4820c8c8f22a449545df84ca0fba2ebc5df0bae1cb2320c6410c8e168216fc7c905be09227b9c0570bc210aa7b8c0e101ba006a7b7c3d50dce058c19b4f6d8ab21f7c2b84f6b9abe374c0ef8d3a9ed33d7434344c78802131a7b3c1651ead3d960dc81ea9ec7094c47e81eb108f227c4234f6183d60b240f44f5584be3d527afc74b070515d62ac85749ebb196c32c85a09eb70f540b183329eb323d4498c93312612c4e3d887b90f1d131e35784c694cb2c4c5388a65071e294a7abc5650dda109427644c7825e131a7aac5590fbe15c476486ce9ea70ffc31585a096272c4c557839115413d462b0850b04da1f942be438587a60e127a7c22d046e06a27a6c50b04da15f27a5c235048606a27a4c12509913d1e2b285610a213d162b185650985176e2ef85db0f913d0e13081a896270e6c1d38b129e83100409284c69e7f1d2c1c24f3d8c2e09e41628eaa9e771f9c1f64f398802131a79bc0671e6b2434408c8ef102135266a28d4709123522799c0c905ad0e1e1e983869e630f4c3a583869e5f07241094f2d8c56027415f4f2b8f9a1aec3b442e787ae0b9a794c3d104ca0fa2793c5c104fd3c966958d31058a34fa791c5a90bd93c8633386630b4113f626784fc9e3f09e404382b28b031fbc2c04405858e10121f8c7f307e1102e2d4840a9e3b0a4c19b82909e37342c0798d2e9e33354c685817f1b793c5e01b81409e2b1f3c3b44f1382ca13aa204c02708113c4611682370355103613c808d056510162d6861707e609e404380270566101420648a991de22a2787c22d046e06c2786c5c10d8d3c2e019827e9e131e2c3644f07915620be448882e9e0b0f443f9827307d93c0e3f9857e9e031f9c3ca4eff8fe609cc1f74efd8caa0f3c06482d49df703640834ef987763bde3f383ee87c31f441e4825f07520f8277ac6550c6e19fa779c7d307bd3bc62ac87db095615ca777c3f3081316b42044eb1810e3ac2776ced50fc21f22775c3fd0ace15942154ee784e23b42085c7f31dcd0416085823102093ba66ab817f1bc13b9e2b082730b0106ce06d8102835f06bc11781b29dcb04bc2654323879a0c8a031c0230812018c771c73511453b161e48ec49dc3008c2044edf87fa0144072842a9dbb224c435c94910d53b6e479883f928220fa76cc26b1daf05940d84e8b9d16230276ac7470e8a1682769c26f1da303640844ecf87a21fb41ab83f09d9b0f441f844a18ace03942504ecb8ab2097c76285731d93226c47cc8fb11f13b1e13781089d8b097c1f14ec38062048400d4ec182c609ac1aa81b09d7f1d0c0e1836e9d7b0f4c3a986590f913aee2b183d30eaa1f2275cc27307e13ade357812f05f9085e37186ca842b085411682169d57163c755863e901b173c023841c8e6b24ec40647318e6a1ec43984eb58fc61e3a759c75f0c7d3ac600f80f301613abe1b482fe9d5b163c755c911127223fa754c6150c793a9e1f9840c9d4b030c0f981fd04913a8e1bc82489d43102431f8915914a216e4968914880b101442d4e9f8de205bc19b4405927222820ccc3f3080906460cc819104913a762d7802908193a6e378816f09d53a66129822b0ae221244a488f09d2f0fe434b8115097522de45b893910293a56389871d0f913a4e41d88fb12693a4632e868c9d1f08c411782e70f7e0ce2741c65f05cd234e43e8949125d052e3a4852e828b052c008814490a7024c06146918ac21602345c68b0f661a42090c121023e09223ccc8d310a5128633484a085cb0f5c17247978f2e1ebc3cc4005800a000c74148598ace1282404c80910b13a3642b88b591de22d245ec8bd10b53a2e4a4891c915b24e445b47f98ff222b2744c8ad11a724e448348b99272216a457c8af1171200640088d29d0f001400089098b96106a3fec7fd12113a162f685870d7d22be3fe88ae9d07185422948bd9272244242ac93b10a90b861eb82e0900b201445e4e819272214a42ec92d10b939fe2e685ec9cfb04940a44e7b91ee209649188249cf305a40b6801a82c305ac0b3801a82bf05840af801a87df0f441f74e778e92072c2974af38ac6115c2504a25876a09941f74a19910e252449e46cf87920f8203ac12305f901b6036807500351b2636785950d91283e50c8a25069e0d0c5074a2594322bcc1a08a2494330d3419f834b143139d673a83a1071a2a6a73acaa7072a2c32739c9e713c613cc4ef4e71824639be35282fc9cdb08bc11b82129cd709840b181b09cd3169c38086be9ccf166c17a82908f6f1edc3d781c9070939966eb86771ba9398e6d686771b5538c671886771c6539863db87b51cbf013c02982489cbb00c40a4440787e6101a72dc2c9058a34aa72cc25f07bd) (ReplayFast.packedGroup 6 0x21d448e904aa0b7195406488f111ee21ac412892120973bf482580f89233207448c50598fca1d2c3ca50578dd21f2282ac6570925414e3a783850d531aa43e4505184ca1fc41f7504f8cae0b52826c0371e4d412e163867ea09300dc13f5047913623e42ba4805900a2132822c0c90caa3bd2821c69f0d9541061d587d30d9d40fe29e87d10ae540f63dd8386a07706e439f8370a0731fbc2bf50378c420aea81ac0bf1fe140ce3f78f8aa0631f4c816502f8fe21a3a816c6cf0ed640ae4948894a05304fc09e801aa04f0a1c19c823f1ced4096154837092072314481502391ae13622a8c7e50aa140863f9900ca03f153c1338938902f02cc2f687fd102d40760e58fd69f533ea433f4f7b8aea3dec0c64f978fb63e5c77249138ffa244a40fc0ab103d3ff63ee8ffca0371f942a68faca0330b841738663057d405e3258ff49fab15343f28fd4903f032415480f91dfa21ac40f5015847e06a2809c1610671404629e8fbea01f1d54299500d84d60d7c766500b80fe3b4a7dfc253095602ac7728fbf11ee088c41280f8a01312ac7dd500782c60cda7dbc6531f6d40162ca82fca0070324800c6cf1f8a03e27ffc74f039a0bdc1c44ffd9f923fee493867e9ff3210441b81889fef07542984ff58c1e1a2a7f9c76b128b211c4a24ff180fe04127f7c60f1d653fb60e1874306e13fae118823f03553fa60b183389fcf0af41c44fe59f2e15ca7f1c1550319154613385510afd03d6413884501e93bce2a6857e81eb3bcc07a4fe1839614c27efc62d09093f7611c81029fb706ec29d85278e7a149a7ecc43502113f5e22b85309f7f094c7df4fd584e615fa7e9c45709413e9e39f89470caa0aa448e886b110e3e9c16a4f8b84ce3e2a7e8c4571f9f07543aa85309f9b107c24f4fcb883e128c3cec7bf09d91a0e15382e48cfb1a0c3ce867c9f9309447e3c7dd0d9d3f16413889a9f871b3c168886711313f063ef86ce9f7f3b9476d81ec9f7b23e44394fbb8fbe1b3c7dccec90ae53ede06584929f6b24843404fb3837207b2346cf5d0d193ec63a48530924f22744934faf8fee22827d6c2710afd3eae41f88349f533e8c2ba483b9076226a7d3c22306e13e962b98fa391f224927d0c66905c93e7e32b82d69087210c0f640fd81fa210e41288429f3b20044534f9b91ae135a7ccc23f03613e5e3b58f95925223ca7c9cee51f2339ec07d43f187a20fc27c7c50b04da1a427c6c0bf041d3e2e2a7857e9f1322a44264f879b8636246d984051a5d3e1621584449edb09947664f338092012c1244f0384d63b3277ac0f90cfe20a44934ef3844607b2770c65d0d0d3b2e20f84ec9d73032c07d4eb38cba1a3a758c7d10a7a15c2752ccfd1a320b1c6834ea19a7a385c1638d929d33248433f4e8f825e1abc17f4e859a3216b46874e59801a005c0a449518142041216fc3d705bd253e0188ea4929b156474c494b87e63a824a4c5a71d09018e1f98062928f1f3c77a49418b563aca49fc3c91d95102e011840a92770f3c79949398ac23c0a499c3c91de524b61f98ee092470b1c758490984663a3a47dc7ef1d7123be1fa890887c70f241f142d5879e0b52159c27905650ad613c82b4856309e415845738ab215ca20cc3f5083110761fa841c864b0f34192428584ee0a12141c27705050b5e1e782d688a70fdc2294321879a0c82473c3c91cb10f7e1e483de87bb0f241ee43db87920f6a44fc029080d12e61fc84b888370fd420d44b787f212da291c55b0a45149e2ad85268927157c2494849913e212244ec89f1139223e44f888e910b227c4424875913e21d2414c89f105108ae47d822a908b23ec42248c591f62312448c8fb11cd209e47d8826907723ec41d400b9122002a40ec8911039204e4488812900723bc401481b91de206a490c923124121c6491887090cf248c433487b926621ea46bc93311ad24a64a0893e91cb250447248899282222243cc94110f1218e4a0886291ff252447f48079292201a471c94911c523564a488d49183252446048879292221a43ec94910f9246e48d892891d7246c47548e192362382474c92d11d1232e49688ca917724b445d4819925a206246fc93b11bd232649d88c890a324e442847f792721fda466c93911991eb64a887ac920b252c3d64903929e1eb2480c94d0f5923fe4a387ac8b1f24042c7485191fe163a427c9050b1d2136481858e8457213c115484b909a08aa424c851045520c6425822a900f2124115415d90620572005c8070015200e401800a8fff1ffc00547fb8ff6002a3fbc7f700150db61e5836c86df0f2c1b7437187960dc2292c55b0a49134e2ae84d289af157426b44d58aba135226cc55d09b112462af8490891f157c24744958abe1252228c3f708a111561fb845489770fe425d45718ab215c22b7c5590add3d7e12f8f6c9e9b0f4c7af414b8ac6052a2c0c5610b013cee1e88f3a87e309cc1f84f498ac23d32789c5651e253cfe1e98f3e9de310047a44ee584ba3bc2762c7df1d89103630c840c9d7f1abc7724e9d87e63a72741c3cb1d7d20361fa880c9cef0f5c741454b8a9639da171c3d705c50ba61eb82e88a57158c295446587fe119224fc567093d12762b3849c8947159c251433587aa0cd219cc3d506710cee1ea833a89871004261438987a60e221c1c3d307050e061e983808997)) (q (ReplayFast.packedGroup 6 0x11ac23b8cdf19a633dc66184891d0e22c445d84530c32463461e5195981a0a548e044038806466c8ca8c4d08ee31b28cad19b080646fc6069193052a31946298c4d174a11ac02191c918b2315448384892329466e8df91c5233631928e5c73500c9466e6368c0d052a472c4868811239a2e945e38043233601928e6cc0d2326314a8e5cc0d2326314c8e4c5cb0b4a17ac33b8c58a38f172c2f551c5880646fc6328c4d08d2303414a91c5178e30348c98ba52336019440587f918a6316462a848911dd4716606829523262e940218c52a38722bc2294403981a0a546068403238346fc8c98444a37f0a5c60651bd8d463ce28ddc345134946e635185a0a36f008c7538ee300c946d645a884ca367008c45588a310261ff403383491e4546c61a48351151d46361e983d507ae0aec8c682b8a35f220441851ad9d2606228d5c04300cd46a62ce86c6a2cb05cc8b251a7801a005c0a351a5808605f40334cb5802e0a4263ec3d307aa32d48bd8c7ca347021c05851a18c560274160509fa13e17b28cfc61710a1467630c8452a33703cc62c48cf8ffa233a459c801116546662af80d30455465e4c08347130546563fc88eea3270f541eb91918bc2015c148518f8c161caa8c6c599002a0a428c5d06b03d546260c180668833172c20c51878cee18f28c2c08d0c3211528c1c6a30d892d1e5a3834915e1460643a87aca2cf0f4c1eb9166a2ff2abc1a28a96a2fb0f4c1eb9036a2f71a9417d51798b7a3c2a8bbc087016545d63ac86cca2e7216421551718e4e0d9a8b7c7890d9145b64548ea6a2d7081c72e51698f0e1b228b3c0930571459637a8366a2c7172c20ec043083945862e58f22a2bf136c7a0515d810206c28adc69d023a12e28acc125028d455e32a867ea23713dc88d5155874a24ca8a9c3cb0e7e23fa8a8c39302b61b7c176833f064624cc43e8892a29f1f74800c25b2001453644e87aca297130427751498fe240328a3c7e90c1a1a22354c6ad0d51451639f876aa2871ec427651418f661a4289fc0d320a944f60b281aaa2771ec489cc7bf0d1144de05f8263042544d613583e8a267010401180671dc6101a898c4130bca1112897c1d50eaa14ba85fc7d1217d44b606a80d7003544ae1368ef38fca3bca7e2cfc507c544a60dc873f06dd449e1398938a24b1bbc19d51238fa214dc2b94e618f663984173506984ba129c83451218dbe056c192511f84de44661b09118a23b0b9c80c87b3144940ee1d982a92075446e0aa86d709ad44663f68ecc9fe70e7c7f94ec381263b0a88bc53b16f9445627b8b68a22718dc3b6511182de13ba887c2590319443636b870a9527054c0aa8a92a21707141064f2f84263cbc0e382be9ef71f5c12c84f91ef5442612b83a50fa60d2c1ef510787a60724124502383920e1a5c7c1cb08ba14c2296cb53094e279a26ac2390826126426a84b30a592d8e14382e893df056c36f9023112d276e4ed8b8f13de129c5b149db93b612ac2548b5e93b727ac25289daa1eb19a407284a2959f43d4567510580f609fa323c5af1d4e191c35f5103882209fa880d0ff21e142e60ad90b8a1ff003c13f50fd8172116c23e50fb86e243e63678889112943de04990f0a1eb2b2c25589b6a11f423c75350f380fe0422878c6210579218632a838f05520b3c430886710d6226416a821d1f8d43be15e80970126041a82fc3b920bd3f0612f8fc0a1db072479f50eb867e2712874c6a50d95439e22f81d51fee0e1a830c8ff20c14396065824f094e438e81f90e19cf603e2833c7db04ba419a441c15b0dbe08ac44183229097212c07c50df8056030a07ec0fd03cd434e86981cf05f143760208284a17719a485d50d39d6e434c17d50db8b2a3c2a86cc629057d435e09c824d03d5435639e876a9ff33fe40f850aba15607aa869c6ad0a5d0cce0b38332a1a30efc10850cf85da3a0a866c2ed06dd432e2de864ea193048c17c50c782de13b2862c2ed1b49430e0b284eca18312ac5bd50bf8ae23e543b44fe58fa23f9285ecf7105cd42ee07282e6a1530aa477e90a906e142e636f8322a16f12847968fa088bf117c0e98530a16b005c0a050b388ae42ca7d5cfab03cd42ce3d787b3216314c411c885896471cfc39e8b22a15f0d4c76687b10f664272856c94503d942ae422888ca15322244364ff383721cfc7f981ec9f2f068c0a24e998c6e12ac3e88ee51f2e23dc3d28e98a14f16a475350a58062030a851c1651d95428611c8530a13f1ff42c7509b850e0b8c17087bf2135201624a84930b96201422a509d850e0b9c84dc23f067142660de836e9f4303947d050978162425640e88aaa12722ac753509185660104401885ea11f17b4846c7fd1145422e14085e5054906ce05f81b2a0a70f4c8295089805a3ccc00d50879f2a15c2842c2390211420e1d3906ca10320dc44b83e2a0ff16cc3654fd78e923f5a268c89103761cf411584d10a4941f6211849e908706ec421507b82c606b27ddc25f1f7541e62c9859d0d953fde15e82b90c563fda83bc5b71e1541d601790738b7a09fa838c8d711e941be20f8440a0db1b3c0f6906b908a226a834c0cb01f1419e32980cb1de9419611883ee851f0a3c179801aa0c707140e3801a9def09bc77b484b904a212a830c91d0cfd417e0e48f30a0bb16fc365504b8caa032446388c11052) (ReplayFast.packedGroup 6 0x4732618c5a5004e3a9c452885b246230dc163918719b1240e8fe9231120630bc6188eab186d30c69188697209a3aac61f4c2fa3fa1ef411e8cad0d2e1a7465b8c7f24560e1c9164903a3fa16949188903185730bc92f8cad04f20b1c30b83f923b632aa481c5a52462009c7558c3912061bd47a381730342068c7538ba3185622ac3808813187e46ac03385c10d9630c401d924c9d57009c2d28cc79d4e185c1638087004e331a481c5a51206413461f4c3ba11a3c8a481c3f30ac2158c20488a712361afc3ac87610aaa0824616475da4f231a42d292310eba240c61d8c2f07e647f461b8409114e228c48d87fd1d561a5c82a4eab98d23aac79150558ebe1afa481d27918a231a493c91fd12063aac2d28cb10d264134674869d080a320c1b492549d5731a42e685cb209a3322658c3f30c2e09e45ac49038c2e09e42d2890307e648cc92c8ce30d2e2d667c484089207185c16382790b4a32b492f890319611d7693c8c690b4a48c48fe904d0eba30bc656925f196232dc13c82c70c2e240e1fc875f0d2e3aaa3aed231089a30a401382c724fe49f430b82c7010e009c2d285610aae158c2b3894b24f63a9c3ae875b0da6228445588a51172207442d91cd056245dc8d191870c7a0f2c29d853d019219bc5ac890320a949f693e8cf4a4ff0b1c01391fd2466338c34b927aa4670fcc9198940a4fb185c37a85a5129649ec3ac86931e1949ee30b82790b4a0fcc75388a1114a214442d85e70c7949e62e19048a4ef15942b385cd0b96309293ac8ab103a468a563cacd0a722b1a939d1f717dd49c6244924ea4532fbc91491f718e1331e2b085631156229440e8cc6a45318b45f780a1006e09fc2e1847e998f216c059863f03ae48a2612ccc71ee63092915c2090ac2158c915526f8c420afa936c25f0fbe0f8c7648f5ea4d719dc5a85269895612a45a752678aca159c2e685cb17d22fde7b98bf6a4bb49745bd8539150549960d18f46a4c715942b385cd0b96306c7b98cb8a4c32314249525f8aca159c2e685cb182f305c7b98ca8a4bb158c5ba4cbf853e112a610c5650ace30847b98cbe999315942b38c271ee633228ffc5650ac647fa92dd1f7090149662b285670b9a172c6118f731981424e01380b3103a424a92bc6210c9d45ee28a917aa4ab048c17f52538b824412928c5b9220942561639177212a3bba88ac4f92229493e02385cf08353d162b28563098a3d1400b924d8b363baa3ffc7ff11764742925cf590e1d49261048144a48f235c418404d809a3baa922c5ad0331490e2528b72a483028411a823d0ac604cc0f0820f0a2a29f291fc1a3247b067c225523b8b86440a4a0c2c7128148e62c98f0aa46f15842b18a8516ee14e45be52358b5a252a919c91711521022918c5630ace48be04e862b08c948b609186a505fd48ae3c58554a4531d642aa5227802a030a912c5610ace28cc068ca27094a28d2066c0cd01a21fda911d02b0ecd488611a823d243f47dc8bc820ea43b170478552118ac2158c908521b8aca158c5e9521986760d9a90bd04d0f1d485601c8146a427048c0a35211946228cc29c89f8a41f17048268235047a3c2c107504f81a6413a906c50f0d913c1e783813a91bf237c451520b8f8a1ed434752098f8a1ed434452078fba194c12d84a91f6a0f8a902c7db09563b94901cfa30d01018e0208062a4031f741ee4fb59f6a22628ffc125099547f62b2856323f147ee3518f44a3f304942624bd388023afa5e0cbd31ee62f028fbc5bd209147d6327861f08f947ce3e8876ca3e32a148f7c53714f947b63aa81d5070d40b63e9873d205933de2d68cf6a3d709ac1b18ecca3d31fa439951e786b20ce28f2c19923c742342f551e18b5222ba7eec22d1fb9477e3f58faca3bb0dcc79651398fd244e439551db9d5a461a8ecc7490a55475e04480b082370fe408d8085810a1fda8eac5cd00820a0a8e8c08923a1474e2e580430835474630a84528807172c20151cf897622cc47751cd8c2e0b1c78f51c98e961e428e2c5cd21b947062e585eca2231bc488851bf88560134225519ba082201c44951958e4e3c228c9c5b30d461c8c365506d84a241b28bdc11d0d3a12ea8b6c5b90d993a1e04182c099f305fc0334c539022314a66fc6170c7d32ce39386ca98db1f6438583e318b3227449b4c559e4624345f2c8a903312f7e3ec83e297a3164c8d44bcb9dc6019a404c80911552f0e8b68856977b337c48b863e97370f4c1ea8c7d05f616545cd8f0b17c92e6e62a83d507a60bec2ca8b9b06223c2c5de4b9b87a60f5417c82fb0b2a16741eb801905821a4c6368c5917363c2c5e84b9b9e160fcc002827717962f0c14f82a10c2e2e6c5ef840b0b9a3e22636cc6d22f22f1a62ccc590b5e16ac5e89179196531661e983d518b216b48bd8be522f233e267bcea7122a18f266fc8a91d39330e02091b698fb0f4c1ea917a80c301040be806098b30bac63e4c5587a60f548644c538082019a4a0c6171281100e0218402987b172c33b85ea981b019479a85ea915f1c142f644038912106a002cc0d052a100c6618cdf237e30348c988af000a11ac22248afa37e3192002cc0d232631546298c3d080631642448005115e3a1a66fc295181930f661e840299a7241c2f54c3d987a303414a8cc3974a007c5e34c3d800646fc6069193232a))) (q (q (ReplayFast.packedGroup 6 0x11cc34340cd9e8a2fa41fe80cd0bca1d742658137174200845ca855707f2113c37a86ff0dee30847a38173085a14845fd840a889f0ff406686b30ace15947b98137174201343da87c10bca113c39585ed121a22a4205842d0a41113e02685ed0ace2d4c2b08b7b0ac62dd44bd813717420134483890d12162144454891b089e102c35f8c1b0a4214dc2338c228b1715942b38c248b130ee43c945218aca159c60b451f82460522265c1150226132c5f486af17d504de28f8136899715942b1810d022a132c5f4451f8aca159c7b98c0e897704cc3ae40cd8aca158c34b869917d23afc5f5404d8b8a17342e580cd174201342e685cb019a2e8409bc295183103362e585cd0b8a03345f5813718323bac0068bf706163c9c66441378b9a172c0668beb026e0a4c5f241378bca0c0c3ae40cd819a13c402d85cb0b9a090c3da82350f82179409b8be503621ccc0c18705146d04de06684f100b6172c2e682430f6a08d43e085e517ee04cc0bf81ab026e332439586ff146d04de0668bf70b9a172c90d8be9022a05fc2e286a5026e48740108bc103be04ec149882d18321cd45d841378b9a172c90d8be917ee0454066817f004216242c585c50aca159c25d8f731dd62ec409b8c150076005c4058bc10fee0bfc0438373181112ee3e282471832326419382fd05f6005c1b982e5052104de2e685cb24362fa408a80cd02fe00842c4858b0b8a15942b38f731dd62ec460a803b002e202c40987f705fe22ac1b9840b1812497c046846b24c503362f2875d0b9617340668cc918422fe492f8023172a17242c185870aae0c2c75388a111562334417881317d6486c5f48137022a253209bc5cd0b960334664830b17d6486c5f48c2117f2497c01185831d4e22844668587026e12ec0bd85cb0b9a30845fc925f019a332409b896f172a05d42ab85c90b0e008c2c18ea7114223341858beb24362fa425c84d911b6212446b88a30ffa171c28c851f0a424964931890108da1bf493b86750be12fae2b2856717d525be01185831d4e22842c4858b007a1fdc06391b6819b172c2e68c21019a25bc933872717f2497c0118b950b92160c2c385610aca155c8fd851117d205cc08a8ea717f7228445588cd105e204c4a6c4b9097604ec0dd806b00ce093c01f803d248e1362066c5e50eba172c2e68be500b604cc7a5817d0b9617345fd8cc918422fe492f8023172a160c2c4858b0ac2158c2b391fb1e8e2fa437a81151d4e28cc5138a31114222ac45180cd105e204c3fe813b00ce17c40dd8539007e1f6c4a64bf98b9617345fc8be517f633245fec5bf22052fee2f283110eb92fe621685cb0b9a2e5a5fbc5e50eb92e5e1498c18972b15942b38b971ee62e525f7c8a510b618ea5f5cc811ee630425f4c5650ace307c7b98cbc97633bac01d8066974315942b38bb11ee62e825f2c5650ace32247b98c12978315942b38bc097c73a044054bdd8062051a563c093057925be39392649297158c2b3809508c91d764a580331e4e2b1c6038ac717ba31a42d3926712961d743e287b508de11d423c8bf917ea30143438bfb07ee185433b8be30aca159c13b896f17d212245fb4be397ca21325eec5650ac61a5c34c8bfd17a62fc2563c75d12962b1c23a8207028a15942b38081088a3dcc1524bbfa37e1102563c75d1296081c0a28f9708ea48f24a5c0b11791211e13c85a5233d1d763de87b50eba2fbc90b8bef0eba02c44238ac7177e2f7401b87b5046a3c9c59183ef12952f763e287bd048e1ed411e82051e160a4c17383c7078a164c2ca900d06a63c5c03a80191fcd2efe5ee8be30ebe41345f34b2399f633d43b28ca6958f413456387b5046a2f9c67d8cf50eca329c1028ecd078d2b1e3da82351d9a252e563875f0ec62f8c4a58ca4958f2f7467987611946252e10283c69283048c8029048908f2fbc3ae80b1108d248e0c4883b90760f7a423c7b5006e31a43e08f27108e1cb463c8c470e022e0a423c0371e4e0a4c82485a30b2616542e191ff18c631e4491884718e231446078c5f07e6066413b85cd0d2e228445188510ffa18c42f54923848e1f141738bc918e231446078c5f040a02e41f985cd0d2e312c15e8f3d1851240e66b851519cd211e2b08563158e29523aec0b123ee45e45df40b1a4e648a46348c710162240c058875d17fe48a49188beb18e230044238c07246625045fa89170876206c5fd8923173d211e6348c71016248a49188beb0eba2ffc05087c5048e1ed411a884717ea10ec3438bfb173e040c33b80f313c9211e2e08617058e499c2d28846920748c45f585a512051d76914923101622fac6348c710b4a1d74481c46717ea009c663475d8162300463880b10eb9211e0138cb112961a4c8ba475d98d21f143da85610d0e2fec33b856b16f118f629d858d8a7a2dc2058cc6918e21694914923124f21d748fe858d185631a49148c7124f21d7448180b12462413461f85a5004e3a9c45187fd24621bfc61a86770be102c66348c710b4a009c91492790eba240c75388a510b622ac40e88a111720fcc2c684f10a6a1ed42ab87c10ac609e404382c70c2e413493d91cd0162252c8bb863d10a21cac1e58369164606e41cf824f0cde19d42e481eb108e1eb22c6d1fd0b4a48c42c68693185e009c75388a1117230c434b869d209a320c61f81231d5e) (ReplayFast.packedGroup 6 0x3eae09c8faaa4531b5c26c52278fb615d2912c15303113eae1268fab0311485e4408324a03b4074124520b89ea2daa904c6d906921c3a41dc41f0cd5062e12b8139074620ec0c54e3f8eca1d8471f51ff83aa07342644e9389f21f5c0c6c18d1d261c2a8f8c40f088947ae77c86c8a3cf0bb44d348e5845e13b210dc8e5112907be0dd90ad21a9061609c8184831f07bc10c81f08317063c10d818aa3c708840f54f958a7a30bc7ca8ccca3c3220460451db9ee63b7c17051bf868626f28d2cb7f166a0d1c57f519f84160f1a82ac09120a946664b783b510a5461e2a3878ea2f707541c4487f9dc601aa43cc87910fd1e662e691d50f3217aa8bac5090a160d9a595cb2b094e2d028a5cb351f4e2de2898cb351fae2de2894cb7f146a13e45bc51178d762e0280ec239203a0b82889c25909f21b640a987d70aea23d4881c837110224c4604818906161c2a873c80b00c9431e3e686bb0e15423e3eb825909f215d254bc00d244d2a3e5478a97067e2aba841c34f069a280a833c81110bd41560fc80c29d7f00c475f50478e7a23fa45ac857116a2032820c4f71fc53e9e12f8fa6a07f225c440912094030d1c500501d86f2026c80c501186f20afa547c343069a2a3a804c02300822f2e5e58ea6a00b04e4801cf7d0ae93fe60c4822103cd3f9e1318106820308fc0804fd79ebe3b244734fa78fbe411c4734f5984de3b327a2c0271e7b17346674f1795861aec5604ebf840a0504757c01901853aae09c824d1ff1398605f83c699eb492c2ba4cf3850e0ce2625c287189533be36c870e956f129c55b4ceb9eb215d2673c0d905c12f8e011804123aa2f8c0324ce3804e33868f18ea699bb307c40491d499b717342f54cd984c6040266bc92f0e15334604d82bc999f16a484748838aba220a2cfc6e90b3d33363e79112999312a48334cc78eaa439a660c39d1f4d32f612d900297d717445f54bb184a62ec25aec25d16b920be29c882e997716a47ba4cb98b9a4782659c0271d4d30f62d28c3c99630f3c8cc4cab8a72445a651c0e11cc132661d990109903097480442b1858e0ac25f2c7f11d9905ae0b58be498bb0e9c7e44c4b82c6479a61cc65d094530de374914a986b0e7c8944b8f8a922e3a618c251208130be129903e9857151c7eb4c258a924072204c3f3081124e6137893891f70f4447d48e78fbe239a2a5c5630a95308e1df8c21878e07241c44c1f8b5224b22e1c5c31e150ac60438617056130762d78ea6983700dc10481488b3f167c73c801b084e13b260cc1210291305e22d80df093d305637890c6982317442e987c898131b641914c058b6e0a92600c1cb0a5d2ffe133857a97f71efc3dd86b11eb92fde3a68bf697f308dc117820e97ef072c25e85490a5d2fae30d85b10b412fa6028824897cb0a2c19c4bdb8196129c2484bd98b9a0a0a5e0c56701b609225dbc25703112ec629c857091d3094412d825712f9171e27985c691a314548bd853f11d223425d0ca6b0272287a18bc2ed062d2e5e15091790d152e5633085a09717150c22b90b30afe08b411885310f7621625aec0c9095643847724b5b84a61f7c841493f8fbe24fa5abc6370f9e19fa520c0cb0952194c24a457d84e61fcc2be496f81260afa4a6c7b30f761e3a485c7e10e5524063f691ea8367098c0d948db84ca0fb2417c1bb0e6920b612981ea8e6b094c0f645c9868e0d1452045c78fae4432265c8fd113a3b12227c0cd046a08f42f285c90b8e47ec265844f17b6338405881330e6a083c2f280b119d607843e287b50ac2159c9208a7f14ea333c2348cdb0d0e129454047358f8a1ed42b385e508ce11cc6678cef0d0e20b466d444f8b8e47ec06687c50f6a159c2f2844f0e6a338c2338473199a339c3438cd9105b122493547358bca12ec2f280cd0b8e133c2b085650ace1cd42398b4b16d248245b584a518b91cd62f2875d0b92113c60782950486159411a81ab176e05fc517444f819a132c2f2844f099e14d42b08565046a08f439a8a7b041e04cc0588b690ad62f5a39ac4cf0ac21594416853916d1113e29a84cb23f6158411a823d0bca2f6405881e10266083c2278cd88997171c8fd80cd08ea1cd423587c50f6a15942b385e508ee1a1c2658cdd19c6334467986770912133c5ab44cb8f8a1ed42f286870ac2159c417890311b633342658cd891b71594267851516d619dc665482f905a1f143da85e50d0e15842b18ce719b219dc2b58b8a905b15942b184cf16cd1cd62e3847508d647ec2e480cd0ac6159c2f28ccf19d6338428a8477241233bc66d867709122d6a37ec35503591afe35286c68b93303c2f2875d0266171c21d82931e96482c2e48ba70bca1d740be8c468b93489462e45c7981e033414a91308b1747c453f452196a22de425389e4899715ac33b848916b9113e2b58a7e88171704659413780424692066c0cd0b5214842d38cc90b4a162c2f2875d026e11dc2278473178211a46608cb923f649045f440af81e602ba066c0cd0bca1d7409b8ba10266482c2058b971e95102e65d922502fa2e5c5f240cd8bca1d740668cc90b823d145f483f9026e2e84010844f0a42102c45588a310261ff422584cb1e8e05cc365859b1761132e02686f51e45113e2b385651ee604cc5d087c504861ed42b08235085a30840d58c1d02fe28cc2b592251846)) (q (ReplayFast.packedGroup 6 0x24563eb85708c7718ec48a8198a4eb009c93a8ea6a6b34ce438187051c314cd699a8b7aa6af358c6d693558616386a9a9c4a516a613e45135351883e3052905d20b16f14d3e5998a6b0a722cc29a6cf2d08f94d2e70a8da90616357a9a3d34b267d482e9058a349f4b1f6c7d2867e9efb4d1c99f4b0f84b23df2530ca61161d4d2e4939336a6933f1c9a3c92726754676046919ca68b044c7d75343948e2a9a8d8cabf23622af29a0c251266128461a38a109c9f16942d68e4e85b70b6c980531182be06c243fc92d004621fa983c043008235e2097c6af025d2c3e5878a6ca2ff362c1638dd69cb70b0c72d8d9493f727ec9834a03a2fe280a7dac7dd1f6a3f22587cb0f07362aaa575c34915d528068bf8a0114154bb659b92ed143d4c1e9889306a64f1f6499383e2960f0aa482745c98b922c1c1a88a14905b06ec29c882ca67f1f741f1533d9a7a1c046a0533b8fba19fa99ccdbd1c161c047074fa98fb63ea288ac25f0fbe15d47648fc094c34454530838f149d4cde3ee867aa66b2db427a8a36a667115c24f53318fba19ec963c9271f8d44561d38391153d28be88a8a2f1465134e20984b309a53d367a692c71e7d0406117810089a71b5c26949fba622095c12889faa65f1cf40dd853b0a492c1e2e48b069077176441d4ceb8fae13cc67585c6a65b183c152532b81020a92447c237047e027c0af488587961b641a182ed0f5a22144478c0998124ca6110836ea4c3498444d532798b21c32863cc59218d275e1d889d6a64b3a3c8885323808e0a12971c34f25c521e643c9246a6433d5c2d04a73872e0e64539499387460e344c94b458fb22d124a2c3b1128907c609c81f0a63f12f4215510d8d761f3412d834d22aa316488651bf84ae09344ca519784be15d2851c34d139d33d63eb86d709e633d2264c505214504be09784c8a1d715143c749d5a1d627541a78982a1d70d2c1a6898c938b27148df89d4938b0d3487548e591ca1a424dec9c5232e0d441a489bc938b27544c68345138926861d283a313413fe612681391ff14c76133869093831b5c4e040598846016298dcecd045e0ce2947c7bb0f7e4a3a5a2c7cd16894c6614f829506710b0604d82c09d270964749531789b6111298ac5d908552c4606d849e94c7298c588839714dd2d063eb87d916814c4e2d68cc2968f285c1a38a2296132c245a3531184be094c12c89f685831894160530f80320bfa986c7db23c54c162c89304a6170054006828b02c20162984c6bb14711e6e954879a94cf0e341d183a514cd4b0e11792c2a60f28841268a6c83e30e8c96a906b03e14c162c9866aa60716b48db52f784a20e8c96a906b03cd298e1d1838d14c540763e387bb0f8a1ecc97b4f0d8d4a3c32048c091011e092201ac035018540663e387c505b60b7480e4ea38f8e1f1480c92911d454c0631282bca5ff0bb485c52fd888a112c282842aa5f7026c12452f98a0a430a97bc5db05213e6e47a84b31f354bd62828ed6a5e7003413f4a2f89e628ba842c22d21094bc60928140828700640a152ef85ea0d9a976c4f916654b0611792c0a5d716a48db52cd827209343e686bb25994ba606d90f2928b1cf429d81bb12894b9e2378104a5cb21dc18a52958d761f5c94a52e389f24b1280cc6250575038600a80e12031012e0258170a5c304e452c52df8066214a96ec43b08f54b6e25e85470a5d4b661a484f904b21f5c88183a1112e239a881c1530db2440a96bc8c511354b5612883a307bd4b4e12e84a70ae94b462cd859d0cd53cae4948f2aa59f150c297494583d6251479552cd82a61b648d652cb8746239a964c1b9100d291e1d1838d148d33461c18cd107094b1e0e882bca58b1f4409c853d23c547868f08830a58708fc08452c1847e041a95fc3a3154d4af611683eea56b1f3412992b4a57712cc88d52b9883e139a95bc61b0c9d4ad61d892b4a3c709342b888f511e620dc41f91e303114ad629e86bb252b4a542b850ab986a0e7c0dc90aaa5670d4c7ac4b958cca2e52958c01104fd4abe2a68792a39705bc8e5911092470d2c49152ad87622922773c07f1dcd248e12b8922a3971abc19d500582a609641a09004924704e41d189228b1f00848e5858ea5570bd419d52a988020ff427351b1894a2aca8bfd1b122fd4a9e03f92a59e160412857c353215e4a8e1438908a5431844399527ba4f628123cdce7909d91c46284810a8e1b1c443cd870ca52f09b494b529f8396083a94ec12318354a6e1298994a533151c29852978a16160249ec93d1e554a5647a88f3126224a438587a31e554a4e1dc8790a49713b492584e6a523025c15e528f8a6608dc277528d8d762b92945c05b08261112935c93112521aec93552838c024a0a944c1cb0a9214c28d6d1ad0e154a1e09c8a56a50b09cc28085809efb3df42b752838c921a2a8f9c16f0675421e84391f2a503056c26b4f95875a3e5293fc78d224d3e5635d8f94a4fb04e4540527b827229327b1cf630ae526ae25589aaa4ef0d5c39649ab894a26aa939ca7f22262962935c7670f461c2a7d5c1b91f55499e0079018a4cb1ecc3df926386c21cb292fc139150549662a1857896130d441a28b08a49b14f41d58fd6a49705a4264524782a630227d9c25307363eca920c5310a56073c79c523d8a023dca915c3a11f4d3ee63ef8fb911cd) (ReplayFast.packedGroup 6 0x107c633520998ee47468e885010d2208bc1188fcaa3a32e2c27d4a3b8ab6157459d835114753d5e8568f1487db07543aa838486c70d8c13583ec984b1d5461241f1869607c2676c6e50a063b2a0c6c6b30b7e16cc220844509e2141402d8a3d069e063262cc3e318b21c22271c7b909c6403a672c41f1f39232e1ff8ce488a30ffc2dc84508007232c676920924b24c849048ced1196000c3d887af25524e942bd822d045e14c42978f57097a47429d2cced0a8648229c9c7b30f624e4a214c59b08524282990c55f0aba2d2c9048b8b19d948268af855d0ab24c84904915f119615742ac93a4a413457c67688cb000615742ac84012412457c2ae8559264148269048b68a74b3e745b45321883e2da2947c41f09921efc24e5209897a42820e7c1cf0035474622e85a0a2bf157c2ac8b4ea1432e5424e84a308c208fc86c85a0a01f08e424c85329f3b13a4273823f0f7e128a676c4fb11964f142af855b19da107c5a64cf18fca15342bc4ced8abe156c676822f046213b43df84a3169933b634887b10f6613b48e8880099cb11642d04cd5893a127c3df8cc5847e13ba633c49d093e1eec850497583aa403a465cc671196000c4ba8cc491a74824469924692eb157c2ad8559169e2dc44ba841f18064a3c25e8b94998b319c63bc55d0ab22da2633c50109f614045c58c4f8abe15745a54c03893a216426d842904721d342994be1a51e12723a6c74d0ea21682465c8cb08ae15745f0855f16952f8646584570abe15642808b4e9197232c27d4b0581b6128a465c55b0ab214045b848c986923a7c58248018abe156c5a64143801e050a27dc55b0aba2d9a25bc033018512b63f5857888a3187c2d044198fd21b943954003881e313c63b85950b46319c00185bd09f606644508419119a12da20cc8a111461fe4464841908a233946628ced09b6130c2af855d08f6115c5a544518abe1564990400398ce31dc2ca85a30abe1564001802709f63e7475388a111461fe445688c908324f1c25686770b7a33946628cd519da14a426d84c2800731dc2d18003096e200445381988007319c5f0847918ee319c29a85950b46157c2ae85590006106427d84511d3a228c46484ad0cee33946768cc509b6130c2a18b6889f715742ac86ff0332237c27d44518b2a168c2af85590332228c4648c028007168c2af855b0ab222c43fc88cb117622842568ea70cee000c2288cf0980712b433b8ce5180633b48af8cc497c3168c2af85590b7a2f8433b93a509594f1e2af855b278d319e2db8c669f3b3a9c7ce84b699e333c45f0846f19a912de2ad855d0d2e12da9d2d3a503314f2604a801a91bb233446e44198abe157420c53c781121142990c67709590fee1fd840f26414f162ad855916e14f0e3f78578895f203c46584aea78322e404582b3037a1fda9dfc7050be14ef63f383eaa777005c14582f888ab185422a51b38b9a010445091b31d0243729dcc2a30b6e412415081aea0e3489c83884d8a3c314f41d58c809e931fac7a44fb984be3ee2088c111021e044c8f051a1a34221629dbc26f25d14ed636086c317294ece1ea86e70f914ec6136857aa7531ecc2514e5f9cbe0a42355c7f10cbe1aac34750d98dda13b21bdc37b21b139de32f8e7727520b8a9d7c6a905f51aae15083f08d4f1aac35387c8a75b1ba43e486ab09dd4eae74491c6a753037415f53a794321da2258c4b1274b232c45253a38d421a7c3e453a18e4a3c229cfc24f076602ac0f651cf8b821b32840c74b07113e7e12d8c9187521b3a647c0d31f3d1a6e6488c8f0491145e3ef825f07c6225c49886d70e1e226c47c857502aa42041a886d70fbe097c2ac83c9094a19cc93683e3112e224c41b88d711fe2edc914911b0d36145c08a8043239d42061a887df04be420488748ef912e226c46b88f924524b4c8e38e8911dd4e7637186e10b414e6e3d287668c831fa432086e10d821cb27e2c25b1f894e6636b84f70e1d4e5e1ae8fe8a72b1b949c9c41f23af3b2c8e8c23f094522de8eb88b723a13f167e280faa72319749c7c7ef0d1d48a60aa84f724514e2e2fc938aa71b1d243a287b90a06242c361924b084a3b529c2c7db27094e2e3028ed4a7131f843c75387883e43d29c2c25d095615d29c1c3511d894e063c6820ea6ff1b04485406b8dca13b2034c06b000201a20c5c34b03154df63f585090af14dee30f8464a6f317743e453779b7e370c3af8dc4a6eb04fc09e83d71ee209240e39028a6e7096c9a4537186b239aa9b7c399074a2c329b6c25b0d9d46062af83cf0cae460416b536b82c606a28d4c5b92352193a1eecc5907b92ffe2a78bfea6d3153c13393678a1615ea10cc73f04314ca62c885990c9d43ee254914e83df093c1d980ab03dd222630e864e90db225c4498881110e4ca419146038f761ebc34445f78f761ebc2fb86888bff04cc18c45f39cca373210ec5ff0be63b5210cc38f05521f7432a821905aa087411190fa843321b4435888911260dc410c8fc68bef17dc3018ed4a6cb113c634536384da14343f586909ff71f747fd83dca6c318349afc7e90d1d388608a81131c4107960f081e51aa94d760108ea680c300840304b458fae2d128dfc255237d2d063ea8b40a48f0d2492351cb8de2472a9adc023183930de0b48c36971f1d445c750ed877243b2268c55b09a1)))) (q (q (q (ReplayFast.packedGroup 6 0x27e450280ab049e1a9c51380cb01f2100450286fb13f20db44c3824f1042209441f88f70bea063451945f586da261c37d89f904e6449c77985350a8617d451c46a788020db44c386fb13f22814055824f172e09cc8938ef30d562e2c29a8a39141a28c41d988430d4d2e5e3f8840106da261c37d89f9140a02ac1278a330fae063447b88250d4e28347e98e91146218b43258cab03de28e2353c0c901f106363eb8575031a15ca2faca3103764e7a200c36d130e1bec4fc8a050156093c1e88955198a28e43e68b97146a1fc46738a330a7a129c51385670cba3a44941868f0c5a190c2fa8ff303de168450d8a310e9e1a9c2004ce7a24e339c2a18a3099cf449c29a86fb13f228141d987cd06da261c055824f03761cf435d821e972f0db44c386fb13f218dc25584a91466289c5c58b9703de28c2662c36d130e331451a84ab18ed33163f38cc5144e192c7484cc586da261c2538c779faa28ca637c7f107d5316636b9046972f14d489348018e963c021b6ca05100209bc1b682a701b20b943d98ecd19ce0a64769480190023bdc37d89f9075a200488f8a370d924c246ec480186da28341548a1b223e28dc1c583b714721b2435d8c5910023d6463783b71472316488f8a370d760e2c4008f59053e2e5c0824c6f947228d431b8e1b1c2a11e414f8104900328dc37d89f90fe61fc45198a3504a63e5431b880109e228bc9c9935286db09bc1b68ecf18de28dc3648c6f14721aec5028c7704de331476687f1146a18dc70d8d970c4243ba662c35306d931de857836c98df0db44a1c7e7256521c620f8b1086db284c4a18a1b05da1bec4fc81b9140a0e6c1b6888b10e201fc9db8ed3144e413c5064943928628e43f3826f076e0fba4a1c9431409316637d89f90a7a31bc3f98a329287284c62c8943146931be29a853d1f5a28ca4a1d11f146e18dc37d89f907660b34432886710f6250c31b83b30eb20d0c35d83190d92333470d81e122f2350262cc75901d21fc47ac911f146e1b2435d829f05260a8491d8d1b1b0a38646f4804125d51bee13286fb223228da627c5910b361b3237dca050dea3be451c86c90d760ebc37d8a130f56286c1da8dd8920b02fc77d46fb86a6281477c8a39075e1aec37a86c90f9a09941f48ecd07e20ed43f88a33143628d42ac83cb0e7e18dc3b38943125224848578a0d0caa241433d86fb1b891eae1cc87aa98130ae404b92fa831b28bc27c818d0fe230bc51c864b1d9a0a84345418d8fe22554116826513f230bc29c8a391462192c3a492db0319300e32a87db270a12ac9014be18fb64e14255905a903f093c40f4b8d825e44425c4c60d0d152e1e2fd86070b41280e23e937b090928065008a02970b16b42d485af1cad2cfe3738336967702040d7423387a608cc11d83d123ee0efc1de9179270128061ec8a0091df095c12d898883cb13e444b893111ae20dc1a8825f0efa1f5c91481552732171c88785a7008623ba0f1c1e51a4a078c698443d84f2021c3fb40b1887a02c251ed097125928ee3e9863727363fea464c7d3069a24cc44b926b112920063e890868f570d0c176873f0d761eac97246898fe21a223d5c87d110e30223d3c53d04a642fa3bed3851d924cfa362c6e509cd1a367ae868e831b4a0c346402b84de43ca001c0030efa06342af855d0a022d2a001c77d000600ac36285430f5616fc2bd8579045a1fac8c187a68d8b0634400402b831a157c2ad8b4d0efa000c36285970b7216cc51d822d045e28f42bc87a70f621ebc29888c9097e13b4242844b084e00aa51ec5430ef928ee3be85430af523260c68c4e8d8b06342af855d0d8a2d2c001869f0d461a843be84eb046e4b3a362c77d0d8a1eae3f285450af11b16001877d0d8a1fac92c47a78a5e1ebc2bc479f8a8a052a016c02d0291074e2a386c8839f074c0e7402b80564f223bec18d22bd08960b282610355087e8568768831b06341129393043e31da0c6c18d044a000c38f90b30efa1b22271c7a70a21087e5c5818d844a087c3f987e5031a2e2437a84e300061b143cf85010a1628ea3cfc0030b6616fc112821f0fe606345c4939314760ffe040844a845309bc1f4421f844a2e240c6855b0ab215745c2833d0f661ec420f84c907fe28f409788c8831b2e2437a84e3044a000c35987ab0ab6087c114879f0aba156459d8b85083e4e4c278870b031a24dc362889d07c61f9c59f4b3b9712157411287ef0ab62f845c387f316762e340018c030b7231ba601c2250fca2e2437a84e30d8a000a5c6c0030d661eac10f879f0cee31625c4c225171a156c2ae8559170a1fac5c44b8d97c208943d980030ab615645c6871f27292f861128501272513ee138857a89c7138c27d822500061a8c3d987b10f4f107c1ff44e380061a8c11287b30f5e100622b8400885340ac3674401893a403c42c43ff998a128a112c0032412089435183ff083e33521ffd1d10ab6156422b8b70844b48249d283ff080208945ca8457180508962ac91d100064c849d285b90b663b845bc8457000616e42df85350d661e9c112821f0ab215242a3847f14fe2df405083b11ead10069048003080216fc2d9906e880348249d283ff0aae10a21ffc40107fe0ff45f04429972a10a4850874d0b42118442c824509c61f229d2d1d127894c862ad855923a22dc490492a988ae) (ReplayFast.packedGroup 6 0x39e60098e7880db004c036401b8026006a2d0c0130b414d9e1369366a7d71fa49f553f98a5e280a9fbc7bb0d1d4c8e11d9322a737096c1f1529587564a529cac655273509ce1d582728efb097c3be50198a064e52751d0191d45222e0e6888aa32f1f7c8cb4e578cbe395a664c50b19914a663a49298a7eb16bc65948ef84be23ba9f9c25b267d4dfe370937e88c719842314c5b8006316a7b8c0131ee149ce1a792729ec7094c7b151038686440a9acc33d26b107c612b81f09d47189475152cd86864b32962c3b12589220e1e6888294e70e34539405981c601628edcfa123b5485e90b8896a7e3036c42c53ef8afe08bc19d431f863e08aa9f6c8bb233943868708572a66f1b5c47f50658f6641922e3d08f11ea24c427c85c702aa0c2c8015081a1020ef27cfc7d31f3d3f160658fc4a40314f47dd4927a66e249c90044fd84b613f299dc653094a4cea9f5c60b1dc14e963a48792a52b14ec99247678f9e18dc3b34cef89f24a52445c2f30711219e3eb8cee86e3070c3a18371059e219c4454f6983924e941c386ad0f5e0bf41a988da9ecb004c3f4860b1ed11c7e27a8f648e2b1c5438f87c8a7d317ac0cc93e78b0a2fba783c0291e0d4f963df87b30e553dae01481151e0f3c1c75341e383c63daa9f1c65d26bd4f861298251049e27423b5c53d0ed54f7e0be81811a254f7647483daa31f1fa48c744cb8fbe132a9edc61105494f6605582a91a554f5e3dd8792a7ab1b9c950c7eb0a124a828cdc3c90376466a9e9c807107a079a9e8c7d10ae14f3e1db93bc9797008c5e553cd8db20d1c38553cb8f721e4a744ce8923814f26255867e905b04e441653c78fce4032265c4cb232d400e12c9002a78b1f5c5d84f598fce3d629d2c3b526112f8612e8be09f230e941a688e69ecb05545db48dd84ba3e42410c39f1ec913f63298820823b13f4267811d0d3a237425c4ce786ca339a9cdc7dd0d014e5e1d590d720d644229c0c7ed0bbd462e8c5936c89a30f24268889b18614dee0dd90d6a6a709440dd81eaa64b1cf43e98768a0db02ac8365323847a1f22990c6e706694c260e4838087d71fb41f552fb8b9e4c8a972c72d25c71ee43c852db84ba12ac7d2490584c62412901c3b524054af617f83549593099488c435584d60d540b18ac9066d3cee13283bb1e75444e1a491129e7f194c7d445978fce0edc95e8f3e8027165c009827ea59f1fdc4058066a53f0594274526b8a1233c2932c237045e0842904c65d0939480e3db85dea3e745e410a51e586ae1b9c19b822f1d9d10663058503083141ee1ae907aa3a3098488351c984c24a7a8dcc7810eea1f228d7c2530a723d8a7f2c53d04a63f921fec3fd084a46e4843461b8c3618743e451ab89e644328c4c3b125c5460e2aa8a0295931ec47664ab78fc21cca4dac9b5156e2b220a5c5470295457e3c58484a21f00640a350fb8e661f8436650f38f7e1ecc399446381be118a877c6c10d861682511c54f078d285e50b8341067e288a578c7e72391285e50b834b15e143962ee86e5085542b62d485cd23c942868268730a12f0d2c1a68a36a10f1b94275506f8fd21a32815c621205513061fe842502d213ac26085a0a0b7009c82bc5a90b9a3382823c7e30d1d11463518450943f063450f50458f621efc347502ba4de0aec04b82e688c7118c42c4a2b894e28aa807c7f11efd3fee32e93149fe703641734f9584a614e42b94f778c4225ba72dc38b1cb63c9261dc6f123e514a661d8c1e825f14a40974f579c363c066a082c71b2d3bee3a98388915f17344574ef7830646aa748c0412311395e14382e699cf143c59d4cc984da058c1ac915c998f1b9c9cb4cc582a646bc9234c7786be44d23b6c3b10d761db25cbc3911f910d8e3f6836296234c9474f49f98b26167436649558eb20efa432c6a30d99210e2b29056904312a49a4481f82de1bc4143833a8df704840a38149032a3dda355d0ed070a1d3c36646a784c608422fac0db1f96107c080844308d62c42200cb0914850db62dc827e864b0f340a9884884e71f4c0dd853b20d9089e06590fa831b089c51a818d146e4d84502836d130e25540c68a37044e28d437d89f9015618341398a330cba499451390e514721b0c3608f5c844f28141b689870df627e40558227141a09cc5198c9909562d7451c881f064909ce0c68711146d089e1b689870df627e40c68a370fda089c51c8c99146609cc2848690844f31dc0c68a370fda1bec4fc83d112aa089c29a85391462158c3a484010f1e1b0c3608f210f921b949ce845d2481100637d89f9044e14e451887490ac60db44c380ab031a28dc3f683d112aa18b4322864d19924e7451386690f91089e1b689870df627e41d68fbe831b089c1b68987031a28d450286fb13f217d45198c99147210040558a0d103e2d74192ca1b0a6a14e41db8cc71461089e113862d06da261c0c68a35140a1bec4fc85f51466326451c87e7015642bc50983ad1f7e14d429c8a310e921e3c3ca83b71436434c176921d1a59089e1b68987031a28d450286fb13f217d451987d5080202ac1278cc9208a289c50680e50cd242bc1738fa114260a0415386d9075a0d0c167886510d222044138325044e03e22fac273031a28d43ea8a0506da261c37d89f9224e3bcc29a8543147228c431b81ee831b10041b689870df6)) (q (ReplayFast.packedGroup 6 0x48dc3c9838b0c9618b42b085630ace00ac29c8253169a490c5b9865326924d3c3ed85630aca2d9c18f892511f215d427a84f3146224045ba431f8ac6159c5a686530fb619fa015c7bd0f6a14d43448103246e1e4c1c5864b0c5a15842b18567169e2dc45bc851b0a3a194c0158489063e3ff4599431f8ac21a2408192370c962de43de87b50a6a1e4c1c583b716320dc418f89e286e315843448103246e1ef43da85350f260edc58c8abd0c962de42b18b71071618b43e28247015642a41b8868315c100ae3168689020648dc3de87b50a6a1e4c2b0864b16f2158c5b8851b0ace2d3c329838b00564d049a783b716320c7c4f190e314823a2c33e431f8ace15845a786530f6a155c88f92b316f62bf43ea8884805718b43448103246e1ef43da85350f2615843258b79157a158c5b8851b0a3a0e2c2f280cd091a00ac5998251063d12362b38561169e1a2408192370c962de432987bd0f6a14d43c9838b0c5a158c7fe934f076e12341e58b18891b12342b38561169e194c31687b50aae1f0483087d524c62dea246c5650ac22da43da87c10dae1b7c5bd927715f900ae2b38561169e091c254802b13c50c7e14085670ac22d3c329856516d2155c1e48c5d0fba4d2444d8893113a123447f831f04561b5c57e8155198d02c63448103016248da081c6890ac2158c08191ef14fd040e2b085630c7902c6344917917aa15845918a7f157a02ac4f18535048e08d45ea847d020607840584b238c962c8c29c924319952c8e32586890ace2a0453a84a51995252e32984a50fb63edc74593c88d131a2462b8535047a08d4a07820f0182252c481c59304fd1d0e2538b268d1314d411e8235281e083c90e8535047a08d4a07820f21b6240c29a823d046a503c10780bf01421d0c591838b0f8a1ef43da85630ace4884785878f0b6e504c62f8515169a27845bb80cb04ba1f4477a900116e61a245984903889a14d411e8235281e083c3de87b50ac2158c5b88515241e436c674922112061e3c3af8b7ca1b715942b190db0985483e29a920ea82300fc9674ef58196194c31b8ef4a3fb165413f50f9848608d43918f47087e06a255dc07100351d0e2b187431575395e12f84f30dae41ba3a1d1fd0e862b0a436c4f317051d0e2b08b23157a0e2c29a82470aca08d411e856707720eec54d8ab315722a9c3a1825f0fbe21b454890f9041e028405f89ad094e032c8a78cbd157e395c54550f996460e2c1dd8aa70aca2ae42b08abd0fbe0ee454d874304be21b454882430f8204cca08833705d643e474154118aca2ae43ef874304be21b4548833d11ce225c41b871f06b228128fec5610a6e2af2663cb7b198e28ca89bc2a109752f4639286c89647158ca088bd116463276561853715752c8e11a941116462f4464e87b5226e14dc1d083ef167144de2b183af16ed2f46591913717a2327289bc56115792f46a0883af28292c8ea088535046a08f410891fd226e1584a098b23193e2af41d78b7c964708f429a91372822504c2b08567169e504411e8535226e504ca0a8235042602e42b0856316e2278c28a90e317a211c4591875f0ec632925e8c561157a0ebc64d4b238a6a1f142b1856708e211948a38bd1164550562b08b7ca827159ca09853716aa129c4f454138ac6159c4f084a71699504629a8235047a08443de87b5209a1e4a921c5630ace490c5a6486d8dbe0cfc176886d07bd503e82485b70975503602080cca0070554801540b84be4d22a04c04100860332656ccad243631faa03c3d30ac21f943a585d88ed71f3c1d986370ed54a0636f9280a30f190c32485a0a2c71914326939ca1c7129c2548b78a097283427c8ae49d133a248b144b9822a12e2273c4e702d213a2812c6ff033230ee45388a312361ff44a4491d85aa1e9481246f9913224843e78655095647848ab86f90d011eb605590e2863f0c7c3d649178e92461a488c81522ed231e3fe91c5063617b2460cc3b06cd21d63f58f8a905319749b0481b84ba03e240bc7db0d01204612e80c90fb6156432a88c71182412c43a8829123a3bf416b80fb01f2455c3408041003e185c2d2863f1222245c45c8e811022206c8e691c500ce45dc0dc83248df318cc31b865504ba03243ed8559079e226c44988f9104e21ac9c2857301f603e477e82d70eb6007c04385cd11fe1be440b45ed8bda45940335405907e4e7a7c6c54903963e32a01c5b30d994cd62d8864e945f28bc99a4be980aa2fa20f7c53b03dd50060559000a7ff027431582bc9f1b098c7c653fd81c6006a7c9c4ab04ba3e4a273c4e7182a1ba417e51b5a36a106a9fdd12f08de25d29bcc7bf0f661cb2863c0b7020522d601c91588be322d497d45ef8be2160c2f74cf9804233e22ecc5d926f13a1e7408bd90fee0b4c743506f869a431c8aa4013802641ba877c01321dd42f600990bc970f004c5c3474d80261d320e7c013039d1a36009868c8bef004c2fb50638026418a9c5c01327154e36009938c843b004c10e4641802619029cec01327394dd60099374a027004c80953b580264ed2988c0132621223e009888ea617004c9854b9580262e525fdc01317f52fae0098beaa25b004c8965029802640a2761c0131d853c860098f20851f004c1475089802642227aec0131eb93bb60098eec9dab004c76a4161802605820afc01302bd) (ReplayFast.packedGroup 6 0x31a433f804d019a0a0413b82e718f2310c6388ba718a2169c5e99409183e0fcc62f88a1022a1a5c42888470fee184c6148083057914663de851918d11ef62f2841303520a7c3dad23b08891d762b2856317522f4c5d9469b84123e5a2bac1c1110511ae11e802b18c61e2c22783278d4a473a18fc5b9063d08f60588327047a47ec90d8c82847b08f4227c0b1188508f60d482a10f7a08f42278387064e15d491d875d004a1a6c634846b19d230fc5dd8cb707f2045413c808728123ebc60f457583520a7c3de823d089e0e1c193923b18d201340d4846b19d22f9c61f8bbb196e0fe48bc8c1f052633ec4508c271d02211c86e869306360bea235c1a90d4a1704235444f864e15d428c8c79179206a414f8ba726ca31a4026875d2462502462b808907ee009413b86a518be04543fd885521ba0c6c227446b85f60d6c87443278a321d741898327179e15d4616827908d515d601981a90f8a091c13f859305260b9c563446b8ac615940d491370aea2f4c28c875d06260c9c5e79179194a327c08a869707f231a42d3804d0f6a211c42788a10d362eb40109409183e002c64b808d08d6326a34dc29f03510c9e2b18565035244dc2ba8bd30a321d741898c9f022a1a5c1fc8c690b4e01340128327185a09e404387b5109a200ca04869a8f6b00ac63186170c3232942368c9a864f14643ae8313064e48ec64b4327835214643ae83132462326c044802518d2169c7ba83270d370a7c5d643278a3231a4a0488a30ffa22ac40988a10ac615940d491370aea2f4c28c875d0626327c08a83f918d2169c02687b5046a1fdc13b8c0f064e0fbc2f64575816231ec1898bf08a330a840d4c1a9188d113e17e80111e4d02c60588307125d02c6175827b03521ef41218235047a24bc09981130616113c6428385194e47ec14f8c9f175a1a7401082a118d24d9402680410a3202c40d5806710163a0486e82ed1435146614f8bad008201340158c6323f6327c1fc87271e8e102c8b481730b3a3294033880b108e3a1c616444f925e0c2c09981a9048e090c11a823d129632542278c6921f21a6c28c8297182514660d482a3175647ec64680410aea1464644457583520a8c5d5921d179a10bc2ba8c87001a322c1b680f32606324a227c1a90616325422785c1220a422a4a5c29f125e0a840158c63129646544979365247631a45d38c5118c201042d4935d1dc633e24a5c30b18f124be0d4940f17e62216150875c8d07003485a44bb93020cfc4c141a989760a5c11a84bb05462214121833d03521ed476687c106721a0a442c4bb0d1316dc82446838c22283a25dcc6909761d74188888526ca303c91d8cb7197622ac4098295067a1a0c3448bba910b1d741888c790eba0c0c18685c118d20a0419e88850dea24bc026827f247600bc63f8529175124be2e087c104860ce435288b3a5620bf2442c02b18c63c2436586a518f51a260108067026e5032341cc95180e05f45dd467f8cfe00a40118b9e8cff2fd40108bae8aeb15942b3851a8aaf2ebc5dc8ba3080a2e7228dc5d50855146626785191166456a28cc4cf10190c7e31087890c9d04460798a3c820f119461940b1975a05fc650402b805602c49b282810f82090c08881070e4e1704874833b063e3d1c2ba833d09e21acc34487c5048e15842b285630ace0d7c9a782e70fb24f3449a893711b2227496a8a7f14f629d453e8a5704be056c94085191961044605884bb022202047a5431f8d1215842b18a5915f614e457e4111822200ac058936505021f0412183390d12146c1a092e10eb90446058810718d2013418f85610aca321c2d481110a221bd462a411182e602c4634831f190e16a401591fb191a1d747b581e1243a2f32083c02b01620c7c33f8111020e1a0c015831f016219fc08881070486091c11a823d0d36155c040851a8aaf19fc1a78574820f091c12185610aca08d411e81b1145e32bc34d81071769044633f8575005602c49b2827718d2013418f86b30aae0cf414f8885195e2e645da83f3183e16a402080232266228445191b71d021ff412a91c523aa17ac0a986d901921f548d6870b022224d449787f7045621ac0458efc910b0a7c33f80b1048615842b28235097606ac51746838ac215940408a2e8cff02c43da87c10e660a7c05887b50f821ccc37a8c69009a0c7c34485610aca0d9428d875d027229fc53d84f5195e14a45da40b1854200ac34487b50ac208d42b18ecd269e02c43918575069a311a058c5630ac21a243da823505423b349a78611016118f62fe85a0816302c483f802a81630a8401580b1048e090c2b08565046a08f43608575069a1a6c8ae8a2e8aeb1a242b0925c8a371a24908448d827229fa1b8d0e3169d0c7e5fe802a820f31a49b28103a366307a015c7b50f7a14d4058878f0056159c238844d0c5a192c1238561046a158c0818b71169a2dcc4a5810713c1040e34487b50f7a14d4058878f0c9600ac226856708e2040c1238561046a14e45a78abd06e2438c18f4371848e158411a8bd701560c7e08389e2820718b41238561046a159c53f8a751502252c083899881631a240819236805718b434485350f7a1ed42b082350ac6159c08192370f26192c1c580b1005629fc53a8a81094a194ca05934f1d9a403488c8353143e49cc541402b8f7a1ed429a86890206))) (q (q (ReplayFast.packedGroup 6 0x38146ad830b1b4936d61e98248811b36246dc8d731b6e02346da4cb380aa059421544b1896232ca30cc4270035023630c808c8c7716b43af863a811b023424491c324e13c966978dc3059236c272dce5b22fe3c92799cff11deb45e47fa4eed9a7a0b2470b4eeb9bb20c2c6aa4ee39b1a34cc1638de69d9316a42d28de69d8736246e182c71a5d3af621c847c9d5b09544cd4ea98c3e216274ac3d7066d288e3c68a228137026c8084e8ba09206ba743c47f090a150c9174e7f87ae0cea72fcc051e152f961328be48b3f167c2608c3699f716c467747538fae1f345c8474f87121d3c3a94c93929a145a229c3d3089e114c64942418f8609042764c5198a21f02677c61b0c9d175e2eb872d0dce0a42674c75522f5338e30d875699c31fb44274ccb8c9a19141eb4785816e1e124a2c1391289331e22d8858996f1aec5a14bc984b233ba198c3311791240e3d793f685730ae415d800f120532d693e8a34996341242ca925489c7138c22548838fda220a657c263041d0cc6198832b054932b665a82fc8f0b222c00d47798ef21e12653d18d0462329a654d2410985329e94885990d5132961eb844e844b14141124ca1888a112c2819314993f1f8433f4c9b817e3f9a273ceb709cd325e1188239243d325630e8c938e9e1682421c8430dda1682646c59d057d322e50f8b2f09ea2cca644c97508da44ba643c999139e278c92689e895df10942f14a2195de28845a14c8593c214dc4f44c8384b2260a63fcc3302e11d4e3a985a098f73ffc1c48755098531e64ec84a513c531c691792dc8f0b1e1422748538416214a377c261041d0f5e37786eb0b410de61eb82b706f2057c1244c69839e14c238bc7170e42113a631c0bd0035318681582e298bf18842d04c578f1a0f1a4f9c44f0712176c379499f93e627ac962899e98a30de41244c478eee1e0c2274a2186922882621c261041930fe9ce872c987706540ce824898671114270844a985b111422584db0a2130a62db92a6984f17342b34c218b7a495a60ec0ab14d530663f08790982701fc8bc810498231f7c0f84b09847208c410842038f721ebc39641fb840607ec124428f98220ea41d38a84817703641eb80bb039243b42c2828f173a39e40af8b0898232ce41d98a6a8c5705fc9ae8f07115600244098cf880a7024c02990a48acf00a45f84557812618ac79693fb08c9014e049855703fa014c2b34c0fa6b61bfc5d9cbb3114530369ce851698131dec3ae4c078dfe30ec9ad4bf58b962fc25f9c75d0b412fc62d48ce097d316a46714be7808217346064bd7a3d21cc42dc939c97ab418c12448658246006a3b2c75f0eca376210fc1bb0e7a087a2dfc5bf10c92f4e4c3813913312f3e0e4820e968f073c2974b2d8e9a14aa584c12702e110065848b4708012bde596834515ed2f366df81e11a5d20568d1843d10292f262ed82fc8c4f189c2324bbb8e9a14c25dcc61507ee16ac34b8ead1d5122de24488b6976b074400d472f8e5e1b8417e4bb38ffa17ba5d7c57b0af208bc8a14bad846240525d5cc2107052ea68478ec927052e9e1ae86e70a1e184455b4ba3a30e451a5cfc2b703a240f41724b9d80a6013c1244b99894a2622591c6970971044601181109463169c73f49818c26253e0f98248929713ac7898169028d239e19f88e6925f1d2c1db8792910b026c12448838dce49da3d3c73f073e1e9a42ac26503920ed4106484f8dca140c3994017802e2fa22ecc0170bb11c5600b87148ff7005c9d7461b802e186a3e4c01723a11f1600b91b88df7005c37d47c1802e30223dec01727591ed600b93748123005c048475d802e4e8a354c0171cbd19fe00b93b28c27005c60c4191802e06422f6c0171821176e00b86a88b0b005c8834567802e3b0a2b2c0172111158e00b90528ac3005c79942df802e0b7a2abc017129d146600b85da8a2f005c776446b802e3a52229c0171d79048600b8120889f005c3e44249802e0922123c35f1e75090e9ff8fce847b1614229423586a2145a0d4c3ab1f71041e2e7885081a31c8c36440cd837646ba058d239158d013634b88468057166c36540178352005c14f8ba6802f159400b8c61035208f41c59137110a11ac01582430ac208d43e0856700b605fc0d58a2f143e28cc7dd918f01a1005e0d4829f174e08f40d48017054231a412385a9020e01342de827f002244dc91d829f0cfe03340589409183e22ac4518c4310261ff417c83b50bd9091e91d8c50820f06a42b0856506b60d642884017847a00ac63180cd041606a489b87c5048e15942b3923b020e3dcc2198435181e31a433f804d002e0b9c13f800d001e004421585990b360af422782fd05fe14641b494090aad005e083843318d201340d49137247610d433f85650ace3dcc60785910b2a3bac01d80170a320bf4227451988d60c6c142885718f231444548c1c820f06a414f81070b6e1ed2083c1a9054231c463485a5009a06a43e2923b0a32221412385630ace0a7c13f8293001e303c17382770f7a1d743fd884710a2184c30a82bd020d1fee4508cbb18a11ef62358c788ebb013405886970d6e32b4294875c8a330fcc1fa8ca8819b033411e81a90056318c3e2878d0b7a0f1c150829f247609fc817800d26523bac22240cd8a3206a489b888508d602c43e282470aca158c150829f2476) (ReplayFast.packedGroup 6 0x51c0b08123067528fe1e883d314cd273625284ab139928a62548b28930b261451484a9147d50ce4ee86bb13b550c624b8444919323bc464542f8ea61f443ed8b92a7fb037c9fe53d7809e128a9e5c7b327ad443e3d893ca932f12944cb47c5832609223bac7750f8a176433550c9801e443a4c9c993139d1ab686480750d5a408a1bfc24906fe451a58fcb1f0d762cdc5bf89e709fa2d4a9b7ca8114d6266427e8a74963f2ce45c08b5509fa27a21c6d36f16720e3458f542d966650ac1c6905f16311d5e3ab8b329d373a6c517542b96660e8c53f47fb8e961feaa14c47d092e280a746ce8d25f529de4ce899b095229da3e1c7b90f7e1f0c421486d96de21b45be5427a0523d0aa12ca7f0156278aa11c74d0a655076a0e834d067e2c02a10c0992051507e8868b68a83b2bb41a18b368bd701042e685ea8f5b09743d6541b811e30eaa0ccb8f17ee16824f5c9d1069a27aa3dec1650f79505e04b8c3aa82b2aac56583471529504e136936aa81f3b543c8540d802e092404b801aa81334c46e680f31a190f5e1eb8fe8a807057c7a14885812e2212757c0111d5d3d4e2428f5308fd31469488c50a803030405c815ea7f70654852c09121494fde51b834d143d4f9e26f9338a7bf2b9c1548b1ea3771d7c5f74e438d762cda71fd1bb12fd38f671f8e430ec638f27ffc7d31ffd4f365038aab068a2a528ddd1bb13514f265278991094e292a9e0cdd91bae1d7c6e953b384ba4f424ebcd2501e6356a4d0cd631a9e0b1c69249959342275c4ca53af8c2e33da9d6c9a9136e0d444bf4c85990a278a9b2c74b07794b1675393e717e13cde127898892fb0974129897c97df16b45f78eee8bd73cdc2f54f5388ae15522b1cf530ac63cb278ccf19258a4d929d1c0ab1a614e3609382fca6eb11a42214e5da14a006472e4f9984623e62659ccb308854d966de93df1ab93c6e78d8db8a6bb19dc2f7535987ae0ce2174c66901ca0ba29a0c5bd19dd4ce622785d90de54c8e1eb8334a637379c6e382c91a654c566f4930f9aae4b761858d9ea58b060c0c08d02948b18dc52249278752249a91bc44d246d4ace31b87cf03dd4ac62e685288dc31b8c37046058c0a4ab638e87130a2e1d74a0152a7875e2d5c3d28766a50319547d4482f815620ba370c6e1230d04ae0958386a28f049c17f43eda25e3adc1f64b61972a1272554cceb15511d5e1d28b7c8e431c843ae875694e716748a345f1899e17c2533ca7314ce2c324f8c9df130e13dc4f34743939e1d0c59949dd93e227744f684a916c1277625284ab13b949de2818c14a4e32cbc59b84f7143d498e31b90d4a4bb140c035524d894a3cfa3abc7570e2d490e19483750491338e671820ca46f06ec29148cb8842232a918c4a11ee5487e90f8dc0945726142558a2aa44719dc7095221a4da2cd2841c6771ac52e4610081f904912d961838d9a93e327c45c884a716c913966ad83131c09049e093908289bb139426e8440a43f19dc6e1521b8fd61f94364521189ea2b72907c5b90c361dbc32751fb8242051a6dace6f0d4a04ac0938db505f547be6a98dc50616366a84ad0951b11468e2dc91a2a3d31f8439651d18a86477a8dcc789277946ce1c59330a35f4b443ae5143950226642558a7ea10f12fc8434b99a28600a40138d24930b262c5cc898486af1fb43738356a317462c4d651a393f2193a577c78723511e763ce8aee994b0f5465251119c320c446b0412f8a223a7c0979110a337370c6dc86771b8146366b1830b1b591cae3dc87af0e55462e55e84ab157d3a4e36c81531d2546066e882c91a7145fe4d284ab152945ee290926922bb273c93689e2a28f16543274a79a6b24ce46e086ff1b89267653c899d094e2a1a8a1cd33004a355a775ceeb1b3944de70c8d61061636aa883cabd135a129c559435786ae4c6a029d18d00a5400e27a9002a18f0e9ca0045c78fae171a2adc2510ab51ed613087b4948f0e845234a55851e2952653c2d9194d2046255881081ab035486350f9a7164e3284ac02721291d4e3ea87529d63094c7584b9f81ba2e7a497c7e7125d3ede2548fb6a1c70dcc2ca8593261e0afa039c07b00e6006a28cc2810a313316127918a89a314ec26843fd87fa01aa51ec0231479171e1a785c68ab7156c8cd43cd879a3312355c1c90d5528ee1d48a3aa1bb09e49e04f69876a3da2836c3a720d91db63e6876c846b13dc11a50db94a62aba86ccdbd1aba0c447074945849a251286bc1b921ad42d65a287d116910cde0b08336a1530a4c73f50899e8214ca510c34f166d17262e48a20942b0d2c19f8a14a10704ac12450818fd21cb2835d06b031d41865be8b1907262cca55bc6e5156d19068418a0b06962aba306c60d0fc61a3c345865b0c81414e83a82a49087210c2274a5594aa4ab4558503d84ae23261d288c899c7072c671502b878e36c280ac75d20fd294e52983ab15a140463dd879495272a4c0c44ce384764c8c0e48ce294ab0e941d18a549fff488c3674ab995822ae455e4ffda1020f1a7f3d12f098e33a228cc0050a312ae62798ab89ecb44e43618f649fbb2c341cd8a6a93eb0e3c1d3835113e93f660699180995f02fc7ee8cae80271fa482280130b721cb27d7c44508964bf406b8fd89e9711142ec92fc95df1ef486c85a08ddb1bb457741d1813e418c0e883c29e8f)) (q (ReplayFast.packedGroup 6 0x744ce87f5265229cc29083590a0a06940d186f314e616f4785861d256e338c51f499d803a0f441a9835f131a472c30eca730b7a0a8432792b70c3a1112464d32914e60f441a986f32681136e00e91a924ae193c44484da8e871914421432d938e14441b3832d09dd17161af83ef162a144228ad43b163e145226dc01d0a420d9c9398c22893334946a0830b1a59109620f8b6087070dc41c182e791de0b9c5994407939a2cac2558a288707452c4ce8fa7135613f44f142e784ba320a00ec01d0fd23fbc307928326be4bcc650401d8c961b24307844508960a4c941827f001a31ec00e8011001e3c2c27886430c9619b431683830b8a0b9c282841f084a0d9c8c382f5077e39dc81b8cbf1cea441c3a18d8b287e23249ef42e7a3ee104c278866d067a3fec263851102e60d640cb82fd05f2166c21582e7090e43c465f86b11a0e2a6c26d84070b062284456919d13de075c3e484991ab23dac6f949ef878e321a358c9ef139d171632583530fe23adc17c8fef144a32248c144db95362fc468b80f31a790e0e307844508960a4c941827f001a31ec00e800f23ee240c822864b0cda287426d902f0a2205cc2e290bb07051716225851125fa171489b8bf126290e0e8788c23070639d4a1b44db884a136c3589186997f35ec6ee8ca7a0ae380228acdf91c2a14547044a9b9a1e03cc6994a9195222b0456187ab153527be4f189bf13be27bc7624a1d97f6136c7fd461d8c3a4f9c30d48e991d227da508ca1114392d966d88b651aa5324669d8dfe98f74e3c2808ffa9493051c8ac8a4898f34e748404be38a36110a5e4d3ef28812ea63088730963b289c51a84a9130d2bde5a989e709522dfa459c8b315ed2bc61a78bc8825b131c09640e381c641f2575c569285d2ad63e98c90953f0edc5784a7782d2421a312c239194d0b7631282dc83a300540e849f387a627ca198c7b10661296e2d493e88b3f1d3484440bb8b2a167a05ac0b50175293e1fa91b48027004c345421f8a76087a4c0c0311301134612884d087fb140c1fe412d825a31ea4e9d41d2895263691d8521838a26321b8c52106e231e24dac5b10c791f0e33487c313a526ae5138b4f17522d4a4cecb27166a3cfc5994997a09251124c7c2a1197d26362de904920ea112c150944491670d4457547c38846497a161c2c31b991e064da89ab136612a455a477588fa10b424e42c39a6e0b0c6c745fda7964ada210c99d14ee12ac4ce899714ed0dc62558370841b2b9458e8b8319822dfa0e2c20d1dfe48ec0e24299a0c6084a0e2c20d084245d40e2854d1de6191432693cb221e1f942a28551045e32943a587451daa0a3489282ff00323abc14c41c5a3ee45e40e285e388fa0cae30f90ca838b0834210917514e607142bb8a5506550716133854f1f1648c493282110f6203040e281c920c60bfc145833a884347dca22420da3ee083214cc5fd1406108422282990bc50e561d68a47072a296a376c61f2669083691d820c82570bf409582fa841b293ca22820d0eea19349e587e70f263b542fe851105261bb23bac20d0b7a3c2c8fa420d8a2211e42368a4f288a0d4c1e884f1041a22cc322864d0f021f0c27283ef04623f3483a8293054211143ba82d3031a450c09c8d571a4a340c6b08d4d01e62f8a459c353041a11e429a833d14e622cc83a82a1088a107c4ee943322f64f246b4898c841b11e423683d10aa60834132885514e63f349c68d6713ba276ca19917b136a45fc3d589a7131e2a7a8bdc3af1bb122ce6b385bd1165293e5279445067a13c48bc8a51842a078c8a1899114fe48ac5354a4fa88a14d4288833d09e2139483a82a1088a107c8bd432b87aa3bac19593409493047c27749919492293c528877d132140962d390249e9b18847a69036a68726b45598aa7157e4d0c27e53a5a1764a4424f497d84b225f22a2c7e50a8a4e9216ec2dd2521513e1ac936a80eb495403a81630f91511e3808a30957701e455d529b8f621f0a64ac25d25350e1e64a8386a88b511ca22544d94b22a0c1a38a6a8c2700dc309544b9b6237141848d9aa8930a3419c5447a88e35941868dd8a88f0c3c1888d54a88b36c46e283131aa5392e24e849f0f66392aa11c2450f8e2162332c4210cca1272939c3d50656186a695cd2b1a71321e52a9409190d34ae0bf8cfc9a0f341c69580f31b1d34ee68a80f31a7517c62f88dfa98ab16a462a525fa7fa128a663c13924e6497a0e7c1cf2845274e00d93fd198d27364e689d2a88708c434854398fca3eb28e5c3e70fe9419624b847c895f12bc0344ee99dd2343a725c2310afd387e170906505c535a61d89408962b08bc27749ed992a50e417a8388938f271c28849cd939a27424e3d1cb06cd263e25584a7162926364c6875313da094c95a8571138e510c4c7499f9ee20b824c6c99f131927b64f689889acf359c6b48e4b0616387aa21d10311e927b64f6899b259a270a173cedf05cd48c62a78214a35f48c42224e27a35e1b2a6b5cb0d072e29aa6b3cd6b1ace0c4c7134d6b860e0c246b5544186b20d6c46052b19bba380468892b11af523064608510a87f37546868dc7256235d2272c4e51b99202640491c4a87b340c684830b1a3528fe51f8c48841b08e4118820ca8772d344f08b3109fa2dcaa1cc23706ea0ceaa1bcd751a1a44cc6e35435a192) (ReplayFast.packedGroup 6 0xd3433b8708894728a4251465f8cbe4ada306c3610c191cb612b84f70dae0d4463646e180fe018a343c72d0dc21a1a525c60f271d128e280841f2726510c2514a3f867a23ea514c41f11cb1ecc3df850111c91d3622b847d21621994207874c944b2f8c2254a1d87a2447c364806293e747ac0a242f985f20bec00c8c8c8567185c15949efa58e4e524e6c01921e11f263d9901087db0ed41f641299e723d0409481ac80a70b6402946f182be1f2204bc13f027a006c8319416802b065409f813d04c21f2400a80970f6a1bc24e3c1730b462f2c0d08d1a8f930afc15e8f710f9127064e0866921fe4c024e0c4a10c424a4442c49b5a47608ca464c4730bf923068c893d705211fee68b817f1ac11de62a987968e87019479a91c08d4f02fc35340639fe202fc03186a780fa0512314c6290579186635d8b7a80c70a8403145c582c20d9a273c7e10f221fec60c44e5a80e0e421f3c5910b2a32b21cac4e716920ecc53843918a0210aa0b8c7830eee1d0a02ac05502e10e3e33b8be680c704148bc806286ef0e441bb8a5d071e29a21bbc39b074e2c2a095ca471ad5018e031810500660a4c03e837704de44641a98eff07de1ebc3d98ff3210a4b0c084912d247609fc2c98595025604c430c898e86ef018c1499085072a1e5c353923b06ed0e56031810505260e5491d80bf06ef29541bb439580c6041401982930f223fcc91d827f0b262b1c80d90851e621e4405f8f3308de4fc41bb8a61148e0e545318aa5094a13921bbc0e90b89018e961908506ee018c0828f0b0b26170c0198e6104de3b4c0848c51178244b405f83e68c334c5c28843e781220f1423d84651fce12fc897437780c604148cf8ed31e163ccc842826f25862f049828033021244b4105859318a20f9c1a9911908de16442e1807d131e0f1430c83c50ef204c41bb850113e51de6280812c8c33155428884bf12e9018e03181050b8600cc149908525861de430c898e8ef309bc1f380911782189c23d4619a87201f405f80b7077a1d2c9c486190889018e08285c3131e4b0c84281051e16168c2e18033052601f4799854d016e018c13791191da62f042889305088a137c3bc4063841602841de84f10a6a0e2c19e807d1e6603a422286190dea4ac4898806314fe3f5c535406380c619dc6b08d1711923792031c0631ac634640ba8eaa8c330d9c28888c105e618623b1c7630eca386a4d5ce130ec238521c2c3850f721cac90c499d803e009468149918b9a0a12464c13910fd189e48b86270f1d20ee81481ac8f8b07d43e247918f661eec3c842c184720b048d0481fa1f61cc22cbc6170b2d09a618783011c4901f603e82688f831e248d44751971a3a7a134c2690ea21f04084868917591f061508751820a09a491d8f0b0b224ba47d7472985f20bec00891fc8e372ccc59384a516691bce7fe83808de306540908c3b176a1f02358c78f26ca1e5a1c8caa514960e4454c402b8b2200aa34fc7492481187655e9115154d13be94d84ee8bb72e142ed8e530b5639422edc5a50b4e39522e2cd0d1aea01046e38d0d25d637522cbc5ab177914ae29c8b5a80c7379c6c180631a3114863dc87af241d14561de8f590789139e52983a9074e2a2226dd12f1e5a0afc3a8852a82574e34948812a893320dc46b8fe3251648a21c1c6d913810cb61268f368653374c70a83091b510b0e7228e530612388a122cc1509cd08ce14f801d848a0b0c30884450826112c38d850306b60d848ba801d0b7a0a4c8fb8f0b04fe003400783290f1a08cc623906519410ca639384f1067a1ac4a0484e51cea0dc48c590bb075a43c482f9142848b0b0c308844b0e521c6c2818445003a4ca42de827f0c9e4adc677800d0c3e09148b942c3931e0ca400e91a90ef62bbc2dc82c3224e1b2c87491750d3e0a4c5e442c3865200748d4876f0ef616e416185050d9643a42ce869f0d460e0c1b3832d103e20ec6524383803a0ca42dc82c30d961a8c34f859d21d246a43bd878907a230241f785c50b2e08c441d829324ce09fa161c4f10c3a14440d1899d0866007419491a90b721b2c2cd90e90f122bbc19e82931e1609fc10a81e3001a264497e90bb1e9a450c1614329931e0e0c00e85010a16263424c9175065215443f287770f1a0ef42bf822f09b611141ea85d90b7a3c2c13f847d001a191421584971949136e14d864519964aac4da432987060074280850b131a12641e38f8b0f5e0efc0e482670a9e4ca45399175071618b419484330c124cd492b861f1df62e3c5b084c70a290ca61df83c703920f542228017085643f426d90f117560ca464b858489b70a1c85d4499a24e1fcc3c688c88707263c1508383034614141ac85210de613c419e844508261ac426d878d088a1ddc3c185bd1e1609fc119800d0bb2191423e8f4b0b42125c2ed84991e8e03cca1e43838a421bcc26d836707aa14443788c47070610cc14d89c717d50e0e00e85210de614441c584f10c5a0cf4222841f0705148637984f1003a148428281a30542136c00e852106b21114209864d02e60cf41498f0b14a214d42a994370d6250ac27284ab24411bce26d801d06a60d7c77c861d1f2e1bcc4cec2a108891bce77c841f031a0dc46638d5a8c3b0d7c28844db931e267437983bf07a600743fa84db06b2187226dc99d003a1fd42de84da8de7))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb34502927b152500d62a68c13066a0cbc01a923b08f900d62a890f7012600d454b84a109ca1112197c54d0aa20cd4609843904660cbc96f8ebc865f19348be87e50a9a10e4197874b0bda317c779822f045a449c7c784330a12154431093ff013a11c487a93f906c711443578e95028a2a6219accf118410cce23c8ff0865f3ddc9a643299cce168414682fc858749fc7824269814a1fda11ec64d1daa210a106cd1701e63802103ca4d158614f455e41f38cba1fa49f582330c92190c234847708e64e743ba866528461d348c784530e4105862dc864e8283001c8db40e78112007c07980e721cd047e0798cc281cf22b43fc8043091208f420d405580623abc11d84d70281014e7b9833480974f043b189aa8077101c4ee83a90f0100568bc923b00764b7c10390490b262b1c029804b217608ec8268689053e015400a803122b2155c23d405583fa08140f9896f012608ec01880550246047c5a49203070901567b886f1003642f488e801727ca2a92025c03b2092164c563805325be08144b78689209a012c02a8bdd0e62048c19987b711b6274a02ad0490b2600ec96f804b158e014c0fe8207012645e411d803122b2136c02a812101ca31c4602405580764b7c04990490b262b1c02981fd03e61a2411d85650549012e0fe81f3012608ec0188b49002a1ab201dd0490b2a1a248bc923b209a08ec018804b1cba081c0f9820503fa1e5c02a816120a20cbc194837f01ce2d241af819518760d8c7b48f0511b60244a1393fd24aa1ec4809803b09d22a441b883ef041a09a435d89c684d30b0c380826889d339740fe823b040a0584073835f00aa065404883290062236c3d8901316923da47828363065e41448269179040e1e5c025861307df2e34548437f853e3ca2073c0551cba08140b0832f03fa2b2477f83ef0f6208ec01890c923f6469c28880e7083e2922197ce1f06530a4c794416180aa41348bc8e5d040e08143cb90490b461a2491d803102c20a4c0d191590652048c984838d0f8d0ca602a816103462f720b0c16100aa39740fe81f3209208ec6028b9d0652506c8144329a09a45e434490490b2a3974103820502c2301419784e924aa08ec0f981fd173a075c2c9859100624564510820318020dfc00d811f167e0a447d08465065239d46eb876511a10dfe05c8e5c865f08ec0f981fd173a081401893090702408c432832f011e0dfa274d2552895058672e80b922f21a2402a823b0d1600c40d08e5d03e607f42b08295053e0814826856510ca0ccc984944b142e39d42f940559cba07f410281f300961a24826823b0062015414f82950ac23ca43988dbd017229442b288650666283a02ad04d1cba08140fe804b0d1200c405c80550e6236f49888f291441015672e80b903fa07cc344923b047601548148017088d01561498e5d209a45e410382050f2e012c344803100aa05844a5810b09d1252e8ac90490b461a2491d904d1cea1f1a274d05106a6387c5488b8d075e3742025c03100963abc0a4404b89e21a248bc904d040e08143cb8be700aa05845ff804a82c348ec37a873105260a7c1b0838d287d012e05c8689247600c402584e880ab081401892132611012e27881611cf2047c0258055088d13a605c9179040e13c48248593247600c48ac8a2f09d2252c20f87b91802119423d4be7817207f42788689247608ec814940114a22604028844697c735d4686804117c5231e45088ab11463a0440988c697c734346eb8dc7179316b45e54bbd840e1e5a55dcdb11b3a0c146ec451b9f42020497a8f730a360a923e3cdd51bae37646c58dc71b9e35d40cc85cd009a2282180d44b06020c3c6d7474f86ce0a4ca1a47418f621ee43df8b1e847708ec05092791736413463a8c410612312211dc0a124f22e6c8b3823b07a208147fe46139c7a38d4717875f1c650bc63a082f121310f4e1e9822d0472072430943d7851a0f5a0afc037245a1704909851f02be43a2366c76120491aae1518d0b0b6e16bc14b8d73008246dc7858f1a8d0b1f1c3d987bf0d0a33ea1bcc7ef1efd0a761308c4322162aec78841ad8a1e4ee45e4415f97922ef4130850f0e4a06b40d7907b053a08fc2d981c907a636d487689f9189e1aac366874f255a10dc11f860b00f2057c1bc809d274a4b425e4c50f177a0d943989253035d2f064f18fbb139d2ef61b2850f27724282356c56526210e060e486ad07011cbe738872e85bb127416e849e976b0c446b14bab85d63dba5c6cae716fa2e045f089e8970b194c252940a91b31cfc3e88537274e3fb21a3c7dd07920d1c36c914d27e5217602080e92605135e0ce885c82372364115811b09ad2d6e37391e8969301f409e8eae90bb01f49fd481992fe0d044d2438f81e60e3a059c08710ba206442d91cd01660e7c66f4b2b8c2e18546cc42699c9209a471b4b1f889e1c548214b159f7a3bf2510d3f7212e2882585c7e10bf6181ca0748ef91de0f8a577c7b125c5087610e8602805700ac2e08bf2953725bc54d4aa5a6160d9a534c78f271629a254dc09b041d2a6650791ee9513370c69790951b6529a6101878e91a336746e58dcf11a2374a52ec72721d124668bb891919bd07960f2938294a7088c07681ec81fb093c05580fc94a301bc8144a29878a2f941df43f99d6e44bc869404d87f201323b6c6bb0eda) (ReplayFast.packedGroup 6 0x4322018c0050062005403e80d7028e05140fe812085af43d49ff82dc838b08cc03f80630b724a92031c00500c5056600281c4822f075c1a5813920d64f72022d2972042045c022936322564da40ac8a83150229ac54287cd0952096c53a93671f1e4e1c5c585350f6229ec53e86d705ae0f8c625944c85af2a1439e8a6b0792000c44988ff0ce229548184159822e44ac0ac8b3917021f742548b5526ce2e2c29a8b77037641b45614159822e093c9b1815905ae2dfc59a87cd07560f7c66491a485af045c0ac8c3105ae4acc55342d782b2045c16b84a9068e2e2c6188b3082b3045c0229363112e2254498892902b20b5c3e784a9068e2e2c5988b7526ce4e1c29a85c2868f0d1c5a642d7868e2dca0acc8951252226c448884511264d8c03e800303761cf429d8527265e4e7c22684a115ee1f340ac8977166a2d441e483ab252a122c86a88ff0daa2ee20acc4b30a76093c254896d164e142c7c783ab26a61ec4139902d14a6009408a8f130ab608ec0ac8b4a822f4d8c895936900fa26644f389e9068e27848108995022e01f44f48999132a0b5a1a3c54326cd0b5e03e89cf04a24d8c4998cc91389045e29d873d0a490116895936900fa045c4cc89e913ca254c4dd857f0caa034c8109367139e265429a854304a230c44f0889b1126156c139902d108a21ac31b935305aa0b5c012810f008a205208bd36322564da4001902126ce14d42a1811715062a045358a57150a29f432a873d068e332452c411782ba000c08b8b3917022b9c5bb84a90e8229547e4474196aa128c5b781bb0192093c44d822b02b6332458141179f1e1f2c9b1811716e62cc45ba84a918622d3444b8895094624c449485c396ce1b5c3b6411782ba4d8c39e811716fe2cd41d58c310a4b3cac44a415d87920f3c56b411789521cf41278f8f0f964d8c001811715ca2b6c56b84a3075630c48168add112619c499b411794aa03240dd824f022e2d4c4bd8b3709463f24139902d198a156c5b6889b014e043c0ac88910476149a08bc73d0376093c0b9893d0caa032439e886b11c6201c47f8efd1276149c29286d70db246740228117117605722bfd12b00fa27644f48b8b13c21cf42bf84a313bd15fe03e89e5137619541e7912b13d24d8c4f387cd26d2266400186d711fe224c8108c31139d145690d857e87d300e4018848487a32fac9bc40ff800a03fc90e8063000a4874019912d01b208c411c90770b863c2c1e885910a2a1aa206bc3e9209a035a1f4d04d000a03fc03140d7800a08c4019912d0246035c07f80db01b208e491d8f0b0d120fa41e8430186022aea1f4c5910d523a7c7c243d581b200cc89683d505260a5c1f487410b86145607f844501b63dcc74f82f3017e14523a1c86305951d06002823104721aa42c88f0a87d30f5414b80ff07d2373468682931b62375c6ea8e65247648746e38dd900463bbc3808bb287d308c41ea829307d2036405887430e811d365da8e1a8e8700141498033225a036c06c823f046208e403e8f33243a3c2c14b8591260a1aa45108b3f0406327c179838c8e83370c1628d888d57011c52743f78d5636ca1eac0331e4e0f4607f9077000a1b84152423b87ee02243ff4103916628445164035806a46fc4744005a4761d0c622800517362f1c620823b0e9900163a080050e86311462683d102062e921e8cc4d004e1d040028743188a17341ea83d10102283c37a8cce8e9b0c0c5f64743853e00143a085cd189a16a41ea83d1174a0104294916517951d063a08bed18ca1d0c63e8c7506220a84622474398822fb4150830318891d063448c648e431f7496a46f18a061122357d3fd093d039e0738df68c7b010467c86ff0c791ab601b81a30e4e27cc3a0874e8c7b3cd451846299a7e03cc701461386123592300c4f3122917d62668b228bb338140798d408acb0094010802919fd158e2d585af1c8d0fd60218742820f0fd4083443d9aaa0b146a742b1894a423a0eec65505ad039e02180e683b3021c2d6811107e6185c0ee81d9003e48d467b892d147a1f3c45080eb11720ac432a8681124a08ac087803f087902ee2ce80ba8ac3183c5eb40b584c602d2274c23b1301135e11d84d689cb008c74844db80fe112a23bc07f0be9114e3148ff6857b1f9415e4451876e2002196c2530659035603f80d4883700c406181fd0476253a1f7c25f0ad227ec03e8c94870b16544f641d1801e07421bfc5a525890cc63df833086ef50b43ab424184821e721b1c23b21490cd632e8f330fd207cc3ae8c3e865f19747b38505251e107c2649393048211643de929b230e180489d431f9d1a493a15ec74921d5071644282bc828700e473e409d8c1218f201ac24d049e09444c1401d8fca0cd48be8c130a123e3c00e87b9241e1ddc0e2401d9de6092c2a691270fca3e3c19a85090aa2304c310862d003a0aec7bb8f2d24de12840a18035063e02740f1936e813b4d0c4c98a6514c60ddc7ee84a90ca627d47be4035877a1e4a00ecef3045e153489387e51f1e0cd4284832f0c9a15448be8c130c4200d4234801d088a176462f83630c9a45f43f2832f006a11a422285d918260074238809d1de608b4125854d224e3e3c19a85010a1215442788621054e18b43cf9429194a158c1c58145141e0dfc9ee89cf17422a9c60e8d2686ff225c44a883710c6)) (q (ReplayFast.packedGroup 6 0x3bcc9b38ae70c6e199a158d04b0ef90a6e572923b19e213c4280849915b908d657180db15ae018c4dd93f3112e24c457287d5240e4e6456d84a315b9042603189bb15c6036c56b93f3113623e408485351dca44ac570410980c626ec57180db15ae481c56d93f31132248444b893104b62b943ea8f5115c212ac40b8cf50f522b7438484c90d662c4a074c34d15c9036e5718ae501b628341a78a0d01d22b8403189bb09562b845068ae501b303646dc40e995ca1fcc1f8835315a6042c7ea8f8b09e22b9c9668a5681b740845718ae100c626ec572835f04d6020497a8add09e64e1447b892111e624a4255900d0fce2b9c94692a7151503661a9911315a503361d483a715ce154452b40bd891a28ca05bc3d5021101b600d84bf168d018e031807f243a0412031cff1019a036c03f890500fa051403e806d1dce018c4828235050e03a414480a107b227ec06c8f3305620b8414d83db1b62354c68580bd016e2254010801b10c60ef46d891b106e60bdc17283c71e421d64304840f05a237046d9867706fd0b860318fa1216e0dcc6aa8db106223762158c07d00da3b9c0318905046a0a1c09391ee81d303a46dc429b87b2285450b84a5144e0d1457a42359da2018c05083d900fa27ec06c8f3321760b8448482a727b6283c1ed8db9112a1d0c8d8412786960cfc50940e987b2283c50a8ba909e24452036c38b00da03a405a406d87b239d40d9838b173e01b405ac3a1074a2b0a036c26301b202d48768cd9024e01b20d9c3a307422932074cff318261e4206dca8b01b60a6c0668f3315c61f7403e8a0d04ae06cc0748fc715c2225449491df23a2406c29a8adf24c62b9a0d9c3a1019903a603e8a0d019a0d2c03f80cd1e662b8c3ee807d141a095c1f18897106e03a456e815509ea1c7c93681330a6a32bc4918a5681d303347998ae30fba01f4506825707c62264490889b118a23e403f85030de2136c23b8413084e104456d8653094a12545ab893f091e03145738535089a326c87c8c6914ae3e5456f40db853603347998ae30fba01f4506825715ca0d4403f85c30bd2179c54583e3113623e40748ae1209608d41588add15b6036c0d9841f2666295c9e28ade81d303347998ae30fba01f4506825706a20f8c44b896512ce03a4138901b15ce18dc1d486671f5a15ec3d984f10a022b742ae84990b1e10b43298b0515b5199e29a8543205a2b7a2c7c25706a20f8c44b88d7106e224c1e484f70dae1cb40aa8fe3245223fc35a8bb700861cec2c745c380fa28340668ae506a23ccc57187dd04ae0f8c44b89312732199c57088652036194c2e18ae68ccf2b9403e8a0d019a3ccc57187dd06a2095c1f1889712624e6456e889b11f201fc82582b110ce4c9c56d8ad30d66036c7e6841f00c6115c3a845c39e662b8c0668a8b0c6e249a14dc6670536184480d8ae1019a01f4506834b1e662b8c57285c309f2295c54583a125b236c411a8dbd15a60ee456e843316210a6e066807d00fe0f6414d80630e4a41e42d990e906ce4b0c73f466780fe199c5e880628ccf184403e8a0d019a2b9c1a586c9251a3712066c66700fa287c38d8ae5069e3ccc57180cd00fe22149db87bd07e23d6457086c915ce129435d8e3a8f7b3ccc50e857f0fce17043de471ba23e0332333d00b0199075688b8b7e819b2b5c0668aa701b2326c03e8a2114d605145d083ad1aaa0f1c1de901b00fa287c5358f33166a2cdc3ea92ed1666478c9a781d518561c6c6ad40cd81b23ccc59a807d143e2a9c4828a6b028a2e841d68d55078e0ef43a5901b1666033438d8669270e327c6458af315da4d3c1a0930c819b3ccc59a8b330fb61d2c3f083ad00fa287c0668b310cce113c64f86e515da322c80246678fc2199c33190ef1826245a45dc39721ad22ce31b8fa4910b2b5c9db8ada8e43077476e872090cb21942518ee715b521967738adc908704e40dd80ab25ed2056741836f037229f2400c8bd19bd09465268251049e26a20bbc17702fa4f4a3ffc1451aa91f3e09c8d54847b3f543644005800a08f219ac00506691ab600286ac8f9700148fd402b800a00aa3e3c005163d05c6002817089cf001427347c5800a490a04bc005012d1ef60028e268f6f00143e2479f800a324a3cec005202907ee00281fa8eeb0014a06476d800a4ce2302c0050c091d960029146824f00140934763800a33ba290c0050a411d760028b908e9f00146234331800a0cc23a0c00518751c5e00287168e3b00146064715800a2e7200bc005002d1c4e00287148c37001430d46fb800a1bea048c00501211b86002875c8d5300143544191800a064236ac0051e39145e002851688d70014235444f800a113a124c005049119c625591148a5706ec295458d96e62e0459a82731501162e2c58cab0b1a2dda309cd1902fa358a2f6c3070c25093612692248b871f6427c818a8aff0014370455b800a09845ea41a98a7a06a20c5c1391246062c110805b12a24bda19bc1550fbe13d449142f380220bcc19b4519800a17b428c82a48a4f2884803941c8a4b37a41898dc68917176c6e08d731b8a36cc6978d9b1b86362413b85cd07e6009c75386990c2e3e221efc9e721822dfa1a3c505098d0b7618d8eb681c3161407041fd8d46102a0a3c1a322b1048600285b10e3a1c4c2fd861b21de33ba06bc337200e) (ReplayFast.packedGroup 6 0x6a4305865d0c861924325833503e62e8c6278686814b01ac570800300162b5c06d8a0d015213c42818add02aa033458780a5250d03362788003019a2b2452b40cd8a6a036c5068add02aa018c4dd853d0a722b9c56f874908be2a2c22980ab1fce2b541cd8faa815301ac570800300162b5c3f680db141a02a40668a57027218448018add06c2213a066c00300162b5c3f685df019a14d40058ad704ca01ac57083b507762b54573853715be002c56b80031d9e2b4c1fc90c4819b01ac57080a900162b5c03189bb01b6283412a80030ae623cc49480cd07160ed41dd8a8b15aa2b9c74c873f228a2b8c3b4862d0c161acc89c40cd8006002c9c08ad68153000c3ed87d115c62b9c32580cc814b2b24001406b80162b5c38880028017000c00580631376036c506825501d20f6c44d806b0a6a4df2035c0db141a01ac52b80030a122114256854326f62b7a035c8750005002e06d8a0d00c626ec57087df04aa03a41ed88991242226c41380031516002c316806b15ba02a47dd8535014a2b6c06590691d722e1486380a100b62b8c52b85bd0832183c32183fd186605a490a8bf8814b02a400186e500c626ec676841f047e30e457180a526e62b9c32887e121f2113a054c00300c626ec25584a715c62b6c32e901880d7036c506806313761f7c12a80e907b6226c47c800309ea19c49698ae310522b6a005c0db141a018c4dd825501d20f6c44d88f90352465c90880631376036c506825501d20f6c44d88f90352465c0f785351516226449088c5104e224c00186e5001601ac9f58ae3014a2b9c3f0874b0f1e4ed422740a580062d5c328901880d7000c28181a90a6a1f7c2ac83c900c626ec06d8a0d04aa2b6c06590691d72431c050817914ae201c052815d00d62b7c209851d17b5029603189bb03521f7c56d80cb218e295c06d822f047e2fe41f487ca8017018c4dd80db141a095407483db113623e40d4919703de14d45458559118a209c422889710f6224c1e483d912ca259c56a811b03ae08d456d80cb20d23ae405080a5015201740bc8807037a070c0058adf11da057429f89551cd908d600185030dca2a2c03189bb01b6283412a80e907b6225c4408965090e4d449f58ecb083e2b4c571814d048a0bb46d683230642368431a86310dba1b6c35541a98006018c4dd84ab035107be03189bb01d2000c49f8c810353129c57193eb15b505765c7800300c626ec2818bf700d633b41fd841315b6120c2268bda82372b541ec80db141a000c03189bb14ae051419b8139105a22ec56e8d5515be14d437283c10e921f849c4844f0d661b0436193b5062e3d7456d8ad315c62904209927681d30e8454540db835a000a066c60b26fe3d92001c0631376036c001825504ba283494b8ae08007000c56b80db019a452450640cd80062b5c06d8063019a2b8489388fb1fea03662398232819b036c0018ad70fe2018c4dd80cd01b205cc2b4851115ba055457280e9211e3dec67a88f500b6179446b92290213104c22440d981b6000c56b87f101d22b9403189bb250a2b847f78adb094e0362066c4a71fde2b6a001c0631376033406580030235033603189bb04b62b943ec80e901b6042457083e3112e24c446b8837252e28343368adb09462b7427b872d24524e647f185a72756474a001c00302ba18b40848ae100c6036c54580cd1376096c57287d901d20f8c44a88631126225c3079297141a0f2406590330536295c57380ab0cce07bc16793c315be0a9c2808fe715ba2b540aa92c882bb018c06d810915c22a2c4dd825b15ca1f6407483e3112e235c3079297141a180c819829b14ae2b9c055827315be150c81c93c3045a140429792bb15b9046e03180db02122b8454587ef15ca1f644dd811b218e13c498e8a568237018c4dd825b15ca1f6407480db02122b841f1889b118a209c44b8931252e28341e4866d12ca0574328865d15b6157c0658fc501f2125402f805d0826239456e86d702aa1cb49cc811b082a169c669415d81b604245258ae082130424825815d01b6183c084904b141a03a457280631376129c56d865d208e07949368ae715ba14dc20f8adf08ae4822084cae50fb203a406d80631376183c084823514ae06a457387e30c962a2c77090c701962b6a11ac1090102036c3078ae501d2057427884f315ba3b1449f889b118a3d9c06d806313760cbc225844915b6103c20980cb2832125456f86510a6e411c573415d81d2132a084c0db0c1e2b9403189bb094e2b6c32e832f208e2b748d58ae681d304240748a0c82130d3c57240e981b603a48a48ad681b72b9406d8ad7069a05745718109141a018c4dd80db15ae0ac457082350bca2a2c9f988951252225c12d829b15ce4a3451d415d8212283403189bb15c6036c56b82b115c208d42f293f31126225c12d815d15ca1f5400184a90ce62b6c14d84a317162b9c56e8c5915bd0426545806301b62b5c57189bb05a22b842558ae301b62b5c0318a8b05a22b8457289bb0efa13cc56e84f127e622644908109267619f456d85e5083e0204224410995c6036c56b806315160b445708ae513761df42798add09e24fcc44d88f9112e21ec3ea862d0c6e2b9c08486ff05ee0e8417042f780c626ec116826114ae431c7ca80cb15be30ac56d42e1810217fc89e42d180c626ec12d826d019a))) (q (q (ReplayFast.packedGroup 6 0xf1c7c0898c857708cc239912726ce4df41eb823308e64df489383e326ce11a42dd860f2786190c3f79039271e10ec21685010d1a08b432d8bbb070e0aec4e684c525de1b245fd4387878e0e1c5338dcd1baa37246c58dcb071234321f1c23308e64d9c2dd865f14960f5a1edcc9113590f5e8d483d5878e26321e6cc9d15790b2e1d5920081eb02ac16580f510d10f068e191d287731dec22742658b2216641eb40a984ca02a21c4c40309124fb445841c9828a3592009c33d17ca035c1dc801303910a3670d87011c2d014e74f842b0bba014a0e4c33d077e0e346ec83111aaa32c4180401380260cf4307868b1206414c1469045204e0724324918705ea44041c4401380260cf45f28a0e8777129c08143b98026035c3644013867a183c3f48ff5002616742ca8c3f0dc24f8c91d9073220a00346504013867a183c009439b83720aa448e435792760a041ab433b89e64e1219bc26b02c61bf20a4c037239e035c0a4432f8d8a1a8c92540fd81fa2692192c1bb03dd0c8e7c1855486430a243da4317832a067404884d70836013c81442ff88ba2cb217bc13907463552171cf0b1cb50b863c5878909090b463c482d085bf137c3b642d1a47648748af42b788b22d82158c9fd069a27da14ec1e11ab50a6e4ed834d080d0a462788e9a82cf39ec9c240d781ae059c3c38789209a47ca13ec1930f6905de62d817683b3316c0ec427398b60f32115cc5b0649080662d915283ff316c42541f998b620c20f7cc5b045506f662d88068353316c424419198b623fa0b4c77f0ee6113a0b3c0d7243a09ca08dc46b0f39037665d8021038d035e2a980d701ba05a477c811b02ce1e5c11a83b90e5247bc507806f141e3c2c10081f90b221aa40408c0482cf037406b8191023605a477c81670f061ddc8bc907320ea1ca4037800d0a3247bc14893db141d059e06b91f28237035c06e811b2476059c0c8d05f077243dc10a416781ae046c2de80dd02d23be48bc907320ea01bc10a8bf9001a00443c1819105fe16749ac82970bae28840b34191967e28848f7416782d201bc2a881d71b6637146978d5323de342c2d793f51d1e18ac4508dbb1b7a23342fa85108237035c06e81691df21e5c589823524760ee415c811b1e1641dc2ca81671b6636246df8dc51aa6370c6e08617005246ec33b8db882cf059c8038a2082cf0bfc0b38a2126323d0a08dc1d700de288454440d781ba05a477c91f70f2e2c4c11a811b077248ec824827d0572165492a80d7209216442db81ff03ea1aa46028081141e122a06ec1bd0352154c0b48191129a07bc06e82e283df05a40d48553037a06443cb8f2d03de01bc13092391535083e040940283df081491d8482837b06a413085530392417c1dc82b7053608446519028832306f40f781bd035209842a981690f7e1ecc3dd93cb041e08140fa813d027e267c7b8828905be06443a0851b26ea223a107c553035205a48bc806f84c2083c5fc823900de3d3a0f7c1a902d2318406ec2e5051208fc06e8081284d06f60d482610aa618847bb8f2f013647dc10741a98aa605a40d487b3129a198c9e5829b037a426c95191f7153506f60b481a9037a18449bc41bd82d206a477c8a0f0aa61ecc14d894d23ee07ba0d4c553037a06a414e85f71d690a760de864b03510a6e3a58588837b154c0b4909d050e2c4c88783b918c106a62a98169037a06a411ac7e114d106a60de81a9046a0814139c553048b48ec24242359df2283c0d483b902d207be6e28d5306161ca46cd41bd835205a477c8551037a283c32681710a2228bc6de41bd8352458c3a741a982d2154c81a8797221e263430891e882d348ec14982a1053e06a40b48ef90aa21d640de85530ef22c4c4a683b908f6121404a80331e1607bc2c9823506ce0cec747854b09c6119211ac2a1053e0d643948f4726ae50f489b931503e719dc011837e83df02e4a0085c4838f01042e688c6837b40d44da41a9a06a26d40d486070bf61c642a9879e835348ec3f081a906b61bd40b48759053e0a4c394943d262a44dc62a80230b0e17343238d8483531d2c949416982d2154c08d9279090905e609f855a82d349e481a823282bb058c2ad411b840a2ef207ec7d712fe13e412c815306921b6407e811b11ea245429a815d13723be45268139031246b441986b310fa24bc8f3924682bb245429a831b1d6214dc52689b107da1eac4d3411b8fae13e412c910281fb26a43eb84f904b2440c44b938281d3431c111906c81b7064c0cd84e8819b16cc37085a0815307241da8210814b4fcc96b8a4080ef310c0e3829c8093098411f804901be20ea037c07700de156a035c5510d91002e16980628007002c06d8a0d014a000c054860d15c62a2c00180db141a002c1a08ad30dce0cf40548f3b14ae04e40a2806b00c626ec12a80ab075a35541db8ad5037203f40f38183107e23cc950938515c102a600187ed00160cf457380a91eda295c5738ae3000603343888ae0819b018c4dd8c99151502a6005806b00c626ec51f8ae1019a295c0548adb01961eb454540cd867a2f92054c65d0006182c817406b867a036c506806b014b0d2c56b406b80c626ec001871115c212ac25381a915c62b6c32186490c96182c32e833518f2313c5d1400b80c626ec001800b15ae1fb40358ae1014a12ac2538ae315b6) (ReplayFast.packedGroup 6 0x4f409f805702f23dca2e3c5c3032a171419091908b8b020434482a48b8702043449371054a04f409f8f730f8646420bcd3fd02f1166e5bc8b4f240e2cca2ccc42f182d163e1b8800080b304f409f93fd00b2156a144c7df2169006e00d8289217916266ab8581862237a20e6c1cd05f915d61b28ba88abf3f5435844df8102137a14ec39705390d261a48e9288cb0d6c232431780fa0c5a024c0491f3115760119056820f09dc08340bb8dd202ea136c7dd04d90bce16886be80330064179426586b209921c2c59b0709001632280048ab30b1c48c40b3858a02ca2a9c24f14a505c632681708a9710cc63d419b83361eda1ddc9bd0776172229fc0cb16a1147699e8d2e8a3721643dd8fe08a2b142c0d744f98f5a30bc111940511e513ae1d982530a7a18dc45987a51fc902de05b810489d3142404f42cf874e02ac16744e58a02027a271c3bf01ae0ef223bc5a908ed137e28784db8c22112a264c9fd069629c2260c0d7028912e60c9819b0491129e23e847f08361552251c5910b361b8c40f44958bf61812247c6a31951123635883c6873721ac443839a8917140c21544898dce404a218cdb7233a36221ebc3d710a110a601185ad1785072693d81c888171f643ea8aac87331f4c214932486df1cfc176839906dd0d9e90e857e86130e2c1d88eff150d0a760dc90cc82bf057c6e841df84624ea20afcdb10e0a37520a3c29d26b500060a38e0517fa0004151815e8003057c0008d5b1bba00a40e88dfd1c0216a414f8db908ee128a0afc1d1089607446fe80011ab634440bf81df1bb9051e35980011ab607446fe83091a22051c15082931c0218f46bd414786ce000693c904d1c0a000468881d11bfa37749ad81471156380440982a11b721394245400183a237f41518e01053e36e418482951af6057c6ee8cb9120e3a04205800113220c6c18e8e711b49102e0e88dfd053e36e414a8d7b054638040af8ddd1972243445491f71dde380a0afc309052a35ec14f8db903a237f40af84311b4a05246f5831d0be10c2614f82a31c02381491d84a682930494351814883bf0a5c0ef41d1881638140e88d110612356c01b84891bba051c700848d1b4a484c14b817303bd123615084c089170a5c6bd4489861249e46ad43098816123c184440b881641346ad440b83a2344401083090e4610e483f86a51b4a0c0c1838db91b9a48749d0849486130744700923b028d074618481d11ab50d9e2468d5a8613132421f8e0108760a7c253429d9156204c27241dfa26635ea0a3cddd1a2217942258c1f0916228446681471ab6077c3598f47183e22ac40988a1119a3a0419e802307e60bac149829d1af637ec13b84990082475408a8e9716464bac3fb8067019209542ba429d9d6e0a4c18d91c51af5077e6ee8e0503fa37ec2e085a9081629743498da5097213340ef91950539077e0fe8dfb061205cc7b5921d03bd0c2639390790b82297428891270a2a0d9c11790a8828f122c2f2844b028e38142e086ac828f122c2f2844b247e37746888c1f114e23ac45088cd006e051c6fd86971bba344401181452426075c06b8da522b60c246ff84891472191c2e3854086131a6c1848dcc89830c146dc448b9b7213046ad848b06220c347028dcd09af1a9416891ce898336e46888ddd183e228c3fe88a712361304264d04d1c09131606b920c898300dc3808949060a0c3c2448da51b9a4a746ff44a79b7237742d4848d1ab601fc00a8d37004e3a9c45187fd288e128e14a8d7a8933202460f4495890a377414987c1054235ec3368ca6853b0c1c6e641df9a6e04cc14e81df1bfe46546e6448f9c0a0a84246c3111b71122e1818da483a300bc793829f03a112263af90731c050ee632682178c8a2e542d082170ede0ee223bc8af211a429a1edc3cd07b511a62349279046511a63538ff088cb18445ad441b8f1a19343c38996883311148d79190882b1f6c2b88fa30cf5100e0a28ba11aa50ff61f793e114d90fb652a902a87d30b4c058438f803e16941c743d78da61ce435a87cd0322335a1eac695108d0e5651589848713115c94743878fb21c3c49b889d27350a7614e8d36848715241218ce886f349f43ff43758a1e2ea2199ca0912fe27fc6018a0685772fe47a1426d8fb21f4c5c94267845a3ff2125d2231c2107466dc83111c0907363e2876481eb34842448d1e813f2ffc04f81d101ea15e43f282ba81eb074406c809f86ea4f0c23681cd06661cc41ba858104ce07449c78a7907e233c413693c308f208c4116824b0a6a196c32c87bf27221924239844b08822efc02d84c100e6027c54189e715820a9c07a437599e207445ff81cd06661cc41f8837906ea112a1bcc08103a22ffc0e683330e620fc41eb437588e64ec41ea4333839a0ccc92882a4866733c40e682950892112c02b833308e64df48d443338b720734822938f0b021fbc1bc861b1eba407411786a51d2909b61ca90da839b07340e8c33309f507361c384730466183c6788bff021618440e683d701023e620e6ccf10b62183c95b92570216193c30f8859070e11cc119847914e62ffc8d4826d0d221ec41c4823707c626341e181d106ea07348ff807309d628943418f19163a3d1a1f1c0811e1d0e269948249078e26340408cb284db46a41368c5713190e1e6788bff02164d9c9be860f14e6)) (q (ReplayFast.packedGroup 6 0xb4c55f807d01a6114c7f340d3966a14d42a485470a860a3c5bc920b1ea90266137828900fe0264973813c8133018c55f8b350512113404c8b5101a6195c29a80d507a22a045bc83a7031649847e04289957e0db42a4854705110db61378b3500c602645a880d301aa0f447e78a8114c62de458d8fc10736224a137c26f182601fc1b64289982601fc1c0807d146a2a045c08145078e0a2209ec07f01aa04f459a83d107822de21e8c50109f50f06540807d146a2544608413d81aa01f449c813d223e44a209ec93916f22a0403e8a351826051465a8d6d0a062dfc3eb9189027a2e042288b1a8317304c03f85350ad615b406a818b070309bc1b6c0b7157d03566098263193602fc7c68b8f01aa08fc24280bb0286103c21684ee83172cd403e8a3515020d2c0c542598c220d84670410989e209642b481732252482c08480d706da40d41b8436d8dca184467692b90b7e1372084c6110ad22ea49f2857f021240641b8410997520cf41b08b350c22035c5c091551136231447c857f13ca0e9439593e522463ee45b9853520324a2453b845f16a2113403980cb021212421b1c0d717010cb64f28b5106e23ae2195c0d715010c8600b8f42862f3f3c7f083bc828722d400b8142861f0e2c14c879285cb027c285850913190b063108158853304ac3a58a5485130ec43e7427d865a25f475642038e8e1d145c3820284cb1f8458592e4844b05145e98d5284130d2c608856b1ff1071600b8224805b00b4094d23b038900b683a923b0252304c132844b0472183c376827d131a00b423e8ebf041100b691d827d005a082213ec5bd1d15072678b81c884cb035c3f3900d028a082678c818c80a7015c3f8868f1fde3dfc029901c8253136c5d4841106d9042e5f590f2805b042c23681c5083600b41048f28805b15540a29135229209ac1e28a7312ea0494094802d1db108e6307861123521f0415091b9209a08e43df8beb0d4a149c5b242398c1e18448d4877b0f3908ce29b93b2843714f427c40d981b230c2102c9d50cda2c742548af706a22c9a0fbc5930b3a187c5b041f5806e147c00b921280ef005c03b4103937a10042548102833f005c673419b8336067c70781f5053e0fc41518731010244a20face1b036319dc000419f854638620cdc07f087610d400082a31c3638646f48df10cee172c0cd8be91a81066e00a85671ac902ee20880bb07f5064e281873082f319549a4416d82da4b0406a8c6282bb278c4cc853913c104fe76d8820827b09642b88edb117503d61de837881c30cac06fc49d0f7e1ecc070849d01ea48ec11980d7093e1e3472582391f62037c25b84a681eb03d42dd88c881eb08cc07a83d117d62634040844481eb1654539841b0bf903862de876281b7290c5228a0a81b3086c7ed409988ae21c204bc93b21220b5203ac07d045a08dc1b18f4e809f4da4599404b8bda3baa00bc07d009e012c06c923b009e0d9406b86c9027a04fc0c9804b03ee45ac00b835f033e0d640d1868904c2111c3ba83811cb60e34028cf171bb1012e027846900961a24345404b80a2005c0278193033e0d9409e813f26d2098403e80d70d9201d4025800113ba4ff425c80db0b0a072c1608e5b07b501d60278193027a04fc1308f7104fa0c84070405188d2013a00bc04f033607d40cf81a30d12098402880992052005c22440518412081492d404f827a04fc130804f00a23dc463b8ecd041208141da87b305ca3cb491d907309050146028804f18ee01d409e804f076a41242ca92bc80eb09840fa81a10d1241242c88074809f06b402740758d520a92027d1f70b8a014418b813f04c2013c10481f50df601d4240404f809e035c3648dc31bae0c3c70d40758e2a5082028c05101021a24224404f8b8a0a04040936904c201f403a804f012e4dc40d88ed71b7a0534739815d04ba03d45b68b2f15f23e4436c921681eb13cc59b80f5160105765998afd16d2096c07ad03f22a9025e027808109e2025c9b4826100fa2dec59989e325ea507a04bc5c5062e13c4027807500a2020406b86c90d1209840b9809701ea1d843af8fd681eb38e468e8e411a86010c00f80670996204c4878c3c812f01f44e78b3704ba1aec97a8d1d1a862cbc0798cea809f035c59c80d726d22df404080d726d2098402784f11dae21b2027c0750c5a17146de80971b7a0c5c09f8261009e40a404c80f5053214d493640f58412120204bc261032a171406b86c9027e1bec2ad858527760c0203ac0d700ea2e0c1a68b3880eb01f42e2941d051604fc0ae813d27fa020473584f101ae1b2403a8097166e0e942969114812f0d3435d828b012e0c5c7808aa680eb4da40bc807d13d6035c04080510b8a0a04a0e8e6b050e0c5c14580972052020c09e813f02ba4ff404c8075018a1b2413092f501ea2d7c5a18ae9191e0e943e9886b11264db207acb45069a25ac4b48ad916522cf436b80f50c722aaa07acb2b09e2099407a8d2284cb195c079893b1fb221bc439873d0e7224c446288050e0d05e665b834d16f501d6364868926d205e430c807482f31a249b4807d051205e485189e682f313c4364825d00ea1d843af857111fa22749b68e4280eb2cac6a28d4b1a02351c6a483c080b3007c2ac40518102098497a80810b8606542e3826502f201647ad8fe908561bac028807482f3) (ReplayFast.packedGroup 6 0x72c8e48b1b04220284a00875d072632f4072800281c72e0403189e504ba448c47e889d07c22afa06acb35069a0d2c19f8b7f146a2bfc26f8ce7033e3dbc208851e80f301e44808ac906c2035404c407980f22dfa06ac901146a0cf41f5861106822bfc44184d723c901e60548a35069e018c4f286f501c603cc0548a3500f22de4894837101aa1bd406b81d50d920d240768dc481ab2a0404c8cb501a901e689380790a862dca071c0a9146a2dfc03180e31faa035c5bc912906e22a0465a8145069e354c06ac0d501db0d4c57f40d5946a0d3c3eb806313ca09548818153049a210406a883281c72dfc5c087cd00c627940548a3504aa075436480e30ad2449c80f83090a862a0410f8b7281c702a451a8b7f00c62de4894837123122a0455f83af22f635047078af104161444067c537019d01b65bf8a3506a201b203ccfd5203e038a036c00100da2dcc03c8063146a279412d8b7f17be225c49888d7106e226c3ec83c912ee25e40768b6b22360554914872d20824e6425a80430b4e017c07791c703de241c0e087f681db28d45bf850119e22ffc071cb81128a2a02036c079146a2dfc07184f109ee2dac2a192590af62ebc3d7822d084e117c298852f00da117425e841100f6027422540e396fe28d4289807901c62dac28084e501da383c67886c881db1acc15e81d481c7018c4f2825b17be225c49888d7106e1f6488d815524521cb49cc81890b4e3a5c46791c680f328d403189e504b62dfc5ef889b11f22de4894908f03ca49b41b88b6b0a6a01e4067d2a916e501e629b807880e32e0429e81d70fa2018c4f2856906e209740768a3500e22dac067855508ae199407184df0822103c0e7814319cd03b6884939703e20d2c44b822101e620dc0c240cf87561f4403189e50ad20dc40678aff1ede0bac07a889b112603b44438b73186a3f4458d40f580c64db44f240ed875623e44228f5f0aa61342067c3ab0792018c4f2856906e20974473915102b6226c58d88451fa2154c1928b7280e305946764005819e44ac5bc80d7150200142b5853900e100165bf806322560dc40678b7901ae2a049e38b3513ca093c076889b11f23d7c3008005251e2daa076cb7f01ae2a049e38b3522562de41a692ca819f035c54093c7166a44ac5bc87df00c6279429a854716e606ec8368abe819b23e44488f5f0c0213c45b5841f251e4a7c22684b30a4502a60668a8101ae033454080cf002e018c4f2804516f20dc44808b7f157e09745c080a90a922dcc39e81d5075e42fc07684f316362dac42a846f251d02a65c080cf019a2a0400b804516f224045bf8abf01522c6c1ce80ed97021cfc03189e504ba445c3d590bf15fe13c419b40cf819a2a04031804516f20dc455f80d7170214dc5b98fd3019e000a066c04516f2240406685350ad614f429c8b8100e301c45b940cd957e0eb40228b7912022dfc06680bb80c627940558b791f662c6c1b8824f0e6a20bc11081b516e61d5405d845716d614cc36b860109e63e6a066c83f11e620f4471806313ca093c2b4837112022dfc48a860109e22dac20f8f9d01764a3c259923716e502ee031838906e101e69e2832b170101d61a68b7e80e3018c2b4837116fe01c41c4845718ce235c5b584d323b1001622c845b09e213cc5b581651ece3f2c20f80bb1d964e4c120849b08821ee400285b30f1d01c65bf87d711ea230c2b4806313ca1d242a3845f00ea113422b845d16a20dc406592d317b6124c278912909e6104c3288b6b218605947b380bb25361ec43268627019a111c038807900d901d62a38b7f11ea018c4f2825d0ad201d451a908f06e21284954800316d603240aa80ec80eb4a642a391d90e924a245bf87d711ea018c4f280f525a62d441c490b301c6123c6348917082201e4094807508f903d694c8237045a151c3a4845f16fe208c03189e504ba15a427884f316d60e245a88371019603d4213806d00f200dc0d540f58a8e476425e8f67253208dc3a484ed0f621efc002878f0236417424184470142016c07b40ed8a8e4a647e781b516360f2c0fc40d9946a018c4f2825d0ad2061c4198835107220dc41f8825065a035647a88d500c6279412e80d316e608cc5c080d715022ec429c81bb0f4215bc0f480ed0379034e47a806313ca09747e9845700060f3c06481f9036a30ac5c08eb127662a0429a851b2552319c26a8b6a819f0d7c06980cf26d22de41238b81002e0d7c42a806f163615241548b7311b2339c0ea40d3802e02e606080b9041d033e12383af170102b60dc8b1a8133051465a8d5280c709bc06780d7019e098c05f80ad0396152410983bf0a92018c1698243225e026426340cf815a2afc03e8a35166a095c03182d31502034c5c08ab51136224c47c888720762c6c06a93ff1f9e150c5bc80cf1d6103560568063157e2a040698b81166a01f451a8257156a224c443903b16360f1c8f640d3966a2afc54083a7015a018c03e8a3520361d242a38b7908be3f04449886b01aa2d445838b1b0132034a06ac54700fa3f4407a40cf80fa026490540ad957e2cd403e8a3516e640d454083a7015a406c5bc8fc11136211441640ad96e62a040dd8b35157e0e9c031807d146a095c1e789771702163455a80d90a7602b444d8893205a211443582c71ec2413c09a823b02a2033c0f740d380c6)))) (q (q (q (ReplayFast.packedGroup 6 0x640318b1914fe29840389425157901c65998b971126221c44d8845112e22040dc89e304b6089c0f681e7169e14d409c8a3300e22df403b8afd067e0bb4867807516e204a41fc8d9a80ef2e5c4498887113621140dc825b03ce04e45198071174e2df203ac7e1067e0a7497f873716d21e543c786e5276a05a2038c1b9186a0dbc1758f6f15f9018e0318173000a006459987dd13c6096c4b889730dea0d2c4778893112a22644358929124201d40018655019224ec77e82a706ee2af4155807101ae2df44a3863724d24d1c2e68c2516e21cf43b385a70d72427a038c1730fba278c53f9425218e01c408b926916e214d47e8407580322ccc03a83a1157901d603a800500322ccc3ee89e300c605cc1a588ef11362314449825b079225c44b986f500f2055403b83710b362d3c32984fd044e032c7e28a410926105c2d28089003e06f48e08907115a1fdc0df845480ef018c00c8b33069601d437380050fba05cc477889510c603943348b63050e0d6c03b932106fa113a03bcabd054e00143f0807716f901e60318b6900f2140c9a8407580322ccc031834b00ea2da455e83a1270e01e6002801916661f744f1817311de226c46286f506e2166c5a784fd1f8a29042d28e8880eb018c57e800500322ccc3ee8173069623bc44a88631136211444b888111261b7c85c9121050201d403c8a7f02720e8c55e8a7f13c6096c86394251ef101e61758b330fba0f248768b7d0eae02645b8807919d1026639e81910ca62d3c1748079854e2af403bc637059901d600289e3217649a2038c34b1085018e0d68a32803324043888ac907b2287c13e806304b20064002806d8956000200cc14507b2287c0028a7f02720d846a9834115fa42bc001865506ae051453f83d9143e04e41b08d5306822bf4857800301920f3c3738b6902aa1fb443981ef037206ec58c8b7100323aec3088883237a25d49e78623189e115c3354063800a1bd4480871107b2287c564827d13c6266403889e917a6018c03a89df135a01b4275816f19da0dc203ac53d07b2287c0aa84f51d6223d4479883711ae20fc49489ad030e063c3b58ccd0c6e007c3d187a50d7a10541fa84d880e301c41db8ac9133224040a28bd31aaa0eb44d64071959224040388003215e01b2038cac912020b4c4e4814517a626b415482b91a9d01b61ec8a1f137e0d041b0822480c70ec44cc400580da00149b1807500da001451a806301320d049ea8afe80c701d455f8a81075a28d41bc800500da1fac03189e5015604a41b0835b166a045c29a848d22e215e2036c00500ea2a0403189e5157e02ac1278b7900e22cd41d387df26da225c44d8837108a01b41b28a35196a08240f38223200101b603c806313ca2de403a8a81157e02ac0388b350fbe0e9c9b6889b104e41a45a8806d170214ac5b98749000a1f8404c80c100ee4ed436086c3092a1c4c227939d07c6128c230859f19cd01e603880d480ef0014287857480e301b45c08b79000a01d4540806313ca2afc055824f06c201c49e38a3500f2000c1e780c904b201dc5b58155013205141d680d91aaa05dc1db80ac80f34f1c002836100ea02649e38a35215e0d0457f4071800a04cc0388ce7146901c603a927c80db2de400280751502018c4f28abf0eb2086c03880ee800b00143ac80cf000a2dfc036807920422cd203ccb7f000a01b43ac80751502018c4f28abf0156093c1ec8f9f0b1a226c4138045171614fc07c406d80ea2a0455f83b300c627945bc853d043602a405d8b35107e22547cf400597022afc0028b7900da3f5459a406d80f22dfc03a8a8100c6279403687d91ea214d4074407980f22cd4895806c800b02e403c8b35000a01b205ccb7f0fae2afc03a8a81075a018c4f280ab01a62cd4036852b017240045b984f301962dac1c48b5081a701d43f3900d146a051465a834f222603b46a940cf80ea07543648145196a3592060c3650a0e184455b40b996fe0d342654077a252096490540758002018c06b8b8100f22cd407a8b7906e201d451a80d501a62dac084926d0a6a033a03ac06301ea2de4071837100f22cd406b8b8104c2005c05c80c10a9224ac03b8b731636143c03a40d380c603d45bc80e306e201e459a80d71702055427a80d301aa1c7c099926d0a6a14dc5848b7308ae146a069c06313ca20cc41b88d511ea034c1198b7281eb035c5c08079166a018c4f29369146a21d45bf80f516d613dc88640f58a022ffa071c36301ea28d405c80e3157d03d603c838b00c62cd4084856906e22afc1f080f5112e14d429b88d716e64aa422b8c6716d6146c0aa84d481eb04247aa40ef80f22cd2071c06313ca15245b9875904ba14d40548b3507520e640d681d481834da45bc80d717021f4405c854916e614d403189e504ba005c0eb8173014211e4060940103f611d410580c5157e03340548371166a4ff408683a91aaa0e642b18f071b8d033612e90e08173033459a801706be02e403740cda6d22de43ef801704c2018c4f280d7019a038c0778b7316a2072c8e480cb042202841c59000819b035c5c0936916f2018c4f2825d06e203d40cf8b730a6e02d40ea839880eb14dc5bf806313ca09741c981c3019a226c03a893281eb035c1ec801704c23f440e590d081df035c5c0936916f21f7c00b826100c627940718b731fa2) (ReplayFast.packedGroup 6 0x4c2061c475281102461f98b58811f04a48dc4083801600cc91d8f0b0b2a024c14f907722f24154061808925be11ec0478eaf152e020c04881cd1ffa0d7c1a98c7e81070f941e38ffd0a9a0bf41ac8274802b002c83b8f0b012605bc1a9859522f2005490e80831c3235840bb830b041636ac75782fc8107024c0b7835301ba1d64149829f1e1616548bc9077243a48ec2ed800b002a00cc0aa81d701863abc04483c501060bf41b48185261e0fcc0cc88a1117222b48c681870d320c2c6a68d4f0b9a211a0c3cd091b46361c6b88cc30aba10349599184830b35946f48d1b1b2e36146d7802919760fcc020827926890556049816f06a60f941af8293053e0cf48bc9077243a48ec2ed800b002a00cc0c48185030e09dc2e68d651bd2346c2948cbb215a055445041898416030c54b8eaf18fe02420c3c293247645e40c285cd030e1aec62a4187830e379a0b7c75901260a4c14f917920ee487491d85db001600541e3919f03ae05dc0c2816f1bce37a40c3c75f1bc506166c18d850ebe35fa0bbce171c321d7c708416f84ee066445488a107e60cf42e690ad18aa055435a884d0c5e358c68c8029038d05561f98d651c36346c639862b026319bc0aa4105a87a066401181c681bb024c149829f1e16164c8bc9077243a48ec2ed800b002a00cc8cc813d10a64d5ca1e934b0ebe359470c8de901ba3612049c00b002a024c6a98f0b0b2a164c91d907722f200cc90e8dc31b6600a408283f12332362409880891b6e3bbc45088ad230a144c0b787590aaa4dda0b7cdb31b8205b60d8837e826336246d98dc51b86354c06b820b076a4ddc1858d9b0b2e0bec84d93de820b024c91d8db307e6002c00a921d1b8a45e46e190771b82354c2ed8033020a342c496830b1142229c4518d9b12361ff409e8d890c2e04c410593771b7e252431d85e702d31adc4234131a2f2024c6e180330016005490e923b20ee138c1b481051b66354c6e28d0b0616366c09e8d890c2e176c49688a30ffa229c48d88a1115a22e472f828100520fcc6e083c7018602243ac808308620dfc4a482b50cea1bdc2f383d51fb1041600580150126354c91d8db3005245e46e190771b820a546b980ff82a2000205fc63716060d0c5c14093a0ee45e400580151dea4874000874d000a19dc888400b80fa01fc0008c13017e1d640b68105243a0d9c7ac800b185248ec72f801b141e08d42378418803736cc6e08dc303e6342a005c0bf01ae01f40a2807f020a02fc1b38f5901ae0ef472f8f0b247630a407f9085258609241388033243a05b400580b1027a024c16d801b02d204c2005c0d700fe4214379800b07cd05b605f894300fe04141b38033017e3c2c72f84e30b260a1c145874b158e1e12093c127143e0d04576416980fe01f40c98c2c82b701fc1b38104817f01fc082807f017e03fc76383c682ab18bc1eb41518cee415a0a7cf0700122f2a0a1c5f3000904f6871827e826b3d5c18889a0822f183c08b411b980e18dc607402ba0f200aa08bc0130d15043600985e280df004c3274057a47608e4882844480a7005c15d40138c1e3bd4822923b0c86192c3248f330252043400992970a1e14148a4932b010211147b985e10b42014c20c846d08ae01bc2c58c9102520f1c4e28a551c5d014e8a4864b0252401c0b191f705ea0c845d68f830646162c0294013a0ea043491d86430c961924094932d088a178402b81170a96004a086d23b20ea112a029c3c314ce374a009c60f1dea004c239846d08960434222401382523bd430782a50c86192c3248f33247609fc222800d0bc21684009811b18de403c0298e671451046e1e38a55281227541f640138c8619243078129054a48ec22285e10b4209fc0068ef508fa47dc325821517ca0efc0098457263e44ba009c1291dea004c6df8f1b0c963ccc64241178866168419a848a821b11f429a8511083e13842198129265a190c325864909e23ccc0868287201e13c409481d107763c6c8ae410d9e664a6c99685e10b42015c36a8e67145231bc1c6940914424572084c1090ff222844838eef1bde458470b410982123bbc45187fd021a36048b08d78821b493c79e8dec821337bc9278d8281f3053c0a8880281ef0d6ca2440f5828a02f46a940ef9ac6340c9818d5681db1f742058aae81d3174c2e8874f26510396094905281c715e40ef857a81b303247c940d5a3de034e18880d1860a3542067cf570e023a82037c01700dd032e4fc856123450306158834f099102ee2ce86a10d4a334205cc4f317c102b69da85168153198442c409995522aba03bc59d08b21092035c5b3086601ac03b86a50b3a10e411c8723052e0a8499182d7243a412424286c91e120b8c9de8a8f16c901de15b809c80d701ac30780770e4608f42c7407993b610841ca8139069e354a035c72300f201ac30780770e4613c435985e50002276c203829b0f022d0438683a107b901e603c82390c1e01dc39185b30b1e1b2c364921b0d421a942a68ef304ce1e52044c095096d01e611c843900f2487423f407980f21c8c0e9922e80f3464c21c84330472121423d82d70aad01de068901b086601f439185b30d9641e428886a3186e13bc117816c80eb10bc5d7406380c6035c038406380322ccc031906116fa2c644f18005157a086431b800309fa42dc5a74071800a)) (q (ReplayFast.packedGroup 6 0x4c074412380261bb203fc59300fd0486009821c8217004c539410189ca00b207bc02d1ea50386091872e81bf0b7c22740af803e02ba065c6eb070901fe2ce82b680f3005c0d7406d8956059c40d405783a60fbc03f822680330064553401d8002004c00e84e903cd007602a801d0a1600b200ec01d002629cc8b68057000204a40a281f900f20fc41e3405780ae4da401640578026000402b887503cd015e00e800100aa13c402b80130c5a079c1048221030e407c81e817680af0074009800100aa13c40f38209000a140480f84a916962c9c8868b54803b00b4779822f045a1934094841b00ae1f9416185512476004c8bc9073220a00340078011003a280c2a2814b077a3ff475b8ccb00d9015e016876f00aa16e43f2812920e6441428c800d0722015a062c013045200b2056c57708f902a6320944f151d01c60098070813f0d3c0e040578b72015a038c01d184101b6094861b19e60ca419c4055813e00b2024c4ab11ba4e12016c0492476004c539802d0252015421a84330002079c20f85bd049a232c11882a500da1064031851123ee4daa036c049005a01540008013000a12ac0c381e70b7a495c7d08003049a08fc062864f08c6108c20f81fb086610d42788129054a0a040ee887310d623e44498eb107c207a408594271592144202ac0490002004c0f380e103ee0582024c013025218b406b80490836193402a80a9000201b412780ab000a01c40f38b7b015a015c87a82d701be000c238865527b2147458c85e5125e05bc59940ad802600b409480010152012403680ab000a015406b807116f61f540f3824f0c5a107c288807d16660e9c7e1406d81ee015606b805500d902a606b806d802607a400040558252035c016806d00aa02a48dc8154815301b40008471014204a420d8049002618b400281e70956042c250852b000606144308fd102d501b61298129083648ec02480d7005a13c4009862d000a4934054807d00d902a6009802d000a094c06b84f1025218b405493bd031a006428881710ca23ea4255821b069e0892054c02d09e218b41298013009200149268129083648ec06b806d80da05dc0c583a71eaa11f422b815c80fb1f9c781407780fa04041a280ac8093004c0fd8000805b004c00081e70002004c0948077009202a4065821b14f216c40168a7301c21bb4444841f195100b609480770092032c0098001043629e42d885e5005a001408581fb0c5a035c32281e903a604841d3841f25364cc432891d68197004c2dc91a90d46085a054c077005a00040098129083611b48d480e10942004c8d481290c5a086c002800314f2042c32a85e5266a02a421b8f9903f208448d9404999ca01dc0168001002604a410d800503f6032c53c85b1021604840f480d7265229cc3fa80e10d0a2224126876d0ec63b7c02482910da208448378214824317940098005025218b40e98c5d074e225499888630caa000c85d8fa1054e0a1c167941d02b636f2085c17709562cca065c01303f6086c09491a901ae08e43c481e9075a057a03bc02d0002004c31680770196001403181fb095605dc12f810b0d6616e412481612652061c17f83a91ffe1cf40c2410b82522ea2065c129175204a420d80ca80ef00b4009812900ee106c2368a730942042c24e901910b23d042618f39098e08c411f8549167e0b045d49191025a04841e18a67026101de0948ba9002616e4290824902c21a8c30f807719510936009864f256e3aa2124c6c10771091e00991a2848710d487a423b8476358211bc6e524ba43e42818237271214c419742418032004c5c441a9879e03240d4416582ca14147f58fca847b09ac1af80811dad08ee841800080ff096c03f4235974235ac6aa42339a2a4654689400b801612ea03cc00b00f1022600580888453002c172420580160812031c00b00c501c60058070844b002c112401980160062081c00b0205037e00580de80ab002c02a415d80160572070c00b01c100ee005803a81fb002c07e422780160ff2111c00b066508860058b1c843f002c128421b80160f7a01ac00b006908660058bc0842b002c5c6421380162062108c00b05cd083e00583828413002c57b41fb8016462a0fcc00b131907ce00593ac83e3002c71f41ed801627c20f4c00b2285079e005837083cb002c8bf41df80164b7a0eac00b17a5074e00593e083a3002c4ea41cf801646620e6c00b159d072e00590de838f002c4c341c18016262a0dfc00b135906ee00589b8836b002c4d941b1801626a20d5c00b136d066600589a68327002c4e5418f8016268a0c5c00b13b106260058998830f002c4f44185801627820bbc00b139d05ae00589c882b7002c73941018016270a07bc00b13c502de00589ae815b002c4c4407f8016266a03ec9d10017056c0059035030a05dc05b807d0452288403f86e70c2211940b586c301ee145c056923b194103de373807f01ee3c2c0804185845202dc03e812682ef05dc000807d1e6630a460981451aaa399465a41778452295205bd23b182602dc14b8db300fe35cc6e1885d1a1502de005919b1e662afc114800100fe006c05b8db107660ea41318a6e82df0e9c99841359e4e04d20aac093288904d609a8ec2826348ec6aa8d751baa36c46e88dc7005211da06ec4091142009c2d483f304f20b1c9d785970bce) (ReplayFast.packedGroup 6 0x360c02f80311a7e385c6f38ec9010a330a022c05f008a07d46d6404580ea386c02283051b8501d6826805e808b48ec6f3805f006234fc00f80391c2e0a4c79e8d82807300e42f28045086604646f740458b6e00e402284850062017a022c05f026200e402d84430baa383402f8075008a00c423f4045822e017c00b800108de01140f3841f08b2125c07b871d02b501d60e38183025900e62178def000200e423a846701ce34fa01cc117000210bc6f7805f0872383401c85e51c26022c9d88bff0afa01d425680e325e249c40f68e07099e001410292071695022e08b8001085e017c21c808b03ce16d4092842f087200e4357845708b2166407c91f881173834000856b1bde381c267811716d23e740f3405f80be022c1508e16811704e491d8ec90292379c1f9805f1ac634640108f7511423a040a182931b0609dc0208f3d238a4754042913306360b4c0648d3f02f6045405882730fee022c6ca41439ac64d54359923b1d9205246f38d631eea22ac40988a11d0204e41f9805f067a34640108c6b0286360c13b80411e7a15748e291d5010a33e403387d506361b6416980c91a7e05d40bd81150e1602c43fb89351b2a022c0f741438526017a09cc05f052648ec76481491bce34646618d82822b04540898e071d6e36b202fc05f1c1a370c91d8d63029234640be81431156204c03483111c361704785862880bf052402f82a5029234646b18dc30042017c6c18e91102622ac09c814b085e37ba02fc05f052e05240a9c4f10895017e0a58def085e370c70b87050292346427881af1ac605f451b873100be0c9c0a9414b8296385c0a48d190086358c67c880b0ff2057440682971b05057626684cf1c0e370c6b184c702a70c0c6d6414b882613c40a485e50891052691d8d63029238346f3814b053e370a0a5c0290546385c23b82951b05052621d8de71ac610fc70b8ec9053e0a546e18d83086a37bc0a488571152050a0a4c5cd00524bec75388a30ffa0d0c79141439bce358c0148e9d1c3601ac70b8ec91d4d04e644f8de68233385c0218de700b6046470d85af179646dc1508dc30c2604c60188628825b0a846e141198086008c150806b1b8638340c18ef71796202c40985830ff222ac20e889f099e358c0a48e06810b173407580f101e6007c020827718d63b246f383f3199e24b482b8bcb0faa228474091c50506054c8ab891f124a22040f7924702320212093d1f91de21ba497c41219c163784689855d1af9026655886bb0131018e1b28062823b0f1c52a8d0c81f748ec6d940f9a5361e6a07ac37305f20ae485784e281c31bfc9ad88df09fd017e00c873080bb195406483cf04ba489c0248be12502300c03688f111fa017402f886b1dfa24ec30b808701c2025e86e80971221038611581bd238a03e442b40978192025a059c0410165025e0dc81b7012d02ce30b8087003e019c967880b101e22e442880b305e20aca031c01906e901662d082f52645015e002867100c5012e06b801900ae04a460c836106b62bbc585890b0e96139c3c88f9726c2359c0258eeb1cc6298a02bc0190fc2099410192af005900d668d83131a05006606b8241003206cc53583ad257d006602b878b0a6a49ac01a87e10032113c120871300aa11ac38b867f0d82035c02c80e11676100c07a8225190204c2070c6e500b236f437a814501c23d0472c81731c3a38b408e8e2921ca3acc0028e311c550166093923b07fd015e01a87e100321c4c02a812c803349ac36186c1172a007401a87e1003214d43ca838b04823c847ae8005000619443df80d70d661d6402b81e700c61f6c09081390d9e05e44f781891136224c2d280c9229e209c43580fb00b20b5209cc38b222a13c429a8fc91f6a226c2f288c5103e04e40ae818b227e113418b4139867a3f2444b887b0192453c0f0831882431b043618f5d000a018c00c853504823c840018b95003a035c3ac8177269e2c9c4088fb71482113420982370d3d006612086c10d863c847ae800500062e5432880d70dea1d6400c812124d6015c0f380631f76086440892051f4a3efc5938fb71482169430a91c1122618fa090c01904821b043618f5d000a035c0c48a6b190249ac53f40198482035c00c81b314d5006636086c31eba0e8c1d68018806b1d2c12080d70256090406b803500ae04e44438893111a23e43a48121000a018c7e38177269e3b9201ac139110e224c3a587730ee2090406b8f49202e00d40b58005148e3f1a09cc7490e961dcc3b887370482035c0a181671e9205140b58a471aaa04e40af8815060605841ad8db082871d243a587730e6e035c0a5814502d6291c6aa81d50272205418181431c5612ac09080048287035c3a58773029605ac523876f0f760a84823814282d7051411a4161a5c2284a09cca1b0272297a0a5c7490e961cdc06b816b02c2052a0b5cd6b161a2cc40af8e8317562bb20b3cb3316e22c645308a7f219e3a0c57e82eb1ede051417b8a3282c30f6406b87711e92015c3a4876f0e961dcc39b833d05420d74090800500c64cfc44d889311f2221c1ec8057148e1f6c6ea81610ae619dc72641618fb60574255816102be2bec29c8a5882c3297c7ca8b1682bf0a748678a7c82971b0c76a87b90fc2143c2fc87328263411c002412d85a21e52076c66d01d903a6282823c8027))) (q (q (ReplayFast.packedGroup 6 0x3c6206dc4f1019602f600780bc818304cc00782a104720a8c01c8f19017900862788115018234bc0c08039001e00846a087031752036a010c4f1018234bc007830324a634b401086111e19045627880548197015401c40c1853e0a8401040bd9472016631b800480571f942af400f801e04cc01580592476003202cc00f01ae00ac06581d5000212ac05e8fd50fca1534358403581ea3b0a015d23b243a0b849298019005645a411c810100a900ae00792532476487401c802b05264c6c1f985ad0aca00d475388a100b236746868d311aea09ec089808fa62601041344059860e0b2469640358b820064874402ba43a006400780d71e4a4ef418681d127460302007c0d7028a045400c80351aa6035c90e800f22d245bc04781e30181003e08a85c104fe003c90e9253006a354c08b89a11aaa0dec3bf85190efe170413f800f003241e401582bf05b60edc02c8a0e822b00d400594452476035408a800d01ea268201ac0d70eb204a42608039023200d404181df087900d6094800b006a34944d08d55053e0a8491d80f51a0644dc6ab8d51183e09ec34c88a71146246c3fe80051aae00e42d586310122179c4a44119825200e4260833d0eb21acc15081171ac2046469282c7053e48ec18c8d03133a355c149887706fe353443593131dfa337208cc4c10252045c08a8d54822f00e4164921d1a49045606b8082816702cc0ee410381e2063c2558a8c818b0404016812907e215dc7c5854d048e0f1c0624101800e48ec2de82a5003601c60168445020248f42f0847d00e2187ca1888cb23b601bc46087450fca3292079c02d07e2288c062401ba2f248ec0188007003636cc6ab921d0b01006e003803901e6040c0198001022a006c08b8f271b89045e3b080151b610456018921d022a307c45187fd0bde1c0400541159a060c4468d4103806237046b08311243a3862079c039006600c40038001243e08ec33b83111e4e3862009c2a5000f001c009923b1a1d004e0798007025200e42d280010cee0a4c081923b006235dc90e8f0b1aae336c3cc8de90b26241c1698ac71b1a004c96e4103825200e40008293247635dc1c78d3281e7001c91d8de4800f04a401c84f1000216b40038d1700c20a4c0814061800204a401c85ad125a229c4758023243a00c41498e191ac236041858cc31b56018425583131baa020c00a81d70416150412540618062358470c8129007201840198015027a2fbc30b8d92800f00040948039067a19dc1498007243a00c40578d05184e340a057c0230aba0dfc6c280150ec235d2003c0010cee16b40888c1f0046157445588a306fe34a440e87fd01e617bc8db84b1000e4ad405741119a0a416c67e41039a2e34f408f8d8081ff0504088409f822e027a02bc11700ad03e608b810281ef045c0cd40db822e036a078c117157d00ee08b803a81cf045c13640e5822e088a065c1171969031e08b81fa815b045c575408b822e079a042c1170ea501d608b91b080d3045c531403d822e0732010cd391a7a33f40108075102622ac60f923b1a65008669e923b1a7233f46958bc51a6600841498d2e8043008485388a30ffa229c47088ab102616a438293bf09fe33e4034862b0fb6094c01e803f095607fc0ed80cc80eb34a40208cf880c30c4c6ea405f8cee00e201ac38b288a0a7c01c800b006a0c4c1498d251a9a0a846b0838f000101360d98a4d155e0e5c1d88aa1153e2b42006c045001604a401691790b7a015400e944501aa0fc407a907309c63e84882800d00220184072404580161794151804505d60a84a22809301ea013401c802d07e2015414b82a327b6142c51083f6809b2e64005862d00be0f2c03a83111aae340c4d08d25009a353a03acec31a16354c6d98d2f1b120764544405f9f0e0c446ab8d25080a353a026c409114a216c455881d114222e42d5923324ea47348bb8cdf01e242aa022c00b05420352009c5cd1d0201348e282dd1bbd002e91d8de9001638646b28029002651140948293007203fc6c24013801648ec009805f008a00e4094802d20e645e42de8055003a41d41f8800d002203947d084e300c30cc4194861f015a186a022c05f05d6004c1c5923b1bd2002c70c85a91aca00a40228093053e0a4c19e8d1b1b0a0c5479e849910f244ca022cd970c2e18b46f480291a823d5c0228087246a33dc849873f03c230d450c8f1480bf36bc6b283031b8a0a7c68d81290072004c6cb923b1bd2002c70c85a907e60a4c6c285cd1eea126445082ef108d01166f484051a81004e6b280f51b5e0c0c0898dc5054e48ec6f4800b1c3216a46b2802907e604a414f80391a360a4c6c2827700823dd482b8f3d19862f2c450866f0cea09540bf8e810fee12648ea80c7220621bc16a400b8546346c91d8de91aca0a8414b94451b8a397c6c2817d060601046d7800b00262f2401c40139bf20a8c68d85b71aca007424389c11b2e467445f88130bb20182005c2a31a3636140208dc50b6e011401c802d0026187c1f8812323ba138c89585a10196176400540459a362f246f44005822e001201cc0391a320a5401c8d192476017c0188d3f1bce009c14f8dc31b060114706843f1c2e3cf4826828c808b360c01c8d192476017c0188d3f1bce009c14f8dc308ee0a8c70b403980be41340228039051a370c91d82930072) (ReplayFast.packedGroup 6 0x3d46cd4013802248ec00a8b990b523a9c45187fd114e246c0048021004a004c6b98d4d1a52302c6c28129129200e406e82c9061635bc6ba80f51ae1004e2f2923b002a2e64012905700260a7c83a919a802700542f28013011d0056008923b22f23c2c01c85b7005e0a7c1498035010600540eb820b00ca0fcc92288a1114e3a0447580331a0635846a680911abe008c05793132266475413b815100ba1502019c0110016019401a8015006600bc785801105260a7c2db85930b460c2c03081cf01ea36ac0828d7080c345e401c8293053e3c2c2db85a300de018468b406fa48a228c3fe88a7123622841f98a5b129218c42f386b7108e214413b8d6e80cb00bc785801124760a4c14f85b71aae37a46878de51aee18f40038de0806b004491d80350a4a355a01ac02f05260a7c78585b70b2645e401c801100ca00d46818d611a9a10f4020842907d22f62032cd1b1c3236146ec804108522f6416282d3158e365a01ace9d11461ff445083f3005e0a4c78585b722f200e401a83131baa35d46c585cd02d228c201ace9d11423a040178293053e3c2c2db80b105a60c4c6ea8d0d23aa35d2017c1550023002400782470012003c90e80570d91002691d8035004a00bc90e9253007205cc0048293002203ec98d85ad179601046ba82c91a51004601a8025005e05cc2e0921d24a600241ac827f002239bc1af8293011e07f40cb81a5232a138c5e783c70efe1dcc5cc8065011e46540358057007201bc6878de51dc634cc6ef8d771b3e378c71085a51d461a742f581e102761b8406f86311056041c6ed406f811e13c401c85ad01b6044c783806f0466078467e406f90fe44cc0558d288013015c01c8d531b663c9468585ad17963c240048bcd1e0d00d6040923b006a263c0d74035806a0a8400340659a06355c8998d4c806b00bc01c8173004a354c6e28db30b560c2c6cd83471b763dac0eb9445010600d2017c081025214540164025805e00942de802d013e003c02a810b00de187c00e806508662d8204fc33d07e206bc286941328390196012802f018a0152017d075004b0cf40128093067a511490e80258072023c0128065013e033c017843501f605f4068830d1a61034601c808f086a0b246ea85a5007203ec047842d281221fc98d40cf8072009403280cf1dda48ec5cc931b000219dc5fa40cf9a6237542e5923b263617cc5f4409f9aaa0b246924065804a023c01c82a3086610e45cc931b0b5a03ec0178ea71156204c09b8064805f34d41648dc8804b023c0128439004a023c0358044804b00bc0678025013d00be151802e819f034402dc05b0546033a068c9a101ea034401280d31ac90346681808f052e35340208d0313ae10e407740cf811e00e408c923b019e355c0d080d0819f00049298039248a228c3fe811b1d42033c9ae411b811e000421a923b01170b5c743808a8233340c752904d01ea346c1828d08822f03d46d5409f82660c44005402580ae170491d82f3004a355c1818d9e804b00e42d6809f1a4a0094681817313ae21fa04fc0571e1200e42d685c105e6045c0b9817d013d045e1818d2d1a1236a40f0814e813f015c007802f1d4a03d4684830b0d92346a017d23b17320cf401c802f24a60a5409a800101ea16240698e1902a23612012c9a101ea027c6819253004a359204fc0392476355c5cc808f081222ac45188130ffa01946b080010476275c04f935c80cb0a5c21989d7260e019208ad2491fbd015e04780570a1e003a088c3bd0d36250434483d30e823ff431282a480af090401c808f09e214240028637030e2ce405a805681830b640ac408f811e0a841518111209a06bc01080c11ab904460478689011e0a8c15081af0042436206dcd09226635c2065c0f525b9023e047923b0895023e04780810041023e69c80cb00aa00e41638d91011e00bc14f9253027a36f470783051b4d023e69c80cb00aa00e41638d911c16344c0478dbd01b648ec53c8e0f1bc214a42048587114e228c48d87fd0bde18dc73440db9b7a41346ae80f50606369a047cd391a26007c065805500720b1c6c8923b1bc203d41f984091b4e2284454827b01b6383c8268d5d0526044c0478d7c81b709ec91d8de107e6382c2d28699052635f406d81208197460406540db8b9a18c442640d18c5a4c6c05ed24909090096681829f01a2354a010c02509e2015401082a3005e0a5491d829f14f202f46978db31b823d146b940bd817a036c6f48ee3027a0c146cf40db8072036c69e8d411a52409431b90ac81b700e4013840901b6386479e8d8481b7228c3fe8039060a036c750813d1b55036e2f78637204902f698d80bd1a6237546ba802708ed02f601c82c91dda1b346a04021817a0a842db829724760094010904901b503ee67e82c91a19036e6b28d031aae354c0a38d4c817b48ec0a940919aca340c6b0811b1aad009601084f1209a349402a803924a648ec4ce8d031aae16b475388ab1026112c15082971aa63a446a6402189e2015401080bd007100860488021004a04cc278818102fe036c094829f00723a9468d82c90616343407a8d0881b73c6407d82a3052a29e46e08f3d1ae502460108025026613c400780c101b605fc02a923b09e2170401c8115053e0a4c77487fb1d0a341408882770b9a3cf431880910dea1a4c3634115a4a6)) (q (ReplayFast.packedGroup 6 0x6c5558f8f0fd6486c02840238006001432a80091862224c4358023005a00e43198029127601045e5923b1b8d00a601681b510fe0b2c6e3800f1cc9008e32a85690a16008c49d8c8f095e0002011c055050248ec5f1401f80260f1c52a80090102000c0028655156206ec3ee936d112621ac49d8281003e142c02a8be301864d9a00fc013000a00240dd8ab1159a081c640401d91f200aa009c013278e00c200dc53d00360e7c00f4013802600c200dc4ab0fb603241e7853d185e007c06c80cd11e206e405380a300463d8a009c901000a0114025801306d203a41af80030036002400e84f10052293429e801f035613cc05b401f8caa032496d80d916ba3b94317801f11e221ac0ee82d500823c7c8338066803b0da400181bf01920974255938500da0074024928111e2185c78f801f10d6217c62981dc803703a40048369158a2b440dd84f3019209742558c0300da007494085a50c2e200478f4013800619540748045079e012c3ed801300360024562896115a2258c0dd86d709e6032412e84ab067601b400e804911e20ab400f8191006e0dac0ab81bc80372c94551819301722c82009c003008a012c3ed865501d20f3c009800912ae2a744ac8199154213cc19d80c904ba12ac03686d711e24a040c8875b008d004e001800900ae0204074835f007a293400b83211e9e006c29a94010025006e55c801b04ba06fa00dc321029a1f6c32a93d111e223f4435820100b20324036801d01b206a40508279055e006c0e180530a92257a02cc20f035500f602b87db0caa03a41af82530a7a0e7c0dc8059167604cc0f58f63107a12ac01e820f040101662788f170f4d015e040835f04d6058ca278ec1064204cc2788009149a081c7588253027d012e0048abc808f032432a8ee5240a036447885a50bce21ac44380b31df90116810818c808736f40bf8010807f0114007c00f000100c60048a04801f00240638439085e002400780e308ce127c24e82312281009604280e7015a2d0a00ac02523ee48ec00a4025807e142428586890042001c0128dc107e200c469e820d03a1009600091f7004900fe0138001007e00ec002403f805a00c400080270d1200e40048d171a7a007c106803f1bca10b42338ded116e37d201fc0311a7a009c68b80090b5a03fa01dc5e5018a017a007c00f0001008e07581bd02ea043ca08401d962a4e1200cc0090032184432080192476184414b8433003a077c044808c803b003401680090042121423f8f1b158204bc07e81b480330034016802314420024006801908ca00740004037a59e00fc0219070806b1b240e4402f88ae107c03f8c1719aa127425e84bf172a027403991f080571954439892512761a0414085e5004e0a92014c08100f1006e49d8041010e007c04b4011804e342a006d23b0a9a0034242847b012a33c42a8802b039601ac00d400d802244ac91d85510f1205140064011809644ac678854d1faa1f942a881450052355400887c90f2e41643ce823b00d10046025864d061e04ac14c801101761b2a014d12b0aa2002493d4027a4a6008414f82a314f2008414f82a30e6200245604023a3360012005c0d50015008621a843b087e0a5400480f120ea008c013847f006208ec01480210dea14240008075090e0422010c43f087641d4011800901e2009c23f8031047600a414f919b052a020421a8039000200d433b8eef07e236046f680211141009e0009075004a009c017843f053e0024078919b052a020421a8d811bda00d47828a0103e60c6c254831e806b00240789075007219e40128435087e37b414a8d81053e466c04084f100ea00f42438243063e039418e88d2804f41d421f800901e200bc2f9829f233610ec011829500f6020421a86f50a12012c1f580010076121c60b824308ae04242448103079a009c9e68b5d03e100be21f829f001203c483a919b005e00242848033818e0002017d253087e10ec83a800901e2020414f80930c82121407b9249062208ea011c0010012008c07840258012017c078402380be3792010c7f91d02011c2e7924f050a121c25284a9063603e42848076803b084c07881e509560d045034013802e1bba008c5b9003a19a43e3400f81e206fc2548ab280130024018808f001e00440098021034606540ce8f251d8641242c9932b013603043a040218046004c00480110062003c0478021000e3c92010c0090062003c01040238026002491d800f007200c4047829f034204547924013801248ec0078031011e04cc009843500b600040458e5a8027003c0048031048a008c0048031001e004c19e8057007249240fa800506aa01f405f40238012004c824833d180a164c018808f006e138c0118195033a005c1e3874b004a306c08886fb0182222a012c0090062003c12240238012003c0188013004348ec05e4013867a004a00ac0310909004e004904d03ea0c02008c6890011003e8fb800980220024007923b002a008c0098d571bd23b8c065931a80270024007801124760054011801300420a846b08e191d423bb418581171ba9008e09480f30219004e00a808f00221794009812920ea03cc08040138026016401c4021802a00440128d531b8a3c940108ec28027179400a808f002248ec0098295004604a42de80f300e1008e91d8015173205b401c40218616) (q (ReplayFast.packedGroup 4 0xb4000817300324cac287800500062a3c0088a4d098a002a008c00909e24afc009400f8102000600082a12476009400e800180120004007801900aa18443208011052e1a2400b8028803300540154001801203c40008055233600040048641004e48ec26d4001801203c401080190c82370401d8000801748eca22800b01ea024c5444019803213c40048509002602d4553401981ae0062015c06b007d00a601c8db31ae616b48044025804e112a011c0032839007e6e08dc5247640946d9401d804e001a002c2d30009000e14380028037104c0788ab9083e006a00bc0431aa5004e063861c800b005c03180170026001200dc1bf154e02945594013801200342788ab9001a00040408075005e33940b2841f024d001600980050012020400b800d01ae2934001801b06b203b455e801d037d006e0df801b067a2af43be8aa680370324076801d15562b2ca0a8a950e421b648458386802f004c00280090006005c00d401d895600749c2401781020714130819f002e4da4054801f156206ec5668ad1158a13cc3be401f838a4da400f81b1036a06ac72b80b6803f4da401281c5003e0e94011401f809e12ac00f4023a6d24db437c8abc803f013c557825d0131006e0098081000a00240018a4d043e047452a83c7003e008c4ae81b112b6) (ReplayFast.packedGroup 3 0x7000240840038001224e001c00580050012000a005c00d000f0024019400584820002001c54f00690006000800300324ee2001c00100064da400683c714aa48ec6e38027023a15a40b98dd5000a01546e880e11bb241340d7829317c50016000850b0007000400193b9000a0a4c00081732476000c01680390102111c0038365067a002400d40079afa344c72790091bc1001600180012772001c00480010006003c03c8a4d035e03c401681732656413453c804d03562abc56591e10ce20014011801e800f06b4000400380060a840008003034e001a001c0150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29850 : (runProg 6 (evenMask 217) (s29850,get4 s29850 0) p29850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h84 h86 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z711,(R Z4939 u86 86),Z711,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3575,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z917,(R (R Z5175 u42 42) u106 106),Z917,Z917⟩,⟨(R (R u102 Z1974 102) u104 104),Z6416,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R Z2884 u24 24)⟩,⟨⟨(R Z400 u88 88),Z3767,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1289 26),(R (R Z5636 u42 42) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u100 Z2273 100),Z6730,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3086⟩,⟨⟨Z581,Z4738,Z581,Z581⟩,⟨Z1494,(R (R Z5851 u42 42) u106 106),Z1494,Z1494⟩,⟨(R Z2505 u104 104),(R (R Z7317 u24 24) u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3217⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3393,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z731 15),Z5008,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1797 100),Z6276,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2733 113),Z7591,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3632,Z247,Z247⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z5361 u86 86),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z2027 u104 104),Z6516,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2943 113)⟩,⟨⟨(R u65 Z437 65),Z3829,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1362,Z5697,Z1362,Z1362⟩,⟨Z2314,Z6862,Z2314,Z2314⟩,Z3110⟩,⟨⟨Z606,Z4767,Z606,Z606⟩,⟨(R u26 Z1511 26),Z5968,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7492 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u63 Z3236 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z752 79),Z5052,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z6350 u24 24) u88 88),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2781,Z7686,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z291 102),Z3680,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1075 u81 81),(R (R (R Z5401 u42 42) u86 86) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2125,Z6588,Z2125,Z2125⟩,Z2992⟩,⟨⟨(R Z506 u90 90),Z3875,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1397 26),Z5747,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6958 u24 24) u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u15 Z633 15),Z4832,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1549 u90 90),Z6040,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7509 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3527,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u79 Z785 79),Z5134,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,(R (R Z6384 u24 24) u88 88),Z1911,Z1911⟩,(R u127 Z2846 127)⟩,⟨⟨(R u79 Z343 79),Z3729,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R (R Z5490 u42 42) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2224,Z6656,Z2224,Z2224⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z543 79),(R Z4309 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1438 84),Z5834,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7092 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3195⟩,⟨⟨Z689,(R (R Z4884 u42 42) u106 106),Z689,Z689⟩,⟨(R Z1630 u24 24),Z6095,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z7526 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z716,(R Z4949 u86 86),Z716,Z716⟩,⟨(R (R Z1735 u36 36) u38 38),Z6236,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R (R Z7556 u24 24) u88 88),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3591,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z949 84),Z5192,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1978,Z6460,Z1978,Z1978⟩,(R Z2907 u88 88)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3794,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1295 26),Z5650,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u100 Z2285 100),(R (R Z6793 u24 24) u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3093⟩,⟨⟨Z588,Z4747,Z588,Z588⟩,⟨Z1499,Z5855,Z1499,Z1499⟩,⟨(R u49 Z2516 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3221⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z737 15),Z5032,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R (R Z6296 u24 24) u88 88),Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z7634,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z259,Z3639,Z259,Z259⟩,⟨Z1025,(R Z5367 u86 86),Z1025,Z1025⟩,⟨Z2040,Z6536,Z2040,Z2040⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z447 65),Z3847,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5728,Z1370,Z1370⟩,⟨Z2326,(R (R Z6918 u24 24) u88 88),Z2326,Z2326⟩,Z3116⟩,⟨⟨Z612,(R Z4788 u86 86),Z612,Z612⟩,⟨Z1515,Z5980,Z1515,Z1515⟩,⟨(R u49 Z2544 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z757 79),(R Z5077 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z6358 u24 24) u88 88),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u102 Z2791 102),Z7696,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3690,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1096,(R Z5412 u86 86),Z1096,Z1096⟩,⟨(R Z2134 u106 106),Z6600,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R (R Z3014 u90 90) u106 106)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3881,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1404,Z5752,Z1404,Z1404⟩,⟨(R u102 Z2383 102),(R Z7021 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4842 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6048 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3533,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u79 Z789 79),Z5140,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1956 102),(R (R Z6392 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z2852 127)⟩,⟨⟨Z353,Z3745,Z353,Z353⟩,⟨Z1181,Z5504,Z1181,Z1181⟩,⟨Z2237,Z6672,Z2237,Z2237⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z551 79),Z4537,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R (R Z5839 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2454,(R Z7121 u104 104),Z2454,Z2454⟩,Z3200⟩,⟨⟨Z693,(R (R Z4888 u42 42) u106 106),Z693,Z693⟩,⟨(R Z1653 u88 88),Z6108,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2658,(R (R Z7530 u24 24) u88 88),Z2658,Z2658⟩,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z720,Z4983,Z720,Z720⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6244,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R (R Z7561 u24 24) u88 88),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3613,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z969 u81 81),(R (R (R Z5345 u42 42) u86 86) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1999,Z6476,Z1999,Z1999⟩,(R (R Z2911 u88 88) u104 104)⟩,⟨⟨(R u1 Z411 1),Z3810,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1304 26),Z5660,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2291 u106 106),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3097⟩,⟨⟨Z593,(R Z4752 u86 86),Z593,Z593⟩,⟨Z1503,Z5870,Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3425,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z744 79),(R (R Z5037 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1848 100),Z6316,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2757,Z7640,Z2757,Z2757⟩⟩,⟨⟨(R Z270 u38 38),Z3645,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1046,(R Z5372 u86 86),Z1046,Z1046⟩,⟨(R (R Z2056 u36 36) u38 38),Z6556,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z2961⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1382,(R (R Z5733 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2345,(R (R Z6948 u24 24) u88 88),Z2345,Z2345⟩,Z3121⟩,⟨⟨Z616,(R Z4794 u86 86),Z616,Z616⟩,⟨(R u26 Z1519 26),Z5996,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2568 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z761 15),(R Z5085 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),(R (R Z6364 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z7766,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3701,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5417 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2193,Z6616,Z2193,Z2193⟩,Z3018⟩,⟨⟨(R u15 Z517 15),Z3886,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1413,(R (R Z5820 u42 42) u106 106),Z1413,Z1413⟩,⟨Z2390,(R (R Z7082 u24 24) u88 88),Z2390,Z2390⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z658 79),Z4855,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6062,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R (R Z7517 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3540,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u79 Z793 79),Z5146,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1960 102),(R (R Z6396 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2862⟩,⟨⟨Z364,Z3758,Z364,Z364⟩,⟨Z1254,Z5605,Z1254,Z1254⟩,⟨Z2242,Z6695,Z2242,Z2242⟩,(R u127 Z3063 127)⟩,⟨⟨Z562,(R (R Z4657 u42 42) u106 106),Z562,Z562⟩,⟨Z1471,(R (R Z5843 u42 42) u106 106),Z1471,Z1471⟩,⟨Z2477,(R (R Z7307 u24 24) u88 88),Z2477,Z2477⟩,Z3209⟩,⟨⟨Z697,Z4902,Z697,Z697⟩,⟨(R Z1657 u88 88),Z6120,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7538 u24 24) u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z726 15),Z4989,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),Z6260,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1004 84),(R Z5355 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2016,Z6500,Z2016,Z2016⟩,(R u49 Z2921 49)⟩,⟨⟨(R u1 Z423 1),Z3817,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z5689 u42 42) u106 106),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2302,(R (R Z6804 u24 24) u88 88),Z2302,Z2302⟩,Z3106⟩,⟨⟨Z602,(R (R Z4761 u42 42) u106 106),Z602,Z602⟩,⟨(R u26 Z1507 26),Z5934,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2530 113),Z7467,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z748 79),(R (R Z5041 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1858 100),Z6332,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2771,Z7659,Z2771,Z2771⟩⟩,⟨⟨(R u102 Z282 102),Z3663,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5397 u42 42) u86 86) u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2107 u42 42),Z6572,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u26 Z2972 26)⟩,⟨⟨(R u26 Z471 26),Z3866,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1392,(R (R Z5737 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2352,(R (R Z6954 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3125 63)⟩,⟨⟨(R u15 Z621 15),(R Z4798 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z6024,Z1536,Z1536⟩,⟨(R u113 Z2572 113),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨Z139,Z3506,Z139,Z139⟩,⟨(R u15 Z765 15),(R (R Z5120 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z2834 127)⟩,⟨⟨(R u79 Z334 79),Z3722,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1167,Z5460,Z1167,Z1167⟩,⟨Z2214,(R Z6632 u104 104),Z2214,Z2214⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z530 15),(R Z4267 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u84 Z1428 84),Z5828,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7087 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3177⟩,⟨⟨Z676,(R (R Z4876 u42 42) u106 106),Z676,Z676⟩,⟨Z1606,Z6080,Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3564,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5169,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1970 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2873⟩,⟨⟨(R Z377 u24 24),Z3762,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5632 u42 42) u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2261,Z6710,Z2261,Z2261⟩,Z3079⟩,⟨⟨Z574,(R (R Z4663 u42 42) u106 106),Z574,Z574⟩,⟨Z1481,(R (R Z5847 u42 42) u106 106),Z1481,Z1481⟩,⟨(R Z2501 u104 104),(R (R Z7311 u24 24) u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3213⟩,⟨⟨Z705,(R (R Z4914 u42 42) u106 106),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2681 100),(R (R Z7545 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z712,(R Z4941 u86 86),Z712,Z712⟩,⟨Z1712,Z6163,Z1712,Z1712⟩,⟨(R u84 Z2686 84),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z194,Z3578,Z194,Z194⟩,⟨(R Z940 u20 20),(R (R Z5176 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1975 102),Z6448,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2885 u24 24)⟩,⟨⟨(R Z401 u104 104),Z3773,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1291 26),(R (R Z5637 u42 42) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u100 Z2276 100),(R (R Z6734 u24 24) u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3087⟩,⟨⟨Z585,Z4740,Z585,Z585⟩,⟨Z1495,(R (R Z5852 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u49 Z2509 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3218⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3394,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z732 15),Z5009,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1798 100),Z6280,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2738 113),Z7594,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3633,Z249,Z249⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5362 u86 86),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R Z2028 u104 104),Z6520,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2946 113)⟩,⟨⟨(R u65 Z440 65),Z3830,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z5700,Z1364,Z1364⟩,⟨Z2317,(R Z6868 u104 104),Z2317,Z2317⟩,Z3111⟩,⟨⟨Z607,(R Z4784 u86 86),Z607,Z607⟩,⟨(R u26 Z1512 26),Z5972,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2541,(R (R Z7493 u24 24) u88 88),Z2541,Z2541⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z753 79),Z5054,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z6352 u24 24) u88 88),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u102 Z2782 102),Z7687,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3683,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1084,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1084,Z1084⟩,⟨(R Z2130 u106 106),Z6594,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3002⟩,⟨⟨(R Z507 u106 106),Z3877,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u26 Z1398 26),Z5748,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2376 102),Z6981,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z634 15),Z4834,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1550 u86 86),Z6042,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7510 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3528,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u79 Z786 79),Z5135,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,(R (R Z6388 u24 24) u88 88),Z1913,Z1913⟩,(R u127 Z2847 127)⟩,⟨⟨(R u79 Z344 79),Z3733,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),(R (R Z5491 u42 42) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6660,Z2229,Z2229⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z544 79),(R Z4311 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1439,Z5835,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7093 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3196⟩,⟨⟨Z690,(R (R Z4885 u42 42) u106 106),Z690,Z690⟩,⟨(R Z1631 u24 24),Z6096,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,(R (R Z7527 u24 24) u88 88),Z2645,Z2645⟩,(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z717,(R Z4950 u86 86),Z717,Z717⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6237 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u100 Z2690 100),(R (R Z7558 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3594,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5320 u42 42) u86 86) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1980,(R Z6468 u104 104),Z1980,Z1980⟩,(R (R Z2908 u88 88) u104 104)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3797,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),Z5655,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u100 Z2286 100),(R (R Z6794 u24 24) u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3094⟩,⟨⟨Z589,Z4748,Z589,Z589⟩,⟨Z1500,Z5863,Z1500,Z1500⟩,⟨(R u49 Z2517 49),(R (R Z7400 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3222⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z741 15),Z5033,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z6304,Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z7636 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3641,Z261,Z261⟩,⟨Z1027,(R Z5369 u86 86),Z1027,Z1027⟩,⟨Z2050,(R Z6544 u104 104),Z2050,Z2050⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z449 65),Z3848,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z5729,Z1371,Z1371⟩,⟨Z2342,(R (R Z6932 u24 24) u88 88),Z2342,Z2342⟩,Z3118⟩,⟨⟨Z613,(R Z4791 u86 86),Z613,Z613⟩,⟨Z1516,Z5984,Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3242 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z758,(R Z5080 u86 86),Z758,Z758⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z6360 u24 24) u88 88),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u102 Z2793 102),(R Z7717 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3691,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5413 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2135,(R Z6604 u104 104),Z2135,Z2135⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3882,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1406 26),(R (R Z5817 u42 42) u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2384,Z7035,Z2384,Z2384⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z648 79),Z4848,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6054,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3536,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u79 Z790 79),(R (R Z5141 u42 42) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1957 102),(R (R Z6393 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2855⟩,⟨⟨Z354,Z3746,Z354,Z354⟩,⟨Z1235,Z5600,Z1235,Z1235⟩,⟨Z2238,Z6676,Z2238,Z2238⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z555 79),Z4539,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1467,(R (R Z5840 u42 42) u106 106),Z1467,Z1467⟩,⟨Z2465,(R Z7157 u104 104),Z2465,Z2465⟩,Z3201⟩,⟨⟨Z694,Z4899,Z694,Z694⟩,⟨(R Z1654 u88 88),Z6112,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R (R Z7532 u24 24) u88 88) u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z721,(R (R Z4984 u42 42) u106 106),Z721,Z721⟩,⟨Z1765,Z6248,Z1765,Z1765⟩,⟨Z2700,(R (R Z7562 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z5346 u86 86),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2001,Z6488,Z2001,Z2001⟩,Z2912⟩,⟨⟨(R u1 Z414 1),Z3811,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1307 26),Z5661,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2295,(R (R Z6801 u24 24) u88 88),Z2295,Z2295⟩,Z3099⟩,⟨⟨Z594,Z4756,Z594,Z594⟩,⟨Z1504,Z5872,Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3226⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3432,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z745 79),(R (R Z5038 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1852 100),Z6320,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2764,Z7641,Z2764,Z2764⟩⟩,⟨⟨(R Z272 u38 38),Z3647,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1048,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1048,Z1048⟩,⟨Z2083,Z6562,Z2083,Z2083⟩,Z2965⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1388,(R (R Z5734 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2347,(R (R Z6949 u24 24) u88 88),Z2347,Z2347⟩,Z3122⟩,⟨⟨Z617,(R Z4795 u86 86),Z617,Z617⟩,⟨Z1520,Z6008,Z1520,Z1520⟩,⟨(R u113 Z2569 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z762 15),(R Z5086 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R (R Z6366 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z7767,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3703,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1129,(R (R Z5436 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2210,Z6622,Z2210,Z2210⟩,(R u63 Z3019 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z4023 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1425 84),(R (R Z5821 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u102 Z2394 102),(R (R Z7083 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z659 79),Z4856,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6068,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3542,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u79 Z794 79),Z5147,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1967 102),(R (R Z6397 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2865⟩,⟨⟨Z366,Z3759,Z366,Z366⟩,⟨Z1273,Z5606,Z1273,Z1273⟩,⟨Z2248,Z6696,Z2248,Z2248⟩,Z3068⟩,⟨⟨Z565,(R (R Z4659 u42 42) u106 106),Z565,Z565⟩,⟨Z1478,(R (R Z5844 u42 42) u106 106),Z1478,Z1478⟩,⟨Z2478,(R (R Z7308 u24 24) u88 88),Z2478,Z2478⟩,Z3210⟩,⟨⟨Z702,Z4903,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6124,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,(R (R Z7540 u24 24) u88 88),Z2678,Z2678⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3378,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z727 15),(R (R Z4995 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),Z6264,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z5356 u42 42) u86 86) u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2019,Z6504,Z2019,Z2019⟩,(R u49 Z2929 49)⟩,⟨⟨(R u1 Z424 1),Z3823,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z5690 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2303,(R (R Z6805 u24 24) u88 88),Z2303,Z2303⟩,Z3107⟩,⟨⟨Z603,Z4764,Z603,Z603⟩,⟨Z1508,Z5954,Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨(R u79 Z749 79),Z5042,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1859 100),Z6336,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2774 u38 38),(R Z7672 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z284,Z3665,Z284,Z284⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5398 u42 42) u86 86) u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2108 u42 42),(R Z6576 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u26 Z2978 26)⟩,⟨⟨(R Z481 u42 42),Z3868,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1393,Z5738,Z1393,Z1393⟩,⟨Z2358,(R (R Z6955 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3126 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z4806 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1542,Z6028,Z1542,Z1542⟩,⟨(R u113 Z2573 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨(R u15 Z766 15),Z5127,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z2837 127)⟩,⟨⟨(R u79 Z335 79),Z3724,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1168,(R (R Z5481 u42 42) u106 106),Z1168,Z1168⟩,⟨Z2217,(R Z6636 u104 104),Z2217,Z2217⟩,(R u63 Z3031 63)⟩,⟨⟨(R u15 Z531 15),(R Z4269 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1429 84),Z5829,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3185⟩,⟨⟨Z678,Z4881,Z678,Z678⟩,⟨(R Z1627 u24 24),Z6084,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3566,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5172 u42 42) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6408,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R Z2881 u24 24)⟩,⟨⟨(R Z378 u24 24),Z3763,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5633 u42 42) u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6712,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3080⟩,⟨⟨Z576,(R (R Z4665 u42 42) u106 106),Z576,Z576⟩,⟨Z1482,(R (R Z5848 u42 42) u106 106),Z1482,Z1482⟩,⟨(R Z2502 u104 104),(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3214⟩,⟨⟨Z706,Z4917,Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6144 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2682 84),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3326,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z714,(R (R (R Z4945 u42 42) u86 86) u106 106),Z714,Z714⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6164,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u100 Z2687 100),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z199 1),Z3579,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z941 u20 20),(R (R Z5177 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6452,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z2886⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3774,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1292 26),Z5643,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u100 Z2277 100),(R (R Z6765 u24 24) u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3091⟩,⟨⟨Z586,Z4743,Z586,Z586⟩,⟨Z1496,Z5853,Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z734 15),Z5010,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1799 100),Z6288,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2739 113),Z7596,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z250,Z3635,Z250,Z250⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5365 u86 86),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2038,Z6528,Z2038,Z2038⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z441 65),Z3831,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,Z5707,Z1366,Z1366⟩,⟨Z2318,(R (R Z6887 u24 24) u88 88),Z2318,Z2318⟩,Z3112⟩,⟨⟨Z610,(R Z4786 u86 86),Z610,Z610⟩,⟨(R u26 Z1513 26),(R (R Z5974 u24 24) u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2542 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u79 Z754 79),Z5056,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6354 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u102 Z2787 102),Z7694,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3686,Z300,Z300⟩,⟨Z1085,(R Z5407 u86 86),Z1085,Z1085⟩,⟨(R Z2131 u106 106),Z6595,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3012 u106 106)⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3879,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1400,Z5749,Z1400,Z1400⟩,⟨Z2377,Z7008,Z2377,Z2377⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z645 79),Z4836,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z6045 u24 24) u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2594,(R (R Z7511 u24 24) u88 88),Z2594,Z2594⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3530,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u79 Z787 79),Z5136,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R (R Z6390 u24 24) u88 88),Z1923,Z1923⟩,(R u127 Z2849 127)⟩,⟨⟨(R u79 Z346 79),Z3735,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),(R (R Z5492 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2230,Z6667,Z2230,Z2230⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z4341 u42 42) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1440 84),Z5836,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7094 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3197⟩,⟨⟨Z691,(R (R Z4886 u42 42) u106 106),Z691,Z691⟩,⟨Z1644,Z6098,Z1644,Z1644⟩,⟨Z2647,(R (R Z7528 u24 24) u88 88),Z2647,Z2647⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z718,(R (R Z4959 u42 42) u106 106),Z718,Z718⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6238 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u84 Z2691 84),(R (R Z7559 u24 24) u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3595,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z952 84),(R Z5323 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1981,Z6472,Z1981,Z1981⟩,(R (R Z2909 u88 88) u104 104)⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨(R u26 Z1300 26),(R (R Z5656 u42 42) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2287,(R (R Z6795 u24 24) u88 88),Z2287,Z2287⟩,Z3095⟩,⟨⟨Z590,Z4749,Z590,Z590⟩,⟨(R u26 Z1501 26),Z5864,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2518 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3223⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z742 79),Z5034,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1846 100),Z6308,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2753,Z7637,Z2753,Z2753⟩⟩,⟨⟨Z264,Z3642,Z264,Z264⟩,⟨Z1037,(R Z5370 u86 86),Z1037,Z1037⟩,⟨(R (R Z2051 u36 36) u38 38),Z6548,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,Z5730,Z1375,Z1375⟩,⟨Z2343,(R (R Z6946 u24 24) u88 88),Z2343,Z2343⟩,Z3119⟩,⟨⟨Z614,(R (R (R Z4792 u42 42) u86 86) u106 106),Z614,Z614⟩,⟨(R u26 Z1517 26),Z5988,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2547 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u15 Z759 15),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R (R Z6362 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u102 Z2796 102),Z7728,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3697,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5414 u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2189,Z6608,Z2189,Z2189⟩,(R (R Z3016 u90 90) u106 106)⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R u26 Z1407 26),(R (R Z5818 u42 42) u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2388 102),(R (R Z7054 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z656 79),Z4851,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6056,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3538,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u79 Z791 79),Z5144,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1958 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z2859⟩,⟨⟨Z357,Z3749,Z357,Z357⟩,⟨(R u26 Z1236 26),(R (R Z5601 u42 42) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2240,Z6683,Z2240,Z2240⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z4621 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1468,(R (R Z5841 u42 42) u106 106),Z1468,Z1468⟩,⟨Z2468,Z7163,Z2468,Z2468⟩,Z3203⟩,⟨⟨Z695,Z4900,Z695,Z695⟩,⟨Z1655,(R (R Z6114 u24 24) u88 88),Z1655,Z1655⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7536 u24 24) u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,Z4987,Z722,Z722⟩,⟨Z1782,Z6252,Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z5348 u86 86),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2002,Z6492,Z2002,Z2002⟩,(R u49 Z2917 49)⟩,⟨⟨(R u1 Z415 1),Z3813,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5684,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2300,(R (R Z6802 u24 24) u88 88),Z2300,Z2300⟩,Z3100⟩,⟨⟨Z595,Z4757,Z595,Z595⟩,⟨(R u26 Z1505 26),Z5890,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2527 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3227⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z746 79),(R (R Z5039 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1853 100),(R Z6324 u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2766,Z7642,Z2766,Z2766⟩⟩,⟨⟨Z275,Z3649,Z275,Z275⟩,⟨Z1049,(R Z5393 u86 86),Z1049,Z1049⟩,⟨Z2096,Z6566,Z2096,Z2096⟩,Z2966⟩,⟨⟨Z460,Z3863,Z460,Z460⟩,⟨Z1389,(R (R Z5735 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2348,(R (R Z6950 u24 24) u88 88),Z2348,Z2348⟩,Z3123⟩,⟨⟨Z618,(R Z4796 u86 86),Z618,Z618⟩,⟨Z1529,Z6012,Z1529,Z1529⟩,⟨(R u113 Z2570 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z763 15),(R Z5087 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),(R (R Z6370 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z7768,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3716,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1153 u24 24),(R (R Z5447 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2211,Z6623,Z2211,Z2211⟩,(R u63 Z3023 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z4096 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1426,(R (R Z5822 u42 42) u106 106),Z1426,Z1426⟩,⟨(R Z2397 u106 106),(R (R Z7084 u24 24) u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z660 79),Z4857,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6072,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3543,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z810,(R (R Z5165 u42 42) u106 106),Z810,Z810⟩,⟨(R u102 Z1968 102),(R (R Z6398 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2870⟩,⟨⟨(R Z374 u24 24),Z3760,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1274,(R (R Z5625 u42 42) u106 106),Z1274,Z1274⟩,⟨Z2249,Z6700,Z2249,Z2249⟩,Z3071⟩,⟨⟨Z567,(R (R Z4660 u42 42) u106 106),Z567,Z567⟩,⟨Z1479,(R (R Z5845 u42 42) u106 106),Z1479,Z1479⟩,⟨Z2479,(R (R Z7309 u24 24) u88 88),Z2479,Z2479⟩,Z3211⟩,⟨⟨Z703,Z4909,Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2679 100),(R (R Z7543 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨(R u15 Z728 15),Z5004,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),(R Z6268 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),Z7567,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1006 84),(R Z5357 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2024 u104 104),(R Z6508 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u49 Z2932 49)⟩,⟨⟨(R u1 Z426 1),Z3826,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5691 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2304,Z6828,Z2304,Z2304⟩,Z3108⟩,⟨⟨Z604,Z4765,Z604,Z604⟩,⟨Z1509,Z5956,Z1509,Z1509⟩,⟨(R u113 Z2534 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z750 79),Z5047,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1860 100),Z6342,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2776 u38 38),Z7683,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3668,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5399 u42 42) u86 86) u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2121,Z6580,Z2121,Z2121⟩,(R u26 Z2983 26)⟩,⟨⟨Z486,Z3873,Z486,Z486⟩,⟨Z1394,Z5739,Z1394,Z1394⟩,⟨Z2364,(R (R Z6956 u24 24) u88 88),Z2364,Z2364⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z630 15),Z4827,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6030,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7507 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z146,Z3521,Z146,Z146⟩,⟨(R u15 Z767 15),Z5130,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z2840 127)⟩,⟨⟨(R u79 Z340 79),Z3725,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1171,(R (R Z5488 u42 42) u106 106),Z1171,Z1171⟩,⟨Z2219,(R Z6640 u104 104),Z2219,Z2219⟩,(R u63 Z3036 63)⟩,⟨⟨Z536,(R Z4271 u86 86),Z536,Z536⟩,⟨Z1430,Z5832,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7090 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3191⟩,⟨⟨Z682,Z4882,Z682,Z682⟩,⟨(R Z1628 u24 24),Z6088,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3572,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z5173 u42 42) u106 106),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6410,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R Z2882 u24 24)⟩,⟨⟨(R Z379 u24 24),Z3764,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5634 u42 42) u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6717 u24 24) u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3082⟩,⟨⟨Z579,Z4733,Z579,Z579⟩,⟨Z1491,(R (R Z5849 u42 42) u106 106),Z1491,Z1491⟩,⟨Z2503,(R (R Z7315 u24 24) u88 88),Z2503,Z2503⟩,Z3215⟩,⟨⟨Z708,Z4919,Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z715,(R Z4948 u86 86),Z715,Z715⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6168,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2688 84),(R (R Z7555 u24 24) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3589,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z948 84),Z5187,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,Z6456,Z1977,Z1977⟩,(R Z2906 u104 104)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3793,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1294 26),Z5648,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2278,(R (R Z6779 u24 24) u88 88),Z2278,Z2278⟩,Z3092⟩,⟨⟨Z587,(R (R Z4744 u42 42) u106 106),Z587,Z587⟩,⟨Z1497,Z5854,Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R (R Z7398 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3220⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3397,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z735 15),(R (R Z5029 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1800 100),Z6292,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),(R Z7617 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3637,Z258,Z258⟩,⟨Z1023,(R (R (R Z5366 u42 42) u86 86) u106 106),Z1023,Z1023⟩,⟨Z2039,Z6532,Z2039,Z2039⟩,(R u113 Z2952 113)⟩,⟨⟨(R u65 Z446 65),Z3832,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z5725 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2319,Z6889,Z2319,Z2319⟩,Z3113⟩,⟨⟨Z611,(R Z4787 u86 86),Z611,Z611⟩,⟨Z1514,(R (R Z5976 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u49 Z2543 49),(R (R Z7496 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3239 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z755 79),(R Z5076 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1868 100),(R (R Z6356 u24 24) u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2790,Z7695,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z302 15),Z3688,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1086,(R Z5411 u86 86),Z1086,Z1086⟩,⟨(R Z2133 u106 106),Z6596,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3013 u90 90)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3880,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1401,Z5750,Z1401,Z1401⟩,⟨(R u102 Z2382 102),Z7015,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z646 79),Z4837,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z6046 u24 24) u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2595 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3531,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u79 Z788 79),Z5137,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1955 102),(R (R Z6391 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z2850 127)⟩,⟨⟨Z349,Z3739,Z349,Z349⟩,⟨(R Z1180 u88 88),(R (R Z5493 u42 42) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2236,Z6668,Z2236,Z2236⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z4343 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1443 u90 90),(R (R Z5838 u42 42) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7100 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3199⟩,⟨⟨Z692,(R (R Z4887 u42 42) u106 106),Z692,Z692⟩,⟨Z1645,Z6100,Z1645,Z1645⟩,⟨Z2652,(R (R Z7529 u24 24) u88 88),Z2652,Z2652⟩,(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z719,Z4980,Z719,Z719⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z6240 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R (R Z7560 u24 24) u88 88),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z960,(R Z5341 u86 86),Z960,Z960⟩,⟨Z1998,Z6474,Z1998,Z1998⟩,(R (R Z2910 u88 88) u104 104)⟩,⟨⟨(R u1 Z408 1),Z3800,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1301 26),Z5659,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u100 Z2288 100),(R (R Z6796 u24 24) u88 88),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3096⟩,⟨⟨Z591,Z4750,Z591,Z591⟩,⟨Z1502,Z5869,Z1502,Z1502⟩,⟨(R u49 Z2524 49),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3224⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3420,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z743 79),(R (R Z5036 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1847 100),Z6312,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2755,Z7639,Z2755,Z2755⟩⟩,⟨⟨(R Z269 u38 38),Z3644,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1038,(R Z5371 u86 86),Z1038,Z1038⟩,⟨(R (R Z2052 u36 36) u38 38),Z6552,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z452 65),Z3858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R (R Z5732 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2344,(R (R Z6947 u24 24) u88 88),Z2344,Z2344⟩,Z3120⟩,⟨⟨Z615,(R Z4793 u86 86),Z615,Z615⟩,⟨(R u26 Z1518 26),Z5992,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2549 49),(R (R Z7500 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z760 15),(R Z5084 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,(R (R Z6363 u24 24) u88 88),Z1885,Z1885⟩,⟨(R Z2801 u86 86),Z7760,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z317 15),Z3699,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1100 u24 24),(R Z5415 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2191,Z6612,Z2191,Z2191⟩,(R (R Z3017 u90 90) u106 106)⟩,⟨⟨(R u15 Z513 15),Z3885,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1410 26),(R (R Z5819 u42 42) u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2389 102),(R (R Z7068 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z4852 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6060,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3539,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u79 Z792 79),Z5145,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1959 102),(R (R Z6395 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2860⟩,⟨⟨Z360,Z3756,Z360,Z360⟩,⟨(R u26 Z1239 26),Z5604,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2241,Z6684,Z2241,Z2241⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z557 79),Z4637,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R (R Z5842 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2476,(R (R Z7293 u24 24) u88 88),Z2476,Z2476⟩,Z3208⟩,⟨⟨Z696,Z4901,Z696,Z696⟩,⟨(R Z1656 u88 88),(R (R Z6116 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7537 u24 24) u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z723,Z4988,Z723,Z723⟩,⟨Z1783,Z6256,Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z5350 u86 86),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2015,Z6496,Z2015,Z2015⟩,(R u49 Z2920 49)⟩,⟨⟨(R u1 Z421 1),Z3816,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1311 26),(R (R Z5688 u42 42) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2301,(R (R Z6803 u24 24) u88 88),Z2301,Z2301⟩,Z3101⟩,⟨⟨Z601,Z4760,Z601,Z601⟩,⟨(R u26 Z1506 26),Z5918,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2528 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3228⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3434,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z747 79),(R (R Z5040 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1854 100),Z6328,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2768,Z7651,Z2768,Z2768⟩⟩,⟨⟨(R u102 Z277 102),Z3661,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1063,(R Z5394 u86 86),Z1063,Z1063⟩,⟨(R Z2104 u42 42),Z6568,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u26 Z2969 26)⟩,⟨⟨(R u26 Z462 26),Z3864,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1390,(R (R Z5736 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2351,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2351,Z2351⟩,Z3124⟩,⟨⟨(R u15 Z619 15),(R Z4797 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1530,Z6016,Z1530,Z1530⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7504 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u15 Z764 15),(R (R Z5095 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),Z7852,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1154 u24 24),(R (R Z5457 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2212,Z6624,Z2212,Z2212⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z525 15),(R Z4265 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1427,Z5825,Z1427,Z1427⟩,⟨Z2401,(R (R Z7085 u24 24) u88 88),Z2401,Z2401⟩,Z3175⟩,⟨⟨Z671,Z4858,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6076 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3563,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5168,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1969 102),(R (R Z6399 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2871⟩,⟨⟨Z375,Z3761,Z375,Z375⟩,⟨Z1280,Z5630,Z1280,Z1280⟩,⟨Z2252,Z6702,Z2252,Z2252⟩,Z3073⟩,⟨⟨Z573,(R (R Z4661 u42 42) u106 106),Z573,Z573⟩,⟨Z1480,(R (R Z5846 u42 42) u106 106),Z1480,Z1480⟩,⟨Z2492,(R (R Z7310 u24 24) u88 88),Z2492,Z2492⟩,Z3212⟩,⟨⟨Z704,Z4910,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2680 84),(R (R Z7544 u24 24) u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z730 15),(R (R Z5005 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1796 100),Z6272,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2732 113),(R Z7581 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3620,Z244,Z244⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z5359 u86 86),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z2025 u104 104),Z6512,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2940 113)⟩,⟨⟨(R u65 Z434 65),Z3828,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,(R (R Z5692 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2313,Z6855,Z2313,Z2313⟩,Z3109⟩,⟨⟨Z605,Z4766,Z605,Z605⟩,⟨Z1510,Z5960,Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z751 79),Z5051,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1864 100),Z6348,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2778 u38 38),Z7684,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3670,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5400 u42 42) u86 86) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2122,Z6584,Z2122,Z2122⟩,(R Z2986 u42 42)⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,⟨(R u26 Z1395 26),Z5743,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6957 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z631 15),(R (R Z4831 u42 42) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6032,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z152,Z3524,Z152,Z152⟩,⟨(R u15 Z768 15),(R (R Z5131 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1906 102),(R (R Z6380 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z2841 127)⟩,⟨⟨(R u79 Z341 79),Z3726,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1174,(R (R Z5489 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2223,(R Z6646 u104 104),Z2223,Z2223⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z539 79),(R Z4295 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1437 84),Z5833,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7091 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3194⟩,⟨⟨Z688,(R (R Z4883 u42 42) u106 106),Z688,Z688⟩,⟨Z1629,Z6090,Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3574,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5174 u42 42) u106 106),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6412,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R Z2883 u24 24)⟩,⟨⟨Z380,Z3765,Z380,Z380⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5635 u42 42) u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6721,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3085⟩,⟨⟨Z580,(R Z4735 u86 86),Z580,Z580⟩,⟨Z1492,(R (R Z5850 u42 42) u106 106),Z1492,Z1492⟩,⟨(R Z2504 u104 104),(R (R Z7316 u24 24) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3216⟩,⟨⟨Z709,(R Z4937 u86 86),Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6152,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2684,Z2684⟩,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29850 ok29850)
