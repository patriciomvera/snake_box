import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 1044956072647655516) (lf 57349)) (node (lf 12886220956) (lf 117655261069347) (lf 945847186716229670) (lf 12886220956)) (node (lf 15503909063) (lf 1135007172930797622) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 860290892316508172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92368171745412) (lf 3342685) (lf 9002839845076273135624) (lf 92368171745412)) (node (lf 1433647) (lf 100062001020944) (lf 1098993765584617520) (lf 1433647)) (node (lf 133605092909203) (lf 119858310938714) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754148) (lf 14965669924) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12013756563) (lf 10939383824) (lf 882786895388770324) (lf 12013756563)) (node (lf 30239992635415) (lf 11543511064) (lf 8707809066472044118084) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 864793390553235514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1044957720505810986) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 100067102187574) (lf 9003001981259928535060) (lf 51129237069837)) (node (lf 68723570860061) (lf 94568469757980) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 117655261151318) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1098983324787834936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3522875) (lf 630578717843881992) (lf 1335435)) (node (lf 127005338443943) (lf 95660598820880) (lf 990885382684278826) (lf 127005338443943)) (node (lf 50033081278475) (lf 11274977358) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 1044912086343999500) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3211625) (lf 9003074032256896827400) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 119852807913488) (lf 9002857882564526833714) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 7084387489496965791790) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 115455096930340) (lf 16577650871) (lf 16577650871))) (node (node (lf 10470203538) (lf 100066497314840) (lf 846758097833033748) (lf 10470203538)) (node (lf 9076653869361651925158) (lf 100063074762776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105181121531399715726983196) (lf 105559559356480) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445872513900345000124) (lf 111057050353712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638229) (lf 95663149309998) (lf 120952453464100) (lf 103914654638229)) (node (lf 1135012671898730668) (lf 7896044218846057807900) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047274567) (lf 134155384815679) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 909834889686761540) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 8117233999950018412552) (lf 13221568645)) (node (lf 127555698237606) (lf 85767544340496) (lf 990889780730806320) (lf 127555698237606)) (node (lf 15906611403) (lf 138549740404848) (lf 15906611403) (lf 15906611403)) (node (lf 1990771) (lf 1004400583371014164) (lf 1990771) (lf 1990771))) (node (node (lf 11611119757) (lf 3277173) (lf 801717702841729036) (lf 11611119757)) (node (lf 837769598262853778) (lf 94568469200920) (lf 9003056040948131495986) (lf 837769598262853778)) (node (lf 5839052823) (lf 1116988373153251374) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410315284712) (lf 122606686961702) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 963870385950048390) (lf 138549404860440) (lf 9002812830075578630164) (lf 963870385950048390)) (node (lf 136901614297257) (lf 6443089944) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321697) (lf 1135012667536048192) (lf 6510321697) (lf 6510321697)) (node (lf 2105583) (lf 860288695843356722) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 102265520914490) (lf 990893079265738788) (lf 221207)) (node (lf 96718788228421268288176160) (lf 85768350105628) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66528037642343) (lf 1004410478170505224) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 1099000917779185732) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 846751500763267080) (lf 13355786375)) (node (lf 129205167055019) (lf 100067101294608) (lf 1044938474622779440) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 105564659777600) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 1004418175557320724) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175837705) (lf 3408255) (lf 8560136003903971360780) (lf 26939175837705)) (node (lf 4094107669) (lf 105564391079960) (lf 9003074058645175894072) (lf 4094107669)) (node (lf 8120967193) (lf 864791191529979958) (lf 8120967193) (lf 8120967193)) (node (lf 16980598971) (lf 1062972118746890278) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127827) (lf 95668787241006) (lf 7305793440084505690132) (lf 6107127827)) (node (lf 138001394393267) (lf 1135026961187029016) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 117655261069396) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 1062954527366152242) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 10939662414) (lf 1098987168514752548) (lf 1826967)) (node (lf 1728707) (lf 11544100948) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 1099000913752653832) (lf 8255283307) (lf 8255283307)) (node (lf 3211559) (lf 1004423676739420234) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548869) (lf 3424565) (lf 1062972122370768988) (lf 548869)) (node (lf 352291) (lf 119857707090010) (lf 9002812839971183280166) (lf 352291)) (node (lf 15637995717) (lf 981886984623177786) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314408036) (lf 882782499154460684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3440993) (lf 8117414143935113560072) (lf 2885787659)) (node (lf 61026049810471) (lf 102260219002896) (lf 1099005860212703280) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 136350985551968) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 122607894986788) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 10939662352) (lf 990873288056274964) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 819750793317302296) (lf 9003002007648207601732) (lf 93694038668630720082395158)) (node (lf 53332555817045) (lf 981886979388637242) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245757) (lf 101159298072624) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 11544059988) (lf 91262686642212) (lf 51131384569869)) (node (lf 8389107741) (lf 7084333436405832597532) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 119854284406874) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 1004410481660166204) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3440961) (lf 7231754255613330292744) (lf 872488965)) (node (lf 127005875364007) (lf 5637341200) (lf 6936804527508742930474) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 119858042454100) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 1098983321835044876) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 3342697) (lf 7231790286609372577804) (lf 15944059559941)) (node (lf 62126769446929) (lf 138546787287056) (lf 8707746006181656166450) (lf 62126769446929)) (node (lf 7852433477) (lf 837765195719196718) (lf 7852433477) (lf 7852433477)) (node (lf 8121131113) (lf 122610311200804) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237015) (lf 105557411520536) (lf 945837291111579668) (lf 1237015)) (node (lf 1515577) (lf 102261024309272) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 105560633147456) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 120959097602096) (lf 1056891) (lf 1056891))) (node (node (lf 103914386137229) (lf 95668451147822) (lf 828760191729549348) (lf 103914386137229)) (node (lf 532543) (lf 9297996768450533867548) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 666607518017028104) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 945863680263340100) (lf 3408145) (lf 3408145)))) (node (node (node (lf 882786900221427845) (lf 3342663) (lf 74770012209160) (lf 882786900221427845)) (node (lf 1400875) (lf 1134992876326060048) (lf 882806686598234160) (lf 1400875)) (node (lf 1941701) (lf 864786797510000686) (lf 1941701) (lf 1941701)) (node (lf 7986896979) (lf 860290892853379092) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 3408249) (lf 891789696731316236) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 864776894657298456) (lf 8560136028093227171896) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 9150548926545760272430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 1004403883113906214) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143619751945) (lf 819744752848519196) (lf 7748461254658811691028) (lf 18143619751945)) (node (lf 136352328261814) (lf 119852807913496) (lf 136352328261814) (lf 136352328261814)) (node (lf 942181) (lf 6443139150) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 882810542271004722) (lf 2056431) (lf 2056431))) (node (node (lf 778255) (lf 105564055650368) (lf 882808885621522468) (lf 778255)) (node (lf 869299194305118368) (lf 981870487116922908) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1621361844068098150) (lf 909801897895477256) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408159) (lf 945864779774967878) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 1098953083654111240) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 11543511056) (lf 945863679390810160) (lf 8633913990596238000266)) (node (lf 63227757764691) (lf 11543412814) (lf 63227757764691) (lf 63227757764691)) (node (lf 8389566579) (lf 1044916484390510612) (lf 8389566579) (lf 8389566579))) (node (node (lf 1204243) (lf 3539327) (lf 8707745985290935238668) (lf 1204243)) (node (lf 7852204053) (lf 119858042454040) (lf 8560172059089269456956) (lf 7852204053)) (node (lf 1794139) (lf 981884780365381686) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 93464864096298) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 105564391891008) (lf 8707745989688981749780) (lf 10537361547)) (node (lf 138001260109995) (lf 136347495825432) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 119854284357716) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 1004406083345154104) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 119852807913507) (lf 1044956066809085988) (lf 1318945)) (node (lf 1459221259480481796) (lf 138550009200764) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 105012755988492) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 1062960575552520266) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 1062977062656868447) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 136352529055840) (lf 8560172046994641551398) (lf 1466531)) (node (lf 15637995657) (lf 1135009371954053178) (lf 15637995657) (lf 15637995657)) (node (lf 1639378441600868452) (lf 909804096918732812) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9597722763) (lf 3539297) (lf 8117450172732132589576) (lf 9597722763)) (node (lf 96218744414351) (lf 105558753935376) (lf 8117396152626348228658) (lf 96218744414351)) (node (lf 5704933445) (lf 1135043457082949752) (lf 5704933445) (lf 5704933445)) (node (lf 16712130803) (lf 107758515421220) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 85766403489816) (lf 747678905225494548) (lf 46731190542357)) (node (lf 101717107957927) (lf 963865983540641816) (lf 9003056051943247773766) (lf 101717107957927)) (node (lf 51133398294557) (lf 981886979791339578) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 105015977410608) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663780156267462668) (lf 11544060016) (lf 846770192460890148) (lf 85837127663780156267462668)) (node (lf 103916399599773) (lf 9150368772665060474908) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638241477) (lf 136347495825504) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 990895278490615868) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 666607514862911496) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 7516389392) (lf 9002893906963499352106) (lf 8486285992611741450374)) (node (lf 1053962173196812426) (lf 138549740404820) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 122605478903828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206980094170578948) (lf 3309933) (lf 76969035464716) (lf 1206980094170578948)) (node (lf 3959873587) (lf 119853210615824) (lf 9002902918560800620594) (lf 3959873587)) (node (lf 51132995510293) (lf 7896071250339426730030) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 129755190755364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838675991) (lf 5637693464) (lf 1098959680723877908) (lf 5838675991)) (node (lf 35737953558553) (lf 105558753935384) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 963875880890449984) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 127550328922160) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 1135002774548742190) (lf 990889780730806308) (lf 6936696433977169445004)) (node (lf 1581247) (lf 864776896805077020) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 122604673597448) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 1044942878508122180) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 882780298319003656) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 102265856147472) (lf 990893079265738800) (lf 10994736874783047434250)) (node (lf 1941645) (lf 864791195556511798) (lf 1941645) (lf 1941645)) (node (lf 16577896691) (lf 882786897200971796) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3219847) (lf 7231925394598193938444) (lf 5301985295)) (node (lf 7852204083) (lf 85768349646872) (lf 7748515317645549535288) (lf 7852204083)) (node (lf 8120885333) (lf 1116988373153349678) (lf 8120885333) (lf 8120885333)) (node (lf 8389615707) (lf 1004411579695415334) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410057) (lf 85767544397852) (lf 9002839851673342902292) (lf 3825410057)) (node (lf 32439015923739) (lf 138546787287064) (lf 32439015923739) (lf 32439015923739)) (node (lf 843811) (lf 117654187327566) (lf 843811) (lf 843811)) (node (lf 2023647) (lf 1004411580500721714) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 963875884313002048) (lf 1062952873400696868) (lf 1319055)) (node (lf 1153027620231119008) (lf 1116978477548699676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257833) (lf 990866691188293640) (lf 15638257833) (lf 15638257833)) (node (lf 3522847) (lf 1044943972181205062) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3211609) (lf 7748434226463977652232) (lf 13745036271621)) (node (lf 130303739125901) (lf 819750793317302288) (lf 1098986069003108400) (lf 130303739125901)) (node (lf 63227757748243) (lf 11543511124) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389566565) (lf 1062972117538930708) (lf 8389566565) (lf 8389566565))) (node (node (lf 5570224147) (lf 10938941456) (lf 9003001976861882023948) (lf 5570224147)) (node (lf 7852040213) (lf 138549740404760) (lf 9002956967253887303740) (lf 7852040213)) (node (lf 51133398212635) (lf 100063075106870) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019293) (lf 1004403883382341674) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698111123) (lf 11275075619) (lf 8560199058696801173524) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 92369446404124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 136347495694420) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 1004411580903374904) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830173) (lf 7516880931) (lf 1099005860212703268) (lf 6509830173)) (node (lf 1613957) (lf 95668786593838) (lf 1613957) (lf 1613957)) (node (lf 16846266603) (lf 747674510333100044) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 1099000918181838922) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1099008059235991647) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1135043456478969976) (lf 846770192460939306) (lf 10847144907794593103878)) (node (lf 1908873) (lf 105564391342144) (lf 1908873) (lf 1908873)) (node (lf 16980484325) (lf 990896930777956364) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3260771) (lf 9002956938666584981512) (lf 11476787339)) (node (lf 855780147877691534) (lf 1135012667535654928) (lf 7748479285549995622450) (lf 855780147877691534)) (node (lf 64327672045651) (lf 819750796135940142) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 122608834625572) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704491029) (lf 11544059928) (lf 6936741465019331723284) (lf 5704491029)) (node (lf 135802102669479) (lf 1135002771930857496) (lf 9003074072938827055186) (lf 135802102669479)) (node (lf 68725987057693) (lf 1135009369001033786) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 122608700391472) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 837765199141748782) (lf 107756703318052) (lf 121506572230805)) (node (lf 139101174472877) (lf 819740901605031964) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008067021611204) (lf 122607492390962) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293449) (lf 1099000917242314812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 7231790284410349322248) (lf 4630683653)) (node (lf 128105521160359) (lf 783712100156669968) (lf 882803388063301680) (lf 128105521160359)) (node (lf 1663117) (lf 11275206752) (lf 1663117) (lf 1663117)) (node (lf 13577312605488510992432) (lf 105013292957716) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11610988683) (lf 3457393) (lf 882782497342259212) (lf 11610988683)) (node (lf 102816619585683) (lf 138546787385360) (lf 8560280139982768406578) (lf 102816619585683)) (node (lf 5839151175) (lf 963865983540953134) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283625) (lf 134148203995172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 13087014936) (lf 7305712375291212873748) (lf 14429642899)) (node (lf 8120639513) (lf 105560632983576) (lf 8120639513) (lf 8120639513)) (node (lf 778319) (lf 105560633245760) (lf 778319) (lf 778319)) (node (lf 974943) (lf 129757338239024) (lf 974943) (lf 974943))) (node (node (lf 8117414155484147122316) (lf 100066497658934) (lf 846777889042399268) (lf 8117414155484147122316)) (node (lf 1581121) (lf 85768350056476) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1004403881100640264) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 1062957271447494724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 1062924286098178056) (lf 4765048839)) (node (lf 129204361732267) (lf 11275206672) (lf 882808885621522480) (lf 129204361732267)) (node (lf 15906611341) (lf 1135009372222488634) (lf 15906611341) (lf 15906611341)) (node (lf 16577880275) (lf 909808494965243924) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 3506557) (lf 9002812825677532119052) (lf 9346855575561)) (node (lf 3422855189) (lf 11544100888) (lf 9002893914660080746552) (lf 3422855189)) (node (lf 8120885273) (lf 837769591886659638) (lf 8120885273) (lf 8120885273)) (node (lf 8255135803) (lf 1004423674323501094) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378251) (lf 89620667564060) (lf 8117414150532183326740) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 1117010363385823256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 138546787385422) (lf 1892581) (lf 1892581)) (node (lf 1827007) (lf 990896933328093234) (lf 1827007) (lf 1827007))) (node (node (lf 1269903) (lf 1116998271643877440) (lf 1044942872669356068) (lf 1269903)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 16712016041) (lf 1044957718224109576) (lf 16712016041) (lf 16712016041)) (node (lf 3260709) (lf 1099000917913403462) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188963496839159814) (lf 3490139) (lf 7231952413996934955016) (lf 1188963496839159814)) (node (lf 129753983303820) (lf 95663954444304) (lf 1098987168514752560) (lf 129753983303820)) (node (lf 102158438020455122562727954) (lf 981902378054402134) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 122606686879780) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 95668450738192) (lf 81367081975828) (lf 10403094675)) (node (lf 11363716799950965997588) (lf 105564659515416) (lf 9003074060844199149628) (lf 11363716799950965997588)) (node (lf 121510733439179) (lf 9298276005921082507318) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 1004411579963850794) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 138549740404771) (lf 8707809040083765051412) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 1134999475544096796) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 1135043453861691476) (lf 7315726437) (lf 7315726437)) (node (lf 141304157634752) (lf 1044940129259290680) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 4362346513) (lf 136352529055828) (lf 846767993437683750) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 864791195288076342) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 801717705861644300) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 1044957723190165586) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 1044957723861254236) (lf 90117)) (node (lf 1335331) (lf 117658683834454) (lf 1098969576328527910) (lf 1335331)) (node (lf 14430036103) (lf 864793394311331898) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 846753702135431180) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3318163) (lf 7231970428395444469768) (lf 1138699)) (node (lf 26941189349415) (lf 100063074762768) (lf 1044956066809086000) (lf 26941189349415)) (node (lf 133605361344659) (lf 119858311069786) (lf 133605361344659) (lf 133605361344659)) (node (lf 138555110105316) (lf 105015306240036) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14161240211) (lf 10939432976) (lf 891794094777729044) (lf 14161240211)) (node (lf 65424633258023) (lf 11543642136) (lf 9002956971651933814852) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 9298023806540972556346) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 1062942977796333610) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 102266125443130) (lf 8707908119275567382548) (lf 33537050976269)) (node (lf 4362575901) (lf 1135001674567352348) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 1117010363385905238) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 1099000916973879352) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3350935) (lf 6567671468958578475016) (lf 1335443)) (node (lf 100616656707719) (lf 100059182202896) (lf 6936777505910978658346) (lf 100616656707719)) (node (lf 12175328519692063694914) (lf 11275075662) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211047) (lf 1044957718492545036) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 666609713080860684) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 6443139088) (lf 7305793456577180106802) (lf 35737416622097)) (node (lf 6241820741) (lf 837765193840148526) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 122609640030244) (lf 2039929) (lf 2039929))) (node (node (lf 10000416900) (lf 102258473984024) (lf 882786895388868628) (lf 10000416900)) (node (lf 9076653869361651925142) (lf 1116992771199516696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043740) (lf 963875879145603136) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513899808129212) (lf 122609103093808) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682645) (lf 963865988708352046) (lf 127550328537124) (lf 121506840682645)) (node (lf 1135012671898730652) (lf 837755299040804892) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 860264503768612872) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 909834883244310596) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 8559955857719852957704) (lf 10000375941)) (node (lf 127554691580040) (lf 85768349646864) (lf 1044932977064558640) (lf 127554691580040)) (node (lf 14832722061) (lf 1135043456814514296) (lf 14832722061) (lf 14832722061)) (node (lf 7986913395) (lf 860288693830090772) (lf 7986913395) (lf 7986913395))) (node (node (lf 774704907278172292) (lf 3309941) (lf 828739301008605196) (lf 774704907278172292)) (node (lf 1089973376620322978) (lf 783712100156669976) (lf 9003074055346641010738) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 1135002771931168814) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 860285396503117862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13745439023113) (lf 92369916755996) (lf 6936804515414115024916) (lf 13745439023113)) (node (lf 136902151184553) (lf 136347495546904) (lf 136902151184553) (lf 136902151184553)) (node (lf 12987084341976450695200) (lf 9298276011418640646208) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 1004403883919212594) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 102265521045562) (lf 1044936275599491108) (lf 221199)) (node (lf 96718788228421268019740704) (lf 85769423847452) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860044900) (lf 891817738707189768) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 909835989198389318) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 882780298319101960) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 102266124582928) (lf 1098981670956531760) (lf 6862972516324592599178)) (node (lf 12322920488879339913230) (lf 105564659908672) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 990896931314827284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 3441023) (lf 8707709956493916209164) (lf 10035172900632860393480)) (node (lf 7852236857) (lf 11274928152) (lf 7305793462074738245692) (lf 7852236857)) (node (lf 1549304248956272724) (lf 9150449851752004452406) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846315739) (lf 1098983323579875366) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 100066833752118) (lf 7748515297854340235284) (lf 3959644171)) (node (lf 103916399583387) (lf 7516979224) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 1117010363385823316) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 1062972119552196658) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 138549404860494) (lf 1044946171204288548) (lf 1564815)) (node (lf 1613893) (lf 11544100960) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 860268902083624972) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 1044946177043005514) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 90119) (lf 3522869) (lf 1098999268176199772) (lf 90119)) (node (lf 417827) (lf 1135026963804553306) (lf 6936804525309719674918) (lf 417827)) (node (lf 13356277897) (lf 102265856458810) (lf 13356277897) (lf 13356277897)) (node (lf 1639371844329750628) (lf 1004410478438940684) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033271307) (lf 3473761) (lf 8560136001704948105224) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 102261024309264) (lf 1099008059235991600) (lf 91277957943850287122169870)) (node (lf 1089990970752647314) (lf 138550008840288) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896983) (lf 105015977410596) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677893651) (lf 136350381572112) (lf 1044916484390027284) (lf 1677893651)) (node (lf 93696104730989123407855654) (lf 837765192095219736) (lf 8707908145663846449220) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 102261024522298) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180221) (lf 105015708942384) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85835946946058649289785356) (lf 11543412803) (lf 846767993437601828) (lf 85835946946058649289785356)) (node (lf 106115557187757) (lf 783712102706954268) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778560549) (lf 1117012562409160794) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1004411581171810364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 8117197971152999383048) (lf 1409359877)) (node (lf 127005875298439) (lf 117653515730960) (lf 7231952432688632627242) (lf 127005875298439)) (node (lf 99740291233317385788735498) (lf 11275075668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 1098955282677751820) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 8559955859918876213260) (lf 9887580933094851559428)) (node (lf 1369129474381430800) (lf 117654187327504) (lf 9002893911361545863218) (lf 1369129474381430800)) (node (lf 5704818709) (lf 9150422825756193669166) (lf 5704818709) (lf 5704818709)) (node (lf 8121131065) (lf 127556167467044) (lf 8121131065) (lf 8121131065))) (node (node (lf 1677910035) (lf 105564055535640) (lf 990873288056373268) (lf 1677910035)) (node (lf 4362543159) (lf 102262098051096) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766813) (lf 1116998268757901376) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 120952655151152) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 95663954616366) (lf 846774590507466788) (lf 121506572181645)) (node (lf 516155) (lf 864776895999770652) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1004384089891045384) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 1004418178778546244) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3162443) (lf 801715503818375176) (lf 1105927)) (node (lf 32438747488267) (lf 11544100880) (lf 891813885987192880) (lf 32438747488267)) (node (lf 1613965) (lf 95669055029294) (lf 1613965) (lf 1613965)) (node (lf 7986896947) (lf 846758100181942292) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239499) (lf 3424633) (lf 990868890009862156) (lf 3154239499)) (node (lf 4094107699) (lf 85767141687320) (lf 9002857885863061717048) (lf 4094107699)) (node (lf 1108007568553853078) (lf 9298122879135705120814) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 860290894061338662) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1677893641) (lf 837759151358033948) (lf 8117396136133673811988) (lf 1677893641)) (node (lf 136351858475176) (lf 6443139096) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 7516880974) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 882803389875388466) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 105558753935395) (lf 891816085010481188) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 981870488190664732) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621361844068098148) (lf 1004413776705437704) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440927) (lf 1004418178912763974) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 6789203534629336137736) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 11543642128) (lf 990899676335603760) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 11543511118) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 1044957719029415956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 11275624515) (lf 9002893890470824935436) (lf 1543675923)) (node (lf 4093943829) (lf 11275075608) (lf 8707746011679214305340) (lf 4093943829)) (node (lf 51133398278219) (lf 100062001266742) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 122606955397162) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 11274977315) (lf 9002893894868871446548) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 138546787516440) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 1117012562409111636) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 882810542673657912) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830105) (lf 6443139107) (lf 1062970465587003428) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 819750800967778350) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255266859) (lf 76972189581324) (lf 8255266859) (lf 8255266859)) (node (lf 3195179) (lf 1062960569982378058) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1062977070374420584) (lf 1106053)) (node (lf 1315106069256880132) (lf 138549404860512) (lf 8707745999584586399782) (lf 1315106069256880132)) (node (lf 1908933) (lf 105564391194688) (lf 1908933) (lf 1908933)) (node (lf 16980484331) (lf 1004413776973873164) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 3162467) (lf 9002893888271801679880) (lf 10403029131)) (node (lf 131403384971431) (lf 963875879145439248) (lf 8707691962986127622194) (lf 131403384971431)) (node (lf 7852433491) (lf 6863008546213539004462) (lf 7852433491) (lf 7852433491)) (node (lf 16712130791) (lf 122608700391460) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893637) (lf 11274575896) (lf 6936723450620822208532) (lf 1677893637)) (node (lf 101717107957911) (lf 95663954444312) (lf 9003074066341757288518) (lf 101717107957911)) (node (lf 68725718605853) (lf 981886980865081402) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653501) (lf 103360468844592) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736230924) (lf 136350985904248) (lf 97859890708516) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 9297942725255005323292) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443613413) (lf 138546787516512) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 1004423675799896124) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 6567707497755597504520) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 136347495104528) (lf 9003001993354556440618) (lf 8486322021408760414342)) (node (lf 1663173) (lf 117659019247702) (lf 1663173) (lf 1663173)) (node (lf 70926084186217) (lf 860278798225293332) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206980094371930116) (lf 3342701) (lf 801717702841630732) (lf 1206980094371930116)) (node (lf 3959840787) (lf 1135026961187029008) (lf 8560199075189475590194) (lf 3959840787)) (node (lf 64327672045589) (lf 864786792409727022) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 129749620613156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175955) (lf 13086916632) (lf 6789203541226405904404) (lf 3691175955)) (node (lf 66524279136281) (lf 963875879145439256) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 9150548936441364922432) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 127558314950704) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 837769597188259894) (lf 1044932977064558628) (lf 8117288054694580748428)) (node (lf 1564859) (lf 864776897878818844) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1004393985495842824) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 1044942872669577284) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3293515) (lf 891787497707962376) (lf 4764852231)) (node (lf 10994736881380117200906) (lf 105564391079952) (lf 1044936275599491120) (lf 10994736881380117200906)) (node (lf 15906611397) (lf 1116992774689718326) (lf 15906611397) (lf 15906611397)) (node (lf 16846332147) (lf 1004410478975811604) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 3375485) (lf 8117369110137863028748) (lf 11745222795)) (node (lf 4094058533) (lf 85769423388696) (lf 8117450199120411656248) (lf 4094058533)) (node (lf 5839167513) (lf 1135002771931267118) (lf 5839167513) (lf 5839167513)) (node (lf 8389615675) (lf 909832139229970470) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 85767544659996) (lf 7231970434992514236436) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 981902372551442456) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 119853210615886) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 909832140035276850) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 981890282822516800) (lf 1098981670956531748) (lf 1564833)) (node (lf 565315) (lf 1134992876326617116) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 1004423672310235144) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 1044957722384859206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9739988966106397196292) (lf 3277145) (lf 8560090965708674318344) (lf 9739988966106397196292)) (node (lf 130304812884109) (lf 837765192095219728) (lf 909835981346619440) (lf 130304812884109)) (node (lf 102158438020456222141603906) (lf 11543642196) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566549) (lf 1098983322371915796) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570256915) (lf 89620666875920) (lf 9003074034455920082956) (lf 5570256915)) (node (lf 11363464596172407341076) (lf 95669054717976) (lf 8707854098070271393852) (lf 11363464596172407341076)) (node (lf 50033349713947) (lf 1116992771199860790) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 882810541734133802) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627467) (lf 11275624544) (lf 9002920916466635718676) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 963862689703706652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 138546787385428) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 1004413779926663224) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214797329) (lf 10939662420) (lf 1099008059235991588) (lf 2214797329)) (node (lf 1630279) (lf 95668786692142) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1004393985764278284) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 990907373118521426) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1099008066416705644) (lf 1138823)) (node (lf 10847144912192639614982) (lf 85763786211344) (lf 882798990016774186) (lf 10847144912192639614982)) (node (lf 127556637982856) (lf 105564391473216) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906676909) (lf 990868890211549196) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 3309923) (lf 8707854069482969071624) (lf 13624270987)) (node (lf 1071961176664260774) (lf 5637783568) (lf 8117414167024857743410) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 819750797209681966) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 111063492804644) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980732527781374738436) (lf 11543273496) (lf 7231889370199221420052) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 864791188308672536) (lf 9003056064037875679324) (lf 100617327796375)) (node (lf 68725718556701) (lf 1116994970223247418) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 108864469516336) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186381) (lf 864786796906020910) (lf 108856349163556) (lf 103914386186381)) (node (lf 139101174472861) (lf 9150404801462079504412) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 122608834625599) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 891820491177246788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 7305577260705321746440) (lf 4630814725)) (node (lf 128104447402121) (lf 819740897712504848) (lf 891810587452260400) (lf 128104447402121)) (node (lf 14832722117) (lf 136350717116512) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132323242032) (lf 122605479002132) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 95118293049477) (lf 3482023) (lf 990868890009763852) (lf 95118293049477)) (node (lf 133603213631667) (lf 138546787516432) (lf 8707854092572713254962) (lf 133603213631667)) (node (lf 7986667603) (lf 981880382318870574) (lf 7986667603) (lf 7986667603)) (node (lf 141303956283577) (lf 134155384815652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 10939662360) (lf 7748434233061047418900) (lf 12282159239)) (node (lf 66524816023577) (lf 1116998268757737496) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1116998268757999680) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 134153237332016) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 100066497790006) (lf 882806686598234148) (lf 8117414157133615890572)) (node (lf 96716463925156082222497824) (lf 1116978477548552220) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15503777959) (lf 1004406080123928584) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 1062972120760156228) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 1098953083654012936) (lf 9597689991)) (node (lf 102815948431499) (lf 136350717116432) (lf 891816085010481200) (lf 102815948431499)) (node (lf 1062970471896088716) (lf 105564659679296) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880243) (lf 1004413777510744084) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854093) (lf 3539325) (lf 7231952416195958210572) (lf 26939175854093)) (node (lf 7852154917) (lf 95668786282520) (lf 8117513249515194957880) (lf 7852154917)) (node (lf 8120967253) (lf 837769593765707830) (lf 8120967253) (lf 8120967253)) (node (lf 16980599027) (lf 1044940128051331110) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 1116982328255512604) (lf 8560136008302017871892) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 1135024762163740696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 1135043453861691470) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 1004423675128807474) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 1135012670153392192) (lf 1062957271447273508) (lf 1826971)) (node (lf 1614019) (lf 95669055717422) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425576) (lf 1062954524547579912) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309861) (lf 1004418179181199434) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188963496839159812) (lf 3178845) (lf 7453313342881852227592) (lf 1188963496839159812)) (node (lf 1062952877763674252) (lf 1135002771930857488) (lf 945866977925742640) (lf 1062952877763674252)) (node (lf 102158438020456222074355730) (lf 117659287683158) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 105014769303588) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 100066497314832) (lf 801722100888141844) (lf 12013707411)) (node (lf 1499191) (lf 11543412760) (lf 9002902928456405270596) (lf 1499191)) (node (lf 138003407855819) (lf 864793388674187322) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 990896932791222314) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 138549740724348) (lf 9002956945263654748180) (lf 1286173)) (node (lf 68723839311931) (lf 837764099160358940) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 981902372954128470) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1044936275599810616) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 138546787287075) (lf 882796790993518630) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 100066833055798) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1004400582834143244) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 1062972121699680338) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 1062970471157170268) (lf 155653)) (node (lf 303139) (lf 1117010366271782998) (lf 6936777503711955402790) (lf 303139)) (node (lf 1035945575395639430) (lf 102265856311354) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 1004406080392364044) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3375457) (lf 7453331357280361742344) (lf 1006739467)) (node (lf 26941189316623) (lf 1116992771199516688) (lf 1098999263142838320) (lf 26941189316623)) (node (lf 1089990970954113218) (lf 1135026964408533082) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 122607492284452) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 119857706909712) (lf 909808493555646484) (lf 14161436819)) (node (lf 65424633258007) (lf 136350985551896) (lf 8560280149878373056580) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 102261024473146) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 105015306240048) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 105564660326464) (lf 9003056024455457079316) (lf 51129237020685)) (node (lf 8389140541) (lf 6715398554930970476572) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 1135024762163822678) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 882810542942093372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 6789032397843495747592) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 102258473893904) (lf 7231925411090868355114) (lf 127005875314855)) (node (lf 12175256455500754599946) (lf 138549740404814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 1062954524816015372) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3260777) (lf 666609713886167052) (lf 1155085)) (node (lf 62126769446959) (lf 7516880912) (lf 8117450195821876772914) (lf 62126769446959)) (node (lf 7852499029) (lf 7896044228741662457902) (lf 7852499029) (lf 7852499029)) (node (lf 66528440393833) (lf 120959097602084) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85771907383428) (lf 102265520603160) (lf 891794094777827348) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 864793387331960856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441811996) (lf 981890277923520576) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9335178535360133824700) (lf 115461539381296) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914654638221) (lf 981880387217866798) (lf 129749620228132) (lf 103914654638221)) (node (lf 1135011022429847708) (lf 837755300114546716) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7986798663) (lf 630578720997998600) (lf 7986798663) (lf 7986798663)) (node (lf 3326221) (lf 1004413780731969604) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 8707529810309797806088) (lf 13221601413)) (node (lf 1044936279962468488) (lf 85769423388688) (lf 1098976173398310960) (lf 1044936279962468488)) (node (lf 15906463885) (lf 819750801236213806) (lf 15906463885) (lf 15906463885)) (node (lf 7852679251) (lf 828743701672427540) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 3252619) (lf 846753699786522636) (lf 1171471)) (node (lf 1089971177395601554) (lf 819740897712504856) (lf 7231970454783723536440) (lf 1089971177395601554)) (node (lf 1108007568553951430) (lf 963865984212058158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 1004400584578973734) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910037) (lf 94568940011548) (lf 7231952420594004721684) (lf 1677910037)) (node (lf 105565532897448) (lf 138546787237912) (lf 105565532897448) (lf 105565532897448)) (node (lf 843877) (lf 117653516222542) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 860290894866645042) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 1116994973108994106) (lf 1062950674377408548) (lf 778267)) (node (lf 106115557171361) (lf 1116978477548601372) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621357445551800420) (lf 891787499385962504) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522845) (lf 909835982755938374) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 990866690986606600) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 105564659515408) (lf 891820483057057840) (lf 8633913991695816810658)) (node (lf 1728595) (lf 1116998272247857216) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 990873288258060308) (lf 2007157) (lf 2007157))) (node (node (lf 10035244966473436872716) (lf 3473791) (lf 8117450174931155845132) (lf 10035244966473436872716)) (node (lf 3825508373) (lf 11274977304) (lf 7748515319844572790844) (lf 3825508373)) (node (lf 1549291054145634328) (lf 100062001217590) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846315707) (lf 1099000915765919782) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 102265856147491) (lf 8117450179329202356244) (lf 6107389979)) (node (lf 138001394393259) (lf 136347495694360) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 1135024762163740756) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 1098983324385181746) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 117653516222499) (lf 990907372917112868) (lf 1826959)) (node (lf 1459221260487139394) (lf 11544100976) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742763) (lf 666609717040283660) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 1044946171204460618) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 1099000919389798492) (lf 155655)) (node (lf 1368227) (lf 10939662432) (lf 7231970444888118886438) (lf 1368227)) (node (lf 1908935) (lf 102265856589882) (lf 1908935) (lf 1908935)) (node (lf 1639378441600868458) (lf 891789698409218060) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 2885902347) (lf 3490145) (lf 8707709954294892953608) (lf 2885902347)) (node (lf 91277957943850287122137102) (lf 102262098051088) (lf 6936804531906789441586) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 136350985551984) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896951) (lf 122608163455012) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946329107) (lf 138549404860432) (lf 1062930883167944724) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 864786790262095896) (lf 9003056050843736145988) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 102262098264122) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 101161445556272) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 119858311487578) (lf 93461709930532) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 783712103512260636) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906709733) (lf 1135026961187078234) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 1004413780195098684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 9002641686692668473352) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 119852807421968) (lf 9002857878166480322602) (lf 6715398561535624495238)) (node (lf 15772377291) (lf 11275206740) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 1099000914021089292) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206973497100812292) (lf 3195245) (lf 8707529812508821061644) (lf 1206973497100812292)) (node (lf 1369155863667154990) (lf 117655261069328) (lf 8560181060790966075442) (lf 1369155863667154990)) (node (lf 7852433429) (lf 9297996778346138517550) (lf 7852433429) (lf 7852433429)) (node (lf 8658034793) (lf 127550328922148) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677910023) (lf 105557613084696) (lf 1044916484390125588) (lf 1677910023)) (node (lf 3825655833) (lf 1116994970222805016) (lf 3825655833) (lf 3825655833)) (node (lf 16980353181) (lf 1135012667535818816) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 122610311200816) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730837) (lf 95668451278894) (lf 882803388063301668) (lf 121508719730837)) (node (lf 516151) (lf 7896071240443822080028) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 105012487553032) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 990899676537126980) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3195211) (lf 828737101985251336) (lf 1543577607)) (node (lf 58827831894059) (lf 95668786282512) (lf 909828284765110320) (lf 58827831894059)) (node (lf 1941725) (lf 95669055127598) (lf 1941725) (lf 1941725)) (node (lf 8255332435) (lf 1004406080929234964) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301723147) (lf 3449251) (lf 1098955282677366796) (lf 5301723147)) (node (lf 3825623077) (lf 85767544340504) (lf 7305793459875714990136) (lf 3825623077)) (node (lf 9076798001593970114710) (lf 981880382721572910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1004406082137194534) (lf 2056315) (lf 2056315))) (node (node (lf 3825410069) (lf 864780749122306076) (lf 8560117993903508357140) (lf 3825410069)) (node (lf 136352328261800) (lf 7516880920) (lf 136352328261800) (lf 136352328261800)) (node (lf 942183) (lf 136347495596110) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 1004410480989077554) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 105564055699520) (lf 990895278289027108) (lf 1319067)) (node (lf 9445602264933595545760) (lf 9298140883638609985564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016103) (lf 945830694914506760) (lf 16712016103) (lf 16712016103)) (node (lf 3473695) (lf 990900776048754758) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3342675) (lf 7231925392399170682888) (lf 1122313)) (node (lf 103915460059277) (lf 136350985551888) (lf 1044942872669356080) (lf 103915460059277)) (node (lf 63228026216531) (lf 117659287601236) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389599349) (lf 1062954525352886292) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422724115) (lf 10939383875) (lf 8560280119092047478796) (lf 3422724115)) (node (lf 7852236837) (lf 11275206680) (lf 9002893916859104002108) (lf 7852236837)) (node (lf 51133398278171) (lf 100063075008566) (lf 51133398278171) (lf 51133398278171)) (node (lf 9298289549712696230074) (lf 1004400584847409194) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 11274977347) (lf 8707754996888236507156) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 1135043453861691416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 1135026961187029076) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 1004410481391730744) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830097) (lf 6443139139) (lf 1098999263142838308) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 837765199477293102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 122604942032908) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 1062972121162809418) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1099005860212703327) (lf 1138821)) (node (lf 1368103) (lf 136350381572208) (lf 9002893904764476096550) (lf 1368103)) (node (lf 1613961) (lf 105564391243840) (lf 1613961) (lf 1613961)) (node (lf 139104127639725) (lf 945832893937762316) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 3195235) (lf 9002902895471056437256) (lf 11476770955)) (node (lf 131403384971407) (lf 105559559241744) (lf 9002839868166017318962) (lf 131403384971407)) (node (lf 5704933397) (lf 7084369475098456277038) (lf 5704933397) (lf 5704933397)) (node (lf 16712130775) (lf 108864469516324) (lf 16712130775) (lf 16712130775))) (node (node (lf 5704458261) (lf 11274838040) (lf 7231871355800711905300) (lf 5704458261)) (node (lf 135802102669491) (lf 95665028186136) (lf 9003002015344788996178) (lf 135802102669491)) (node (lf 68725987057749) (lf 102262098362426) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 107764957872176) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 138550009159804) (lf 101158828245028) (lf 86322065875085)) (node (lf 139100906021021) (lf 7084369465202851627036) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 1135043453861691488) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 1044957721713770556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 6789068426640514777096) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 138546786795536) (lf 828760191729549360) (lf 8486322024707295297670)) (node (lf 1810635) (lf 1135024765116842070) (lf 1810635) (lf 1810635)) (node (lf 62129722695729) (lf 747678908379611156) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95118293049483) (lf 3285391) (lf 828739301008506892) (lf 95118293049483)) (node (lf 63225878437907) (lf 7516979216) (lf 9002920932959310135346) (lf 63225878437907)) (node (lf 64327135043605) (lf 9298023799943902789678) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 129757338239012) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 117658683621400) (lf 6936777493816350752788) (lf 5838921751)) (node (lf 4362543129) (lf 981890277923356696) (lf 4362543129) (lf 4362543129)) (node (lf 778331) (lf 981890278326222912) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 129755190755376) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 864791194952532022) (lf 1062947375842476068) (lf 8117414157133615939732)) (node (lf 1564855) (lf 9298023790048298139676) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 105012487651336) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 1044957722250641476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617434119) (lf 3342667) (lf 990866690986508296) (lf 2617434119)) (node (lf 102816082665643) (lf 11274977296) (lf 1062950674377408560) (lf 102816082665643)) (node (lf 14832672909) (lf 864793394579767354) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 891794096455729172) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 3391869) (lf 8560090967907697573900) (lf 11745222791)) (node (lf 4094058517) (lf 1116978477548142616) (lf 8560172056890246201400) (lf 4094058517)) (node (lf 8120967255) (lf 1135002771931398190) (lf 8120967255) (lf 8120967255)) (node (lf 8255332443) (lf 1004413778718703654) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 981874339434151964) (lf 7453331363877431509012) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 117654187327512) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942115) (lf 7516979278) (lf 942115) (lf 942115)) (node (lf 1958111) (lf 1004413779524010034) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 105564055797824) (lf 945863679390810148) (lf 1826977)) (node (lf 581699) (lf 1116978477548830748) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 1044940126038065160) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 1062958370959122502) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188959098322862084) (lf 3359067) (lf 8707664918298619166728) (lf 1188959098322862084)) (node (lf 103365704237196) (lf 95663149137936) (lf 990900775847247920) (lf 103365704237196)) (node (lf 102157552558725185994768402) (lf 136350985551956) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 1099000914557960212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 11275624464) (lf 747678904554389524) (lf 5570453523)) (node (lf 11363716799950966112292) (lf 100067101294616) (lf 9003002003250161090620) (lf 11363716799950966112292)) (node (lf 104576584825608357357961242) (lf 1116992771199991862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 1004410480452206634) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 11275075651) (lf 8117513229723985657876) (lf 14698111115)) (node (lf 1548349) (lf 92369446502428) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 136347495825492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 1004418177973239864) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346521) (lf 7516880963) (lf 801731996492890150) (lf 4362346521)) (node (lf 47834057990151) (lf 95668786823214) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 105012756086796) (lf 15906726059) (lf 15906726059)) (node (lf 3408175) (lf 1004423677276291154) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 5460866824533992112136) (lf 1204359)) (node (lf 100617059377319) (lf 11274485776) (lf 909820588183650346) (lf 100617059377319)) (node (lf 1663051) (lf 1116998271979421760) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 1004423672578670604) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 3342691) (lf 9003001974662858768392) (lf 11476885643)) (node (lf 1071961176664260750) (lf 6443089936) (lf 8560136024794692288562) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 9150404811357684154414) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 122609103093796) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 13087637528) (lf 801722100888240148) (lf 85771907383428)) (node (lf 135801968418983) (lf 100061195714584) (lf 9003074085033454960744) (lf 135801968418983)) (node (lf 12839492374438441861204) (lf 9298276008120105762874) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 122608834625584) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730843) (lf 95663149137955) (lf 111055640854564) (lf 121508719730843)) (node (lf 139100905906333) (lf 7084387479601361141788) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449944167) (lf 122609103093823) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 891820484734795844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 7453151213295266594824) (lf 9463472261)) (node (lf 128105521160329) (lf 837755296490422288) (lf 909824986230177840) (lf 128105521160329)) (node (lf 15906463941) (lf 138549740404832) (lf 15906463941) (lf 15906463941)) (node (lf 13577380161132323209264) (lf 860285395295158292) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10537246853) (lf 3506545) (lf 1062926485121433612) (lf 10537246853)) (node (lf 133602945163411) (lf 1135043453861691408) (lf 9003001997752602951730) (lf 133602945163411)) (node (lf 5839151127) (lf 95663954755630) (lf 5839151127) (lf 5839151127)) (node (lf 136905641238713) (lf 860280998456541222) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 136350381572120) (lf 8560090972305744085012) (lf 14429642887)) (node (lf 106115288719529) (lf 1135012667535654936) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 1135012667535917120) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 134148203995184) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 864793393975787578) (lf 891813885987192868) (lf 270363)) (node (lf 96718788228421268288241712) (lf 963856087936303132) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266164902) (lf 882810539452432392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 1098986074036666436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 801715503818473480) (lf 10134560903)) (node (lf 129205167038635) (lf 138549740404752) (lf 945859281344233520) (lf 129205167038635)) (node (lf 12322920488879339946054) (lf 963875884916981824) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315731) (lf 945860935041040404) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 3359103) (lf 9002839847275296391180) (lf 26939175854089)) (node (lf 7852154901) (lf 100066832859160) (lf 9002956965054864048184) (lf 7852154901)) (node (lf 6510256153) (lf 864791189650931766) (lf 6510256153) (lf 6510256153)) (node (lf 16980599019) (lf 1044926379995160614) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 1134996726765027356) (lf 8707709960891962720276) (lf 6107144219)) (node (lf 103916399648939) (lf 119853210615832) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 981902372551442516) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 1044940128856637490) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 10939433038) (lf 1098986069003108388) (lf 1237135)) (node (lf 1630403) (lf 105564660367424) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1062924286098661384) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 990902981514461258) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11342520455) (lf 3244381) (lf 8117396129536604045320) (lf 11342520455)) (node (lf 1062952877763674252) (lf 864791188308672528) (lf 1098989367538040880) (lf 1062952877763674252)) (node (lf 133605361377491) (lf 117659287814230) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105330) (lf 122606955348004) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161191059) (lf 102265520603152) (lf 828743699055018004) (lf 14161191059)) (node (lf 31339772796967) (lf 117659287601176) (lf 9002920942854914785348) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 7896071256936496496698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 1004423674591936554) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 138549740404803) (lf 8560280123490093989908) (lf 15944730714125)) (node (lf 4094124061) (lf 864785696924631068) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 9150566962934502342742) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1044957721445335096) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 138549404860500) (lf 891803990382477350) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 100066833104950) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 860288693293219852) (lf 16846250155) (lf 16846250155)) (node (lf 3211569) (lf 1098993770618060882) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 1062970465587028060) (lf 286725)) (node (lf 319523) (lf 119857706958938) (lf 7231925408891845099558) (lf 319523)) (node (lf 1630405) (lf 102265856360506) (lf 1630405) (lf 1630405)) (node (lf 68727060930661) (lf 882810539720867852) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812045835) (lf 3408225) (lf 7748479262460251439112) (lf 1812045835)) (node (lf 25841409253391) (lf 864793387331960848) (lf 1062977062656868400) (lf 25841409253391)) (node (lf 981902380672499858) (lf 11543642208) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147507) (lf 105015708942372) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 10939531280) (lf 945837291111481364) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 138550008840216) (lf 8707854102468317904964) (lf 65424633159703)) (node (lf 1810525) (lf 963872580610719802) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 122607492284464) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 11544059982) (lf 9003074038853966594068) (lf 51131384569877)) (node (lf 68723839311901) (lf 6862972507520915324956) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 1117010363386036310) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 882808887433527356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3408193) (lf 6936606350433440595976) (lf 1089541)) (node (lf 100617059360903) (lf 105557411430416) (lf 9002812842170206535722) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 117659019165780) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 1062926485121916940) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3309929) (lf 6936642381429482881036) (lf 15944059559947)) (node (lf 62125695688721) (lf 136347495596048) (lf 8560172053591711318066) (lf 62125695688721)) (node (lf 6241820693) (lf 837765194645454894) (lf 6241820693) (lf 6241820693)) (node (lf 8121147497) (lf 120952655151140) (lf 8121147497) (lf 8121147497))) (node (node (lf 10470203524) (lf 102259078152216) (lf 909808493555744788) (lf 10470203524)) (node (lf 9076653868811560468630) (lf 102260219002904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 105559559405632) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 122609640030256) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719763613) (lf 95663954444323) (lf 134148203610148) (lf 121508719763613)) (node (lf 1135012671898615964) (lf 9150422815860589019164) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7986798631) (lf 1004379691844468744) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 945863686705791044) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 9002677715489687502856) (lf 13221666949)) (node (lf 127555698237576) (lf 1116978477548142608) (lf 846777889042399280) (lf 127555698237576)) (node (lf 1810629) (lf 837765199745728558) (lf 1810629) (lf 1810629)) (node (lf 7852679219) (lf 1004403881905946644) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 3375481) (lf 882782497342357516) (lf 3154255887)) (node (lf 1089973376418857106) (lf 837755296490422296) (lf 8117414170323392626744) (lf 1089973376418857106)) (node (lf 999917328870719638) (lf 963865985285799982) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 860288695038050342) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1677910025) (lf 783715955829489692) (lf 7305739396888977145876) (lf 1677910025)) (node (lf 1116998273120780456) (lf 117653516222488) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 876645) (lf 119852807913550) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 1004406082942500914) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 1135009371618508858) (lf 1098979471933243428) (lf 778263)) (node (lf 141300197728441) (lf 1134992876326518812) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621361843598311524) (lf 1004411577682149384) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359007) (lf 1004413780866187334) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 1062924286098276360) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 11543412752) (lf 909834881834975280) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 1135012670757371968) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 1004423673115541524) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035244966473436872712) (lf 3506559) (lf 8560172032700990390284) (lf 10035244966473436872712)) (node (lf 7852204069) (lf 117659019165720) (lf 8117450201319434911804) (lf 7852204069)) (node (lf 1549304248285167640) (lf 963870381587464246) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846250203) (lf 105014769352746) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 102265857007674) (lf 8560172037099036901396) (lf 10537361555)) (node (lf 102816351084699) (lf 138546787385368) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 119853210615892) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 1099000916571226162) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 117660831105108) (lf 1098993765584617508) (lf 8191210140627507527822)) (node (lf 1459212463387459588) (lf 136350985945208) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960523) (lf 1004384090159480844) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 1044957722653294666) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 1062977068226936936) (lf 155659)) (node (lf 1400995) (lf 136350381572192) (lf 9002857875967457067046) (lf 1400995)) (node (lf 1630345) (lf 1116994973444538426) (lf 1630345) (lf 1630345)) (node (lf 1639378441399517284) (lf 1004411577950584844) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5033517067) (lf 3514795) (lf 7748515291257270468616) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 1116994970222805008) (lf 7231952437086679138354) (lf 91277957943849737030778894)) (node (lf 6241820755) (lf 138550008840304) (lf 6241820755) (lf 6241820755)) (node (lf 7986667575) (lf 107764957872164) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361877) (lf 85764256006168) (lf 1098959680723779604) (lf 1946361877)) (node (lf 93696104730989123407757334) (lf 95663149137944) (lf 9003074065242245660740) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 1135009369000935482) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 122607894986800) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 11544060000) (lf 828755793682972708) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 783712104586002460) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 1135026961187209306) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 1004418178241675324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 666607514057605128) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 6442647568) (lf 7453367404769078444074) (lf 8486322024707362447522)) (node (lf 14698504331) (lf 136350717116500) (lf 14698504331) (lf 14698504331)) (node (lf 131407344877742) (lf 105013292859412) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1206980094371930122) (lf 3244397) (lf 9002677717688710758412) (lf 1206980094371930122)) (node (lf 1466419) (lf 1117010363385823248) (lf 8707755013380910923826) (lf 1466419)) (node (lf 64327672045637) (lf 864786791604420654) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121032761) (lf 127558314950692) (lf 8121032761) (lf 8121032761))) (node (node (lf 3691192343) (lf 5637431320) (lf 1062930883168043028) (lf 3691192343)) (node (lf 8120639543) (lf 1135009369000722456) (lf 8120639543) (lf 8120639543)) (node (lf 138553297944732) (lf 963875879816708160) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056863) (lf 127556167467056) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 1116988376039227438) (lf 891810587452260388) (lf 121508719730829)) (node (lf 516143) (lf 8043645193033766928412) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 74773166325768) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 1004423676336767044) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 846751500763168776) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 100066832859152) (lf 945857082320945200) (lf 10994736881380318601250)) (node (lf 1810573) (lf 95669055258670) (lf 1810573) (lf 1810573)) (node (lf 7718199347) (lf 882810540257738772) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 3187075) (lf 6789203536828359393292) (lf 5301723143)) (node (lf 3825623061) (lf 963856087935844376) (lf 7453367412465659838520) (lf 3825623061)) (node (lf 6510272597) (lf 95665028595758) (lf 6510272597) (lf 6510272597)) (node (lf 8389615731) (lf 1004410480183771174) (lf 8389615731) (lf 8389615731))) (node (node (lf 2214797321) (lf 89620667285532) (lf 8707691946493453205524) (lf 2214797321)) (node (lf 1531963) (lf 136347495596056) (lf 1531963) (lf 1531963)) (node (lf 843843) (lf 138546787287118) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 891810589130145842) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 105558753960000) (lf 1044938474622779428) (lf 1319063)) (node (lf 1153027620231151776) (lf 85769423945756) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835915945) (lf 1004418174752014344) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490079) (lf 1004423676470984774) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3178841) (lf 7305712368694143107080) (lf 13745036271623)) (node (lf 130304812884139) (lf 138550008840208) (lf 1062957271447273520) (lf 130304812884139)) (node (lf 50033618214931) (lf 119858310889556) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131093) (lf 1062930883168428052) (lf 8121131093) (lf 8121131093))) (node (node (lf 5570207763) (lf 10939531331) (lf 8707854071681992327180) (lf 5570207763)) (node (lf 7852236821) (lf 136350717116440) (lf 8560199080687033729084) (lf 7852236821)) (node (lf 67626206978123) (lf 1116992771199762486) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 860288695306485802) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 119858043052122) (lf 9002902902068126203924) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 864783497901375516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 7516979284) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 891817741928415288) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 13087014996) (lf 1062977062656868388) (lf 4362346525)) (node (lf 1876165) (lf 864786797241565230) (lf 1876165) (lf 1876165)) (node (lf 16040960235) (lf 860278797688422412) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 1098989367538212938) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1099005867393450088) (lf 1204357)) (node (lf 10846928735012479320070) (lf 138549404860528) (lf 828755793683021866) (lf 10846928735012479320070)) (node (lf 15637979273) (lf 981890283158061120) (lf 15637979273) (lf 15637979273)) (node (lf 15906726061) (lf 1004418175020449804) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 3228003) (lf 9002920909869565952008) (lf 13624254603)) (node (lf 131403384938639) (lf 1116998268757737488) (lf 7231970451485188653106) (lf 131403384938639)) (node (lf 51132995625029) (lf 819750795330633774) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 108858027065380) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946329093) (lf 11543011352) (lf 765693303735009300) (lf 1946329093)) (node (lf 101717107859607) (lf 1116988373152940056) (lf 9003056058540317540434) (lf 101717107859607)) (node (lf 53332555767837) (lf 1116994970223116346) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 107758515421232) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186389) (lf 819750800632234030) (lf 103358119936036) (lf 103914386186389)) (node (lf 106115557073053) (lf 819740899725983772) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547845) (lf 1135043453861691504) (lf 16443547845) (lf 16443547845)) (node (lf 3260681) (lf 1062952873400983612) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 6936642379230459625480) (lf 2483200005)) (node (lf 101716168335497) (lf 92369445945360) (lf 846774590507466800) (lf 101716168335497)) (node (lf 1941707) (lf 119858042503258) (lf 1941707) (lf 1941707)) (node (lf 111225898279995991999184944) (lf 1004393986301149204) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10537246859) (lf 3375473) (lf 846753699786424332) (lf 10537246859)) (node (lf 92487031319406406267060242) (lf 136347495694352) (lf 9002956961756329164850) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 95663149400110) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 134153237332004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 117660831105048) (lf 7231925398996240449556) (lf 12282159251)) (node (lf 8120705081) (lf 105559559241752) (lf 8120705081) (lf 8120705081)) (node (lf 778327) (lf 9298140903429819285568) (lf 778327) (lf 778327)) (node (lf 974959) (lf 129749620613168) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 963870386754863158) (lf 1098976173398310948) (lf 8117414157133615939724)) (node (lf 1564847) (lf 85767544750108) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1004400582565707784) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 1062957277017636932) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 1044909887320260616) (lf 4764917767)) (node (lf 96218878664843) (lf 11275075600) (lf 1098979471933243440) (lf 96218878664843)) (node (lf 15906414733) (lf 102266124795962) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 1004411578487455764) (lf 16443662515) (lf 16443662515))) (node (node (lf 95667109314694) (lf 3416479) (lf 8707664920497642422284) (lf 95667109314694)) (node (lf 7852236851) (lf 1134992876326060056) (lf 8707746009480191049784) (lf 7852236851)) (node (lf 6510272537) (lf 9298276001523035996206) (lf 6510272537) (lf 6510272537)) (node (lf 8255332411) (lf 1004418176765280294) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378259) (lf 89620667432988) (lf 7748479269057321205780) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 117655261069336) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 136347495694414) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 1004418177570586674) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 105564055928896) (lf 990899676335603748) (lf 1269911)) (node (lf 614467) (lf 1134992876326748188) (lf 614467) (lf 614467)) (node (lf 15638241449) (lf 1044909887320743944) (lf 15638241449) (lf 15638241449)) (node (lf 3227941) (lf 1062972120894373958) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188963496369373188) (lf 3391835) (lf 9002812823478508863496) (lf 1188963496369373188)) (node (lf 129754989961386) (lf 963865983540641808) (lf 1062958370958917680) (lf 129754989961386)) (node (lf 102158438002440724053245970) (lf 138550008840276) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 105014500835364) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 11544059920) (lf 765693303332306964) (lf 10134659219)) (node (lf 11363716799950966112276) (lf 102266124582936) (lf 8707908141265799938108) (lf 11363716799950966112276)) (node (lf 104576584825608357357895706) (lf 1135007169977909302) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 891817740988891178) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 11275624560) (lf 8560235087493820203028) (lf 14698373275)) (node (lf 4362575931) (lf 1116985077034582044) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 138546787516500) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 990893079467360312) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830169) (lf 136347495596067) (lf 828753594659766310) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 1116988376374771758) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 860285394758287372) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 1044950569250971730) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 630578717038575624) (lf 1204363)) (node (lf 96218610196615) (lf 11542921232) (lf 945849385739485226) (lf 96218610196615)) (node (lf 58829979639883) (lf 1135012670488936512) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135037413930598572) (lf 1044940126306500620) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624369291) (lf 3178857) (lf 9003056017858387312648) (lf 13624369291)) (node (lf 1071961176664227982) (lf 117653516222480) (lf 8707709977384637136946) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 9297978763947629002798) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 115461539381284) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 95668450738200) (lf 828743699055116308) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 100062001020952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406669852) (lf 105558754050112) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131196) (lf 111063492804656) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223348365) (lf 95668451049518) (lf 115454224236580) (lf 88521223348365)) (node (lf 864795044787617948) (lf 837755298235498524) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7986815079) (lf 127558314950719) (lf 7986815079) (lf 7986815079)) (node (lf 3195149) (lf 1004411581708681284) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 7748299118475156291592) (lf 10000343173)) (node (lf 101166412513416) (lf 864776894657298448) (lf 945853783786012720) (lf 101166412513416)) (node (lf 13624713357) (lf 136350717116528) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132188991536) (lf 801722103908155412) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11610988677) (lf 3539313) (lf 1098955282677268492) (lf 11610988677)) (node (lf 133603213598867) (lf 92369445945368) (lf 8707908135768241799218) (lf 133603213598867)) (node (lf 7986667591) (lf 95665028497454) (lf 7986667591) (lf 7986667591)) (node (lf 141303956185273) (lf 1004396186532397094) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 136352529055768) (lf 8707664924895688933396) (lf 14429905047)) (node (lf 136902151184567) (lf 5637783576) (lf 136902151184567) (lf 136902151184567)) (node (lf 8657838173) (lf 1116998268758130752) (lf 8657838173) (lf 8657838173)) (node (lf 2105591) (lf 134155384815664) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 102265520767034) (lf 945857082320945188) (lf 778273)) (node (lf 96718788228421268288241696) (lf 981870486714220572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 882780300131205128) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 1098986069003329604) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 828737101985349640) (lf 11208302727)) (node (lf 102816082649227) (lf 95669054717968) (lf 990895278289027120) (lf 102816082649227)) (node (lf 12322848423038629232654) (lf 981890283426496576) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315699) (lf 945837291984273428) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 3383707) (lf 7231970430594467725324) (lf 18143082815497)) (node (lf 4094107685) (lf 102265856147480) (lf 9003002001051137835064) (lf 4094107685)) (node (lf 8120868889) (lf 864791190456238134) (lf 8120868889) (lf 8120868889)) (node (lf 16980599003) (lf 1044957720237375526) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644179) (lf 11544101027) (lf 9002857866071852417044) (lf 3959644179)) (node (lf 103916399648923) (lf 1117012562409111576) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 117654187327572) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 1044957721042681906) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 10939531342) (lf 1044943972181000228) (lf 1564823)) (node (lf 1663171) (lf 11544100942) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1098953083654496264) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 990902975072010314) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520453) (lf 3277149) (lf 8707691939896383438856) (lf 11342520453)) (node (lf 129754989961356) (lf 100061195714576) (lf 990907372917112880) (lf 129754989961356)) (node (lf 120410953375891) (lf 1117010366875762774) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885498596) (lf 12818186276) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013723795) (lf 105564055535632) (lf 846758097832935444) (lf 12013723795)) (node (lf 31339772796951) (lf 119858310889496) (lf 8117513256112264724548) (lf 31339772796951)) (node (lf 8191345281055680184474) (lf 864793389479493690) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1044940128319766570) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 95669055676462) (lf 8707854076080038838292) (lf 33537051025421)) (node (lf 8389107771) (lf 94568469659676) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 9298140915524447191126) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 1062972119954849848) (lf 3195139) (lf 3195139))) (node (node (lf 12953329821) (lf 117660831187030) (lf 909818389160394790) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 100066833203254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 1004403881369075724) (lf 15772246187) (lf 15772246187)) (node (lf 3244337) (lf 1099000918718709842) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p35934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ea3dcc8cd0f710a7611682330b6a0a72a2fd1a70dea46823e4c7c90395517601c83eaa8b7011c08e4811919a2042a2cc06303cd230e41d88c2a8af0484a2ac1ff079d1b2e02f86caa8a71d6c14b81e6a8a301ac2dd8404a89f0354069802487d70f4c1f550cba256497c0c190caa89b124c25684a922c512261f08488a897056c0c6544983e222440c687c590621f12a0fca4b05522f9236cc1650db2119c27a50418dc20db281bd41f23aa440424d91d6a057137c26d84d116a9232e46688caa03b40dc815818703124072815d041030640aaa23c5b10bb540de81b9027030a4222a22c05f007e0202a21d16b092a4c0aa20c73f0e8e1c72244c661091150fe0b480b5036150f629e869d0802132aa1dce751ffe127c7e05439a2be4bc424f92ec89130414244543787be17fc2ba436f87660dba3f8c8230fe150d65ac932708ce360aa19c0fd091550c6a13942aa85f0074040542d891e128c8ea542b80be08caa14c53b0a7a1212a13c5b90b6a1d6aa12c25506d9508e1f080fd09115086370836ea83f507c88384972211507e258849f23c950761f08488a837168402894198b8e01dca0bc8a70f33220c3cc5415841a16c411753678c7a1fce9b387f2a827031c146464b8b4e192c181855704361e3c44e437187660dc2a08c3b30dc20dc2a07c16b036d50362ff80a104d1502e3af866d0dfd0a7e1db829ea8130ec40ff83c8a80f15f42e354058536500e316862b0ae90f9e1e983e6a80308240448252a7ff101420d53fd8afa0faa82fd11f0296417a9fdc7470e7a1b229fcc7610dfd4fde1d986530cae0dca9fac03507d94fce104808f04a50fb62c183eca7e3160c2f283d30412022401a82530fd20fb241dc88310751ed644187b4a7df164c38b867aa7db1c6433e5341907a1ede41187b6912f16ec9a047ed823206323f1c7750e451eae0fd876d0a66189c1d780c7069e221444588df11761f1c3f988dd0f5622e49f5828d01ca039c31d863d0492168c0278089005217942bc82530fde1fb444188c50f12225c3f180110aae086c099868d03961cec0aa86cd06e14fae31383af054e031c14553e987364f9e3ba83cea7cb1d941df53e38a661db42a1522f8b0248ba9f0d35f0fa54f7e9d987730eb54f761ee853d08094f6e0a8814b22894f6635b86bf0eb54f5e04782509007233c40153d5829642a29e9c14b22454f460a59168a79f4f3c2c48585261d4f3e8ed858123b94f36082848c861b0eb418653cb8f2620d29d2c3a927494f2601783e8a78f0f740328404a78b0c449a053c3899e4f0626b8b50a77f00949a382bd06454ef641293bb91be1fca9dcc887276f235c3de53b5a6ce215a9d9c6dd0db615d29d8c5f70c5d08c61068230a68308349a043d187621ddc19f83d0a75f0ec41e853ad82ba13da9d5c53303fa4e942a193a9905a2236447888ca74f0e6438f53a583fa0f0a9d1c6d902ca0d629d0c53b07661bac3ad539f8cc2041416241bb8ca215d4349867e837306e40e681baa71f155c9c7860ea73b16a402c83fca737084c03a93998faa1e4e4688792a72f03ec9cac04303520472365c06b08351b1e365873f0d8d4e4e9c087d6915f1bd430747858f0a22bc30553918efa20ca9c7c8ab119e224a9c6c6350c154e2e2f1860aa71318d42e2538787d2183c9c2c8372703231445747e9a7021fa29c1c6a1027e0c8a425c84b2703233c419411f8356047a9bfc587007212d41f6537d8cbe1bac163537b8d4204fc26447b3916a1eca9bcc0b126ef212c467879ca6eb1acc35c875aa6e707440e7829f0e9e0c92093c6df0a010486093801702414dc604a80c28c2316c411c831700ce08ca306c6110a8e18329b7d36102394db62f1860ea6d715d431786530eb54d962a585c4a6c303e407b81e6a67b168c9b287df8b8e4d843ef4727876e0a72392c7250e7a1c9a3f3c21126791e3e3c787e6908f220c4235357a6ae1fa29b4c73b0c7a23749b3c8df116d20fe467884a8efb1df441f5365800e00042d18218a6c720fc9b0c8cf113d4d7e46787e8a6bb210442653598bca4d62917c6f70c1d21a62f285e3245d1e1e3c388689143171c3c0c78111414d6e2e3854d0ce921063c0884090cf213c4628866a6b322ac3075357919e22aa429c7610c791f8646887e085330edc14c478b8f16214a9aac7e111a21faa9a9c8cf0fbd4d4646287eca69f168c2e3534d81fa04929a5c88b269322ec3d5413d827204f40125347827604dc01243cf87620f3a9a2c6df02da14029a1c0c70546039a9a0c06b04650f061d483c08d0703ec162467d8d06157433e4ce3a682338c19c832f1635338e9a08ce3065a2cea9a0c33706560cd45914b5989ba136c2678b58a67f123c25192d0a67b03ec32b82c4a677073c0eb81b6a67307440ec81b6a66f0c441a44213840a084a999c20d0aca0aec11a532ba52a4cac99991d3059a4a8294ad29505c60b2c16f91b6a65b4cb417182df234d4cd63a2873d02d60dba999c2d105ce46aa998d19705b648da995d32b252b4a5416b82ed23514a568e382d325294cbe15282a914e54cb68ca82ed24ad4cae8dc928d05b64b2a994c06300ce079a993d32709b613446bd53279b16133c6be532580860492991c491094645d2990d321264600a401690a2a6474c84817803320394c860158031006e407a98fc1fd077d) (ReplayFast.packedGroup 6 0x51ec9d254f98f8620b2a7bc0c901c953d6a5883eaa98f527412a83cf039a0744a6354f383a20f3aa78c22705720092a77c2552821530e0ad94c282d3059c0b48024a9870e04a6154ed82da06daa75d3490f99216643b8858a9d322dc31d54e782d65042a72c73f0e8e1c8a459c7a51165538e34c875aa9c318a423054df8cb61d6aa6ec6290515536e0ff940ea9931e043ea47cf82d653223c5c78b0f9d536601a80b0a9af030413d54d58c4e221444593bb11724fac31d82490c0609eaa09c0c70c4e504aa69c6510cfd53461c387650781533e06382a301c9533628c94cb8ec6150aa4ec2550e7a1d041b881d929391eae15387aaa9930954a63d49d298b1d241b854c38da60d6aa60c5f504c952fe1e094bd8e0252ee4608826a97302c42e387810f3d52de301845aa8cb1db4a329462a96b1e0445654b385320a7c3158268a9631f7441e54afa7761e9aa56c2590c0152ae9a38324a953034423154a78dd61412a52c1570319528e1549474a8e71894a3954a1878251ec072549f8dca05bc15f8372a937189c152949aa93b0954393549ba8fe526645f863aa92f21d43dd5495a76e1f22a49c7010f8b1f1446d5491831e1f04072548f80be08c2a46d4650a85522e2d88230a91305b428154878c4a1182a42d3930c1d51de0f89476a90722f431e472d82ee1bac281463f8222063231cc63f0e5a18e2a40c1f10a8551fe0f7947d8ede0f02a3dc7ad105951e63b883c0a8ef518c9dc818ea8eb1dc41e093a9a752150aa39c0c908c151c645c863c917f20bc45f546f8a8651b644688bca8d718a41465405a80a18f23e0d3490f8151a63c38838a8cf1b4427a54658e02514e4608886a887518c9a580e68fe31fc43e8543583fe4eba02dc05b00ba079aa18c58d0bb550960e5889ca827039431d94058f5e22fa9fec01b01014f9606480e6a7af46642c391a6a793208444853bf820a198416353ad8026007409253ab8dfe160438047ab87661eaa9cdc3b728a54e1e1ef93fea6e70ed49df535b87a64e1a9a1c57b26b50a76106829ca63f40aca1a464b840e192a474c3b72809239e106943091cb00b49cd48e3a89a510a457c581115d237e1d493aa8db314d436c48d7805e4ff246ac3af282523461db9424919f0ea49f243ed87a60fb2466c3d3279123162f693d6917714d49d6488f83a64dca441c57f04250f0e1d483c285170ebc145424f8412093a129c20904a50946104825088570f5c215487983f24d0a2a1c5330a850fde1ea83f687fb0f541fe430f875a0c3a10dc207043508661038218842f081c10b428d875e0a32213c3d7084d0c2e1d6830a86130eb4184435787560d5a147c3af051d0ade10582b690630ea498f43bf87520efa1dec3a907790eee1d483ba87d30f4c1f443e587a60f9223bc3d908ed0fe61ea83f887f70f541fd43ff87aa0ffa239c3d908e511ee1ec847a88eb0f6423a44f78a6a13da230c53908c11f2e41887ca905f20c441748219062208240ac8311029202e418880a8ff720c43fd47af90621eba0e5c88f03951f0e44787c290bf223c42f4823911e21e23d6c88f0f59004641180109003208c40047dd90461f723d2c8230f491e6e411879a8f13220c3c447a391061e8a435c88310d522e645d88b890bb22ec42e47f791761fda404c8cd1011230646b88d490ef235c43b481991ae2062403c8d7100d226646f88988f1b237c3c6487591be21d242bc8df10ad205e46f8816901b237c40648b5916a230243fc8b510fd21ce45a887290fb231443e484f918a213a3ffc8c50ffd1e8646287a090e3234443847fd91a21ff2449c8cf11251dee467877a90c7233c431473b91ca1cea470c8e90e752376470873a913b239c39d489b91c61cea44cc8dd0e75155e44c8556912b22542ab48939126155a3e8c89d0aad1f3e44d855683971f3c0e547cd8f9a072a3e5c7d103951f1e3e581ca8f1b1f1c0e540118f1a00423c4c78900211e0e3c180108eff1dfc008477b8ef600423dec1f10a66150c44388d70f7a056c0c688d50da61bfc44288df102e0b741ac435587560d521acc3ab06b10d6e1d5835a89eb14d427a445f8a72117a22ec53908b9118e29c8462884b0f5c212442987ae10a2211c3d7084511e61ec8478a64712ac991504187664102093c53b024d50ae106942aa86f083ca1b542187665082a19c3e128654f162dd93c4a8c707ec9f153a58ee24e929f9c5ed27e54f3633093cca6ff0f4c9bf537d84224df29d1c3ab27454e761ea939ca68b14ac9a2429b876e0a6a150c3b70541098e107826284cf083c1334265841e099227ec53b09f910c61ef84308d0708443414321876a0c82192c3b506490c9e1da8326890b0f84242437387660dca1b6c3b306d90dae1d9836a84670834119422f841a08ba11ac20d046909a610782688583084416042c584220b12246c3e10919121e1f08486845b083411644cd8a7a1332265c53d0995132629e84c8863f0ed418f4323876a0c8a164c21105910b0e10882c2858f0844163426b841e09aa202c3dd0809122e1f0848a898b14f426244c78a7a131a1e5c3b107950f361d883cc87930ec41e445058a761412280c53b0a0113fe29d84fe8a0714ec281545187ba5142a14c3e128515036107940ca7d307fc9f4537b8a7a4dea9cfc211273d4e0e1da93828c23083430854618b1e)) (q (ReplayFast.packedGroup 6 0x1e7e3cf879300e958e62d085c4ac2b58e472183b707623aac6f48eb10af2585473d85e504f239fc31a8c4f18c6182c151963f116158567218eab2c2a5922b25c0b111664db2b24ce431d5637bcaf68e952c063a6c2f185790b421714a5a860aac7f1e8cb04563d9b7a01447cd56399e8258ae2248e8eac3f1fbc3d18ebc9e830f8c7218def1e8258c475583e9106a1e04b0d962b1d0d505615382a916193d061f18e431bde57b4b188eab1d2a39fc6d685a100a2233441e88350f361e0403a85c52c7218d42288eb09c8737bc1da83b7282a08e4b0f8e431d0e58f47174e43ac3e37bc1da83b7282a08e4b09963f1c860b647a0563f85ca58fab23c655283959161d983b72c6d587e1da8def076e16c4b0f5643807600bc6d656418caa15d2b1fc2cd2c2638f2b1ec2cf2c263a0ab1dc08901163bccb018fa0ac7339fc0708de8ac6f09fc13a85f504d55776aee8212ac6b17b43f893f2ac671e6c03b47e98fd20fa27aed6131eb958c6b18857f0afa3a3ab18cfb10b163aaa3e3c8110f8d58be3c085c28fe70a9caa887f311a958b615482a7195d58aeaf68e950d5e572ab14c05100ed589e2b5867aac4b1954a115623806a0fa4b10d50b1d79587e11a961d80260074091561b846e56f2b0cc7170d01585e16d8f48ac2b18d473f561387660ed41db961185860b042b2960f803a08d2b06c3b3076a3ef47618f48ac1702541355609811202b26e1d5ed076a0edc2cd85a1046a017c6e156078ac608d2b02c7dd0425580e1d983b72c0317fc050826aaa3354642e355ffa99217126bdc4e11af557f623b95fb8f0e2112afcc4d71b1557de26c84e115552abe5578a3309ae2adaafad399042557ce2bd86a9283557c629c80d1039521ae43587daabdf1e243ed55ed876a0edcaf5c5bb00d608d2af4c08b2b0e02c2aeac08b2ba9579e2d083f6abcb023c2f68428abc7022c05855d58fb61e8c05855c387660ed4771c1050cc20b2276dd3810c113b2e1d983b72ba939de1d983b7298137be6f78e769d8f15e49c64ec38cae0b0a75ec089016138ce2bc86350b9537beae18ec305b20b3416982db1c663b1c7658ee32bc61af476d857f024206a46f7803304263af4769c7a10fad3af61d983b702f606a46f780b1010602240458ebd1da617fc13555e3ab863b0c1668ec7076a57861d88348abbf1954a7f55dd8fb6576e41d83e8abb306ac99255d78e360e8aaeac09504c557463ea87810fae4e042bf86352ba1574e3518348aba3182c2a585c2ab9f1684ae6c05107f9572e2d09406ab93193c07a8476ab8f00fcae2c0fd0245570e1d983b5058654fc32b8e3305e23b8aae0c717074156fe32a9432ab7b0ed41db805f045955463139550ab770e1446755b987561b4c44c55b786f604d434782b106560c34467880d104956d63b781f905525282ad9c03b07ca52c6a588212ab6300ec01b911aab5f083c106829aab5b120426654df8cbe537aa8ec025289e5472ad5c727053e09641108574a9c30344a7045578f0e155aa9bc50b0da21d8c0f894cd071254daad4d3cb07cd569e0bb86eb0a0151eea3d83c2ab4b056cad1c6d306b1568634f8326ab3f1d8c2858542ab3b0e5c1e754f783f653daacdc3432b215666408881aab2f146461855958b160faaac9d4530e0556463bb93aea9270e04a49558f8c4a18eaac6c5130a2235caac5c4d909be357aac4c13f09995236368948c9a271b4c3688d12ab0f144c21455858da2143c9fc558383ea0e143b29581866a0efaabfc16b06e155f60b6842d0a0555ee5b6850b16bd230e2c383e9118619d2204c40b0812090aa97c1352a5d55e60d09360aaef54fc995557586b655ce40c8826aa0f541c1f454e7872a539aa3cc1fd28f155c62968722aadf0e7430e956d818209faab5c16b284155a632b867eaacf07e49f5876f277620941e1556582ba14443f654e9913253a2ab1c0c903da53349a5d34b01c953be0b594eeaac31e1c23c555fa9d6039206ec03d0185036e0ad83ab03da03740c580db01c21f1c3dc815281bb1efc3dd87b90f1a03740a95549aa9205c4160555d8b2619eaaadc04f0435556614c81dd064d55269cf95490585555e2fe8268aaab043c0f5818caaa71b443805551854e18eaaa7c2a71721548ea91818caa9b0b6c834554b858e4df43308500aa93197c280553b8a2a54eaaa3cd2b1676137469d554590ba222aa07c0c10722503aaa1c2b1274555061588358a9ab0a9ca6a55358c4a04d4a9a553f81f60b02a9ec13f099554ee9fc945328c5544ea898c88aa7336445b484dd1ae954dea2986feaa6b14dc1d5868f05620c3440a88e0a91b1d8ca465533a89e0a7aa98c2b1246d54be347830caa5b10bc0ba8502aa571f2c43047c181ce1f040c65529867a4ebca93c73f0e825442a92c7c5031d548e3e1881ea927056c3699493031d4dc60219370aa431f1437f551f8086030a3dec5190f79547612b8726aa37057427a55198f022252a8bc4dd154d54560528278aa1f087414d82990e9e543aa89cc7509ba2c123c5c46308c216843c58428aa23087414f950f83ba0c92a86c15f06b1531e1c594c6aa171e9441e5509907a0fa2a52c253009e1e243f7410d821a5292a83c5c72a0b1e0441a550382ae1deaa80c03f00b60092a7fc58f0cfd51d60fe9474a9fb156c2b5867ea9f705ac1248370a74b) (q (ReplayFast.packedGroup 6 0xb546fd5659abb6229a243c53d0a76121aa14c6552851121e07e84869c5b0f849e6471b8e3606b42974e0f9c5a0bc46f64df39c1e51446f95657807637b2b2ac57d0a7a572c7079451269e37cab29c57d2b6559463b18702ac9f2f1cb26c50b177d5926375817706e152fe3b286d1297d590e1bb82dd274558fe1068240ac7b0f94b18d5050b8958ae1889333058957deafb8aaeac37016410c560d8b625622b01c81906b157b6af682db05ba40baaf6d03305e2412aaf4c6df09f918262a98608ab87022c05655c186ba0b1a213c08b0bc6109aacac5e5280156261888232aab7168caad54f58b42171a3f0c7e10efd51a618882c4a0531a84ac44f65806600b48144e1984b605cc1b54e018b1600ec6fb82d31c023d147b28e18a01f162c01d8f65a6ce128ca7a4f4587660ec40d68f4489f313e4a194e738076565271ec7710a85378e1d983b12b81116608f8da308b23d2416c8e4e88b3116408f8da31c7a37dc16c8de29cc71e344124e3da68a398c71e84b1096a3d648078f649cc74d1416c84a31cc60b6c8078e72a72709b47654e4981ea39229b3c58b0076084a9a2c58b2b65403e1d983b1035e3d1638c83a29c93193c23c4459823e368c22c8f4505b239227fec7151fc7164c3404459823e368c22c4f799b463d861698f489d3f052c03b4e8b8fb620ec717c58b00760fa222cc2d305d638f208fcda31d06116408f8e2f05aa3a2a08fcda31d1e37a422c8e8b1d060ed41d8811f1d3e0ac41bb8cdc9d3f3a3c08f8e9e9d6f501c453883b07c93a7e1d983b70762328c67d8a89054639fa08fc0430922128c08f4e7b8a920faa22ccda31d063a3c7b08e9f01ea193c6f48f7907660ec475b8ecb07420e7c73d81a9035e38bc7f184591d613f8e01c8f790e9a1d1430185830e3a0fac41d900e9d6f3a0c6f48f7907660ec47e18e2f1d6e03041d14eb7807237a475b8ffd10763f8a7e1c1a902413d866f48f611bd23de47e1900f1d6f0b7475b500f91620ecc1d88ffd1d960e8473d86ef0e2e3ac42c190018bca183a7fec8b107660ec4139826d1d6239ec2c185e501820e8c377860e9f8700e46f483b3076220ec16e8eb71fc60e841398fc29fc71c5c7e1c3ed1d613de62488e9f07660ec47bc8ea5035e0e8c38c8eb7096a38bc7c0c0fd26493de62588f619c5e3d4e0218f52823f3a7c75280fd023d3d762ad96269ea706a49a64e5da79601da3c7c78f1079368e6d18e5d1ea637a222cc459088a3a9474d808f0bda13ac23c886708513d4eae18e8f07660ed41db83b1058254fc161801f1c5e15ac32b826b1d6e39ec7a98f6107460e840d782731eba3a9437a8eb09ec33adc74f8e8f1c5e127c3a683b30eb21d141d886ef1eba0e7c0d793451d4a1c742228e9b09d631ba7aec2731d621794721ce431162183a7a9ceb71c5e0bbc7454effa6a6086272ecda31cba161c7474e5d9b460ecc1da8ec31d6d368e1578da30b161624b064da39b46370c77f8e5c9e8317943054effab8656cc24f84b51c3e3ff277bc3eb28d211da72ed5c31cba387c739849d2b65390e41d937e9c3f0ecc1da8ec29bdf007c1604dc387660ed4a9f4da3855e0ecc1da953f2c1a22be1788e4e912b179445744699bde584c2344785811613ac21444699b4611a444a857f1b861e14aee8f488f0b370c6d18f0508d222542bf84490866084c7b08f530fae18d42f187849b87368c234803b00663d242258df69b5b4e4c3054da39b5a112c6d18469112a15fc6f795ed1b86084c70f87d71e364e0476385e50bc63bdcb018fc29c3f22542d08dc31b4611a42bf82130fa61f6c3eb87d5107e1e8c9c087812712370c6d68da308d222542bf8df50866111c78f8f291bb74db42f195e89b87370c7128dad1b4611a444a857f1e6a084c3ed87a308663fa404580ad01c210546ed4dc3889236b66d18469112a15fc6f795ed1b8601b410987d30fb61f543be879910761e046d68f9b2c7a1684b1483fd1bab13642e34dc39b4611a444a857f0426368c23488950afe1f6c41d83e90faa1e046f788951b8611a42bf8dbd2c363dac35785c69b4711a40168033007637bc16682db1b4637542258dbc9bab390c6f78745076a1d4c1db805f2c3608d47c085590aca1b2433f4da39b46586c6fe48959c8637bc44a961b1ef211a41668f5c912b390c6ea88951c3e3bfc7d88dad107a1f7474a84689dff112c44a4e1f88d2390cb18858508ae403a44ace43112a403c70f8e43089258c270fce43112a403c2348dd5005a084c72187db107636b42248fb09b5b11a401683e8912b390c70f84691baa00b42c288951b5a3f8c0458eff0fa61f6c3eb883f0f4620ec9c084290162183c2899001088e0fa47d84eff88d2161474ac02d042536b6721889508d2387c2c28dd5005a580c77f821301121f4c3ed87d726be1e8c9c08251015a182c307862701c21d849b388d4912b17942f18eff2c063f8a234c8951e8211a46f48035082a3a3a44ac4691e8236b40148de888d311a47a096432c7d11a6b1f8def1cfe58ac7218eab0c6a15e41da83b700be08d42cd85652bda3a547a080090002001c01c8e2f0b8a227c45387810efa20ec1fe83e5096e508c74f8469092e225475285e308863a6ab15ceb108a23d047588de9006a58aab0ad615005e00a470356159b7a00d46d14f41ac2a3d04b1fc44b1d1d) (ReplayFast.packedGroup 6 0x357c6ae8c6d0a161434b379667177912eea148dd90c9a123c25d464d9ff6373c7e58579005201442d0864d108621741fe464d909e193242ec7951146375403b464d8f42279225dc53d0a6214ec2758d671a8e35745508d6903f60324312876d0972366c7eb84630bc612f425d886110ba1e143e5873b10a203cc32695609bb350a47fa90091ba63f3c2bc80510b4212e41fe877d113e4e247964d9f8a7635f46b38c6f0a3218746b64d7d8a76145c28d8c810c3a36326bdc4eb1c912d569c68e3a93cb4e046ed47b181f60b1a29fc57f2961149618887e689e7195cae044459d7a542c1f643fb8a7a0516270958a819f033c8018445028a3ed4a148ff907f612e42038fd287f71114a148ff9091e05147da853d0a7635742758eae819f033c0a2c44528523fe4248967309e605120b2c0590b520fea0a2c3eb088a50a47fc87b10a7a05146af84b91fa60594735814b081e37620b2c1450a7a1114a148ff91abe12e441e87a5088a048429e8fd328a23b7c29d8d6728523fe43aa81e502ca400c2758fe72d0e3c041508b55197905960bd81ab0a4a388caf18fe6828b20cc431844528523fe43d88d9f0e8614f429887510a76135c2708d4513ca35746b186c90a7e3594285900302ca05147358d7b1afa3d7c3278476828b07dc1ec80ef028a03343e588912b3d14fe19487b109ae14f42708d630a7635744f28d4503ee218c22294291ff20f646cf85311afa11dc066864f1ebe35ec7358145021e2ef47ca83750e320e6c8018d2309da14fc73183be9f2b07540ed852d036935ee222853d1af535f622294291ff214f407780f51cd63d7c6bdc7e70682309a222d017088a3ed46bd8d7d1d5f10cc7f34d7d9afa111c8014d7d87b614f429d84eb2d1e3fe2222d0172cd61114279c03b1d5d111680b931f0889059627981651fce5a1c22084431e02404c9f88e228a4b5a1c2218f011d7a388a222c4451cd6405c2c383eb107221fc3368d7d20063e54b4685249f2b13843d84d7da02e04840d68f9505da3aba222ce6b202e35f432295f90b0e0fac41c88b5107a1e9433a844520065a4c80986f71f2a5a560d68120ad271134801568d82f60482222c53b09d6144c37a8fe7202611142f984311c46020c0584d7da02e14f429d8d7cabf3405c29e853b2d1a35f6b498ff89af71ec43a1853d0ea214ec3608d7b2bf235f26bdc53d0a7613646bd569387c25a3e9e68f5f090e5a3ab46d0170b0e0fac41988630c8a5a34239484b90960fb2b48c06127b95a3e16e8e6aa6f34de4214566b896a1274b358e6aad1b14ec6b387430ea21b0426a8d6aad1714ec5e38d6d0a1a35cab44c58326b55a1e29d80a1814217fc218568581f659c632b82c6acd31c64297531f85e23aba5b0c6ef0a5d2d4e00d80c28f6359c4b348b6116a65a1c36896710cca14ec3d886ef0a5e141c6cf875503ca14f40ea81db0a6212e425d8fd328a2119c5a58b3f0ec64c7cb4281b106ea1bfc46988990c520a7c5875685889e1ec298fc7510e864c7c3648b532d0e59c429d87b116c21bbc29781ad2d0a3e52b43c53b16ba133c5a45685865219943a581db08ce2d2cb2f837f16622c9c19f87e706dd59c63a187512d0a1b04735931f2cd7121c7fc4b618f622d847359671202610d422784471fce388c7da80310b0659ac1f5883727024db2067c4471f69033606680cf0ef559f645a867496c32d4c29d84871ff259f45b0846716a159f6b4387b0a63f2d4c29e853b263e59f2b43c52d02415a1680b8b530e861d4436084ad2cf959c622687b18f62400c29d96710a1614545a45671a00614ec5ae850f1695599615496649efb52ec37e4f3386ba0e825aac2831e651ec6801853b0f622d845b3850916a11ec675796711cd63df4377900316a600dcb42817b072a5a1c16c8f5f0cae5a0c1638ff901d2126c08d87b110fa2d5426a852496ab400cb388e6b2d0e0b647af96831ff2126c7be9685072a195c1618b5515ca0d045a75687ace239ac1789016ad0b59c4735900305b23d7cb418ff9093659de29d9676ad0714f429d8e2cace30484b388f7cad03011c091567d969613545a74f7d83aa076c7ca8f7d2cfa06dc0218eaf05a63d7cb3fc0fb024559f60908f7caceb0f3c1a44f7d9f2a39ac1758eae96ab59d480b8b551ef959de5a48b4b0a1a2b32b3acf7d200614ecb3a96771d5e0b7c17282cd1f2a39ac7af865701f60b1c1c88b0115fe142c583567b8cae1a02b3bd6771d5d59e69d78ce2acef59dc7be56759efa59d4757967785ca048473556759efa59d4b38d0030a760e745808aff0a122beaa6ec0d129b92d561738eae96a759c4b3b90030a7a14ec5a9850916a959deb3884471f6a59ac735848709223fe2b3acf9505be3abab39c58b1d5d59c629e8b46a8db51b42a1566f8a7a14ec6b285091afd4d069a0811aacdb1394438c871106959ae25a849f202e59a6a148ff8accf0e7439156658ede18940fc94710785598e3b6946328db51b431e56618ede0ef2a38d4711055597e0fe87710da2142c1c295bb2cbb52ec37f565780520384afa807a9c1f388c2be8e0f2caa595c1f5883d0fba084c6f656558922121c70b53ef81fa1232707cde71c1e379c71184ab27de1a8c01c857d07d620d43c09654acb70c441a253ef9bce596c70293ef0cae37ec16c8decacb7379c2c9867f0cae)))) (q (q (ReplayFast.packedGroup 6 0x4fc479f8893069e5a143278f0698fb17949af88932b2a193c322834f1e9a5a147e04b5585ee202440d4a019b1e14346c949f7800e5a1c0558eea810700cc067857f010620f41f489f6810714ec00385f30862007c0418015015600cc3d280b102f6047471d49f7800e10f40558f188e3757fc10940ab800e10dc0039687014a09e406780090fae4e043ed883b006615fc21a871b201210cc05584a307d51c6e29d8635271a18346438c830bca142c77e40ab9f763bd42f2938c800f033c05580070afe00cc22689f700121f6c41d871b088e0fa47dd49fb82f602c238dc0cf0afe00cc00487d50f0218d438d85e70b8927de0558007089a00cc067857f1e463ce4004871b8bc6022c4fd446b8a761c6a078c0fb023900260198882800f02ac07889f7089a033c01a84871402001c2238faa800f111c2bc80350012000c003853d1f4a3c6429885e30c6a4e34455883f112610a4236846b1ac128062238fba93ef02ac4fb844d1d6927de07880ab019e27dc2438ea3140218d47404a018c06029429e853b1d76217413f8c7318fa119c64149f7815603c474e80cf0af2121c4fb84470bc6022c1eb80cf0af214f41f48fab0a623c643228635271a22ac41f8893085227c42338a0093ef178c045853b107a20dc3d289f68f8307b43e049fb8a761f6c3eb87a313ef4e04058860f02f62d824f4c03f285e048a4f2c5a3009e0862436cfd728a23b8242ec1ad0a7659a23e8c5f504d119362d185a10bd339e4a288e9881e302ac72d84471ca600d4067857d07d220dc9c0844d1ce2178c5aa40cda9d6039a055c0a503aa076c05580cd1cce06cc07844bd9c820b6c71840f19cea033c3a187510d821aa425284bd1ae214345e240cd8156033407885e90c9a121c3a187510a761b043e884eb091e35aa3e8c74b0e8614ec7ff84a51ad635c42858d7908921c72326c0cd015603c42f484870a7a14ec3e88fff091e19323e8c6a9019d17a60678ff10fa21aa42f447d18e861d4436045e99fe2121c7ed8499090e3f6c29e84071f8e12e46b145e78a7a168c2d08ed528a23f1a2a6d52b08c114c629e85a30b423b3ca288f9e81e3033405580cf0e861d4436080f11f4a3f0435484a5097a13ac2438faa897b14ec6b5448d89e213bca124165a8a2106a078c75101561d0c36080cd019e0594354854d01e1059606781650b4616842a04165819e00d42be84a307d620cc41f8ff1091a20d43c0883d0f361df41e987510e861b0429e853b01e21ab435386af1f061f4425e85650a620f849e683f31ece082c44981651dca106c11b944482cb14ec9ce816509aa136420f8b5c8a6336849a980cf0a6215047ec8207112617b42f385e911c21fec9ee840f009637842e2807527d608623e8c53d0a763ffc326c4eb1ace13546ae454d806a15f429d854d0b4616842a084af07d635ac6b888390a1659f22a0c53d1dca51447ec40f181e23fc425184870a763ffc2758d6a897b14f429d93ee891b14f429d85530c821e149f78ffe81e300d42be874b0e8614ec25783eb106620e445a80f11ad635c4285850d0cea35e45e286410c8e191439083950f623d5a078c4af0afa0f4c29e853b07c24f3407e848d0c8215ac2ae86750dde1bd437c80f1040a0b6c4498f631eaa3d1c2f68eed08df09bc30f40f18afa0f4c74e8eb51d0a3a3410588930bda187c1378e7c819b02ac066803500523ebc20a8dd2819b40342438ff50c8a033c276857b1fc2022c1eb87430a7a1d4429d80cd2012178c36084930d52358c6b589f708de12e43e880f10021033606684491f5d033606684871fea1914276857b1fc2022c1eb853b093a0fac419883d0f4a224c2f684bd1dfa31bc29d861d04de02c46b683891f2512f62438ff507ae14f425e841f1a8913b629e85a30b4212ee76c94511f9d02ae06784bb01563ebc2be803507d220f43ee84ec81e303c47e744ed84263aa225ec46f0ef603c425c8fce81e314f4a288ed9081e013c6e940cd840a3aa2055c0cd0116029422d80ab097a123ca148fab0afa00d46be80f0897b022ca1484eb0a223eac2be80f3806a03c605887a52a1102ae052845b019a022ca1480ab09d63eac2be803507d620f43d280b102f606242898f8f0e2e5a2a06fc5f50c3d02ae066808b285202ac7d5857d006a0fac41e87a501be02c2055c0a508b603340ea81db0a7602ac07881b71f1206245df40f18a7614f46ae89e91a8e164c04583d70e2e3a4c34080330aca195c7a68d7b01ea21b4008804b07ea4f747cf40ab8a76351c6b380a508b6164c30180cd011619940ea81db0a6215f401a83eb106620f441c883f10c61e9443f87851af6154c2f4847901e203cc06f8bbf0a4602ac0db86ef0ec603240fd83750dfa1a0446c86571b32072a06fc0a51b3e116a066d4291fb63f847d2857d006a125c1f5883310c619347f68593019a39247aa86570d021c5c42e81891f1903367f094291fb6125c7f680350afa0fac41983d90a7a13b42a08d5f1a9227ac23780cd1a9214f46af8d9d0a6212f425c8fc708be103c4308aa31b96037c3e54541a8523f6c7f084ed07b2367429e85310a16143442e8d6513f6353c23780cd097a12e42a087cb10c2117a42ec0a503aa076c30e8717036e2dfa326c0a5296d12eea1480cf0e961d0c29e853b0892105420384bb1fb63f847e3848f0972) (ReplayFast.packedGroup 6 0x598a2abc1f1031914fe0f8818e87f70aa4534429d85e20b74742420b841650a42ab829d088e3fd214ec55707f6082c2df829d0212001c2238e1c853b025c10584b9088e16fc6cf853f0416155c1f18dcf053a3aa26e7c53d1ba6052c5a34557812e0fec10585bf1b9e123c25c85070a7a07540ed8dd9177a06cc08480070aae13ac2198e129bb3123c25c853d0aae14346af4dcf8a0e0fec105942903aa076c2df8e17000e042429f81b3082a373c0a596768aaf14f429d84b9091e35721fdc44b041739ac2df83fb1b3e121c0038e3b0afa025c1058dfb1c2e37b4b2a864f01ea12e401d8ef6841739ac2df83fb1b3e121c04b8dd91c7615f421f84391b3a0f547428ea31d6a3a7410584b90c9e03d424885e30aad39f625c95c89ce306a404a826d2a3d39ae2df83fb1b3e025c1f980fb0836398e01f812287f70fec71d853f012e15f401c83eb106a1e0429e8b4716961354ae543fb9c7614fc04b857d00720fac41a878107f6572a72dc65728d138ee04b83f30b7e106c71d829d1d2538ee04b85bf1b3e37642438fab09723eec29e8f190c6a36045ab84dd1ac1388e32b867a9b8f593c5e04db385c23a32574cae91d0a0bac7a34ae985b20b54746486d83560482326c00107d5155e2ab8476853b1d640f282f105d60b9416c864d1dca3e647c18f6700be08dc18895890aca0a72326c2d905ca0bac20a8ecf1f123db47a682370cae1d540f2805f062208b4161835d0e4d14fe29f85e78bce50a425584951f55179e326853f0bce0bc47e045e78c9a14fc084853d0a7612d4a1d83e1279a179a326c53f0c9a3a4c25a8eba8c9b1934a148ea28c9b14fc24f8e928a7f111c29f45e99d76179e16c8f668a83211c3ed453f8a7e50a425384ad201914fe25384951fe9025e04b846d8a7a17a204bc53f1b6610fc2df846d012e150432685e705e23762326c02d0afe4e24276c4ed1151179e29e886c812f025c236c53d1e3a514476040978b7e025c29f864d000e37cc6ec853d08da51442a8c44b083511b62df82431dc218d461640978a7e36cc1728e0f1cb6388c1ec857f040a10fc29e853b0b7e052c16c8e3b05d6195c04b94511d82090cb2b8ae915c62bac5738df309aa11b42e3889f1126177420f8dc6812f154429f8db3005a15fc7688f1d0bce0c44b2b8563058637cc04b834f06ba3f1c77c888327c24fca72dce5b2852150272dc53d0a760f849e682db1c75371e04b8ed48c9b16fc0038df31b3e14f42438e230c9a51446e38f9f092e113c7e74dc78b7e001c2258df28c9b16fc6cf84871c46001c6f9864d1d9e125c2278ed88c9b11542478ed88aa314f472d453f881e10547cf8e990afe16fc29f8d9f090e388c24895b28a7f103c74c84151f3e14c601d857f095614fc1f544ed8fba220a14ec2c306ba0a7221fc5bf0b36168c2d0843f1b665a4427680071b3e37cc32685311c760b4c7e18f8a8a63166c2d185a1087e36ccb4884ed0a6239c47074531ad2239aa276c5a30b4210fc6d9859b1da2193416c82e51c76398c707443f8b46168421f8e3b09da15142df864d05b2001c6f9844b2b6614c221fc4ed0b42168c3a187510b7e10fc70786c902a21abc5a7454f803a0b1221fc4ed0b42168c3a187510b7e39f40a5843f0a821b043548b4e887f39f432b843f05d6193221fc5a30b425a0c7118e7d01de052c015854f0aa2166c29e85e728a24f746e3843f1d9a012c00e87911be61dec163808906ba3afa2f3c75503ca3b447c58311058a0b0c00e835d0e4e08d221fc5a30b425a0c71180ef029600ac276854f0aa2166c29e945127ba371c766804b003a1e443cd877b058e20f41ae88d71d7e14c4047843f0bcd39f62d085a30b7e001c6cf8df301f6379a71dc53d1c7539c62d085a30b7e001c6cf8df30c9a0b3416f8f51272e3e2a735ced11cc708dc02f95889cb73e2ca288ecc89db16842d18e5b0a8250a42768e23092214c272dc5a10b4616fc24984ad1cb6388a276c5a10b4616fca148e23092a123c00384ed08aa37ca72dc4871b3d38ee7a894511d89388e29e8ed728a23f2a6e3d3dd009601da6d9c53d1b8e51446d94e0f8a7a3dc4a288ec89be714f46f94de78086048a326c53d0c99378604a82669bb7164cb0c4dd9800e11242288dca9bab375416682df1e8d37567b482d31e85372e7078e0a9b430c4416140978a76025c2184d9f9c62001c6f380cf1b3e112c7294d9f8afe367601d95dc9403030409049f7858a0dca44acfed09d63fea041ca0117ad001e0038437010638c44fb8083000e033cb438e7d086a3aa444a84331d2522562f280890af20f4c01a88951d76121c751849727ea4fc4419883d106e0d3c43187a527025a14058860f1d0a144c7244d9b8a26366628c8d669b1f5414a034d7d8dea19d244ac3d3095e22549c293f49a8b19bc6bb4c7d8052506a4fbc0831d6902ae00f81248107001c067808313ee02ac7388d4518fa121c7fd4d458a7a168c2d0886c98fb14ec102857f1a8a31f42ee84311af7007c00a81229a8b00cc2bf87d3042531f61ec935f112650043278645069e3d8cb42901a815702ac63e8e3a9907013c4724c7d93ee001c05580cf18fa121c7934c7d840a15fc019853d07b2320c78e94511d82168c10987d30fb610ccaed8c7c99070f642f285a1086610d478c8f2d26b60fa424b86f51066)) (q (ReplayFast.packedGroup 6 0x54a410e888ead535b74a8983430e821d3c2ec86c8aa27544c35196a92dc631c2b54d6e32d522bea48ec919123a15d2a51d4a315f6046456056e5827a132ab71c4df09b62c02b70c6550cfd5b7e1ae82c0adbb2f8c56c96db89ba2f82b6cc16d09155b5e06b81e6adab149c28148c985621a2417a88c9100a0704b6a48c985ea2014403881711920d6439486b0adab203478056d38cde19b461856ad89965ab426242678132099ab68c6d102ba5b3e37f96cd8f8a0632b65c6d306ad5b260878b70ad8f2044186419182220642b62c16d0a52140a295c52b29115b0e64c82b1194d4ee608793b8ad830ca412356bf901a205c184828306ad5af609f8326a7730e249dc56bb8ed219b4ac9c5191ec60e24ac956b9821e04545e154a3821e528ab5bc06d04855126a248542ad6b087412056b3867e1b0ab58c1f703e6295aaedc769187d3b262708bc098c73b2463196b123e1232e46595daaca32304b2856b185ba0bc48d95073a0ae0b6c83956af821e3afab56c13909154ea60eb83268f2704bc780477f8f261dfa881c50309fa05c4a0e4ecd8ee24ea44184c639d92442a627cecd220529ae121821d0692091a52fca5f14d6313c63156ab89ae358203ac0752c715aa626e84e118e95a9e1408234ad4b04040f343ff8b520ffab51c17702de122ab50c54b0c155a7e09f83249dff3bfc3e9569b8e921d041ca8722ad330cb453e4edb9db61f5ab0dc5a92c350fee1fd8c60aacf559c63f55b3820256ca3fec7fd0faa084aaf6c1ef29df0e1c4674be5a9de2f92769c0331da65822adec033015e3b4e7698212a08b411416c9074a3074afc16c9182a0870574a929552919757b482382d920ed06f6b4d9042832756f42814191832206f40c947038cda1d843df87c311962364a0587030e625a62b4ec03704255a6e16c907297cf2f9c26d8be0a1af0b6c86b53b98a323d8c9dc8192ad3318d43585509aa122f92b4bc7630f795a4e26b8d8697f30cb45fc568fa3520b7487e51e1a3c20ce41978a22a3c32a141968a329a7f2ce419c8d3ea35f019c1195103a3c2440c16e91aeacfb2d64b375673a77e0c9ab37d5c11ae959ae0fb9016acd32bb461684dd1871599e1c680dcacaf149c38e565582ee0dcab27c06b04615476033951cac6b1d243aa87410e9e18449cd5631945e5866ad68a32abf3137452a55f1843a0d22aeec807101d54160699504abb757b482d5539aa725706ae08b6309b62d32ae0c4e109be35ba6a2c66d1a8952ce0ec94b3053156f60bb816d074956ce1af82c6ab5b136c51455ab89be2a8aa4dd49b190d56963a0874f0d912d4e0098b52ab3b1d043a786c0ab1b0fbc2cc558b86720cdc57c55899602135457e557d85ba46d2ab3c4e109b231ea63fcb051912135c63f478f8f1e3fe2ab0c7990fdd54f62ad85590c5d52de02194b6a6ab4d5410c48478fca211c9ce551d862e08caa84ca4b054e2f6aa83c02b20a152ce1b1809d2965541604a8298a9e32be41548a1ea9df2f741528bdaa9d7299c1548c5a80eb505c03a54d18b464f329e5c0512795533e1548a6ca99b31dc3368c74a96f06a408e80c3803e030a52fca5f054e0a945324a5f98920aa452f54b1821e036aa51c11516fd52863d195c281670d0c33e40af8166000c05753cb805e4f2aa4dc4dd18e54f2e03a93cb119952360b5836ea8cb0e145f4545d866e0cd45b44c4f8546313a537c2a914dd50ee149862e98b350ec1c2837718b150ee62a837f18cd3246339866f1921507e07f82c4a83758c41f44ed981fa3b62a09c6a30cf94fd62d185c4a7e7507c5ee53e198e64f8464353ef801e02c22a7c3110a9e56229f0c4dd16054f362be9506a71b0f5cb1a5389ab5e54729b9d4032b554d6e10894f0a63f0a9ca0952fb83f252828b7c57126e53c9e34c8f269c03368c7004d7d8b0235f289cc03507d1406e2bc9388a02f142ca4647f38c4e1fca809c76f29351ef61bf87bc91cf56f4473500389523ce276fc5ab1dbd2d668158b589d3b07ec74e4ffb8066084a7fcc57d28b93fc601a83ea9fdb160c9b64fe7875e57c27edc50d2b193f5e15495668f9f0e443e74fd383f2533a7e5c1fb29453b5609d8ed49f8f00b44414f6580763d927dac6992b593e561c095a49f270e4ca774f8d8a5255f27b8c1ef29a13d8e0f894cc91af0f4c46b48c584122312418c7711061271e7b18f71138e0de44ae4f7186f60e1c4a54f63937a276c1c0894c9ebf15f44664f55811217941284f3f89560faa79cc58707d53c9e2b98571027a009420184ca9e471a84a9e4f1d8b5616b43ad4f198a325192783c1ff2b393c06344830c9df30954b244ef7812a02443934ef58a8655142314eed82da1402772c6e31dc93bae0eb81cf03653b960b6847d0a521402770c5f708613b7e2f7858d0ae93b66294848a9daf01940f34ed584460c92768c0c908bd3b3e2d182189d9b3b3416d82d922dd3b3689c82f125613b2676492c105e244f2764c2db05b24612762d2fb05b64a8a700ce011c0d24dea6f82c6926b24d449b8574940b281426b8a0e9d8307f40fa8b649d7f2b5408a8bc49b07360c08c810f1661360e564811517552d665ac8b6516b2134c6c14eaf85620bda74ec2a7018e4d2ca3148df8ee2237a740c0c90c4a118a735c09504d138ee3a087490e39384e3b986c09bb307fc1e64dcf8c4a) (q (ReplayFast.packedGroup 6 0x1ce468d8b911b2d1ce6153876d19561ef466b463f8a3618fa381c3fb0c422a4c1ba976707160e6455787390e062c241d68689065e1fb45698b2b16d60ac4369875f19911fb63b3976f2eb51c0e407870309c233c2381c1f3054e2e146498c9f0672056c64b851b0e061fb2407c621075a0ccc3448c9d192a2f5c5d2875f05621b4c3c9880f1022206444d81c506b1325664a84df1a193256087812f0666325264ec2a72e1e0a9c64e84e1021e19b41998ca72d863abcaee8792993b04bc1998cad021e3256158815b2dea1e4c39a9603101d1ce6bae8739193a33d239cc1f30e720a9c5ea8d1b1b2e043c1588b91aea2548a39cc12f065a32ac5c88cd70562043c7ca96f510361ce4b634aaf8c42478464a8aaf1462288c50d8a25146a1d9c1d6868905621b4c664cf951036206440888dd038e3c02557cc95155e137c53f4aaf992a47842708ab91516290c5578a78992b5d745428a47151e2af40f5810f05625ba45534abba87a15d2549cabb07f61d0413f8d31079e073c64a8a9319925d6c2f79517054e58b4b3e55178bde58b4baa4cc995260fec55d827f1a621d041e781cf192a0fec55d827f0c0613846648ad32d765ce2664c603054e2b0cb5d861d16312a4e1fd8abb04fe34c43a083cf039e17bc5494c958bde5d7464a8cb109ae58b46644a93ac5a2a4a698d517069234c2a8bc3fb157609fc2f785ab0c5d3256bae9517156d29c664a8a70976b0df41bf8bb4aeef1edc454575f87123462ad6c6d3151556ae123831704852aee55d95ad2eb65d7cad55775854e32f2ad5d5ab2eb558b6a1e862eab8358b4ae08d28aebf5d7c26f8cbc99ab2a0c1518cd4ab830a8c65f55ad99622ada946d143251a0b648dc4a7b94f62a6255dd5ad2eea2aec26d95c1054e2c3abb8c3992ee156b6ad68abaaeeb138455d4d31848e090402f971c992b32541548d30aee71874391576d889e1c8a55dd75d07f6030455d54598eae1d54ba4945904692aeeb949517014a5db43a083fb07320f3c0e784d7199250f4317949b2a7a17bc33f8aba999359f41538cc8aee318743f1576d83ee5db46cb93b917a95dbe1538ac316161ef458c576d854e2e449dc8cd6993b0a9c64e576ba6f62a4abb4c339144128e61528a38aecf2884b9484e1198d5d96082848a952f5d9454b8339144d5d9619a83371465325664a8ce0aec32ecc6a0c2a717112a0e6a082a7196929f62c58d9c87ff01641ff4a7194fa29c45414c95854e3252bacc7631de929261c2838314915afe48482a511fd34c61518c9a94e30a945384cb199a20a9c6c84abb8e921d049d34a7b94f60a9455d4aaf8cda5afa549d5f7155e5d6c26a8a2a94ef32c45498a76998f331cbac4cb199620a9c1518d30aebf0a9cae04cc7aec20aa4baf4cb199620aa46635759aeb22ad2bb1ca7515222ab61528aa495272a4c1528aacaec334e41518cce96132c841538b08aebb2da4afacb17054e28caa0ad5f500ed2886bae9415144e0a94510575f854e32cabaecb3914620a8c58a575b96262d8c1538a2eaeb329e41528a94aeaf5d5466884d719915d5627084d919895d4e9d781cf06495d466c88d970a322f52ba7cab11b120a9c6665741ad2e2cb2b9fc2b12a455ce630e8b6aad7f043c36996be903b22e440e56a58eae1d5407f96a4a2fb45f48f482d925715cbe1918237064d5cae0978308ae535ca4b95973f09ba5d02b94d66f2b825cac26e973ead275cbcb4997292e7213545ab5693ae5e5cacb49973eae5f5cbcb94973909aa2ccc1528b10ae53138426c9728ae5f5cacb9f84d72e5d55f6abe910cae7b195c1624ebfae7a3afaba6c2db227d5d2e2d0901aa797160c9e5574980ce5c72ba3c1fd03e207dc56457458bf209aaba1d33704855cfeb9f8b68ae8334ac1528cc0ae7f2cec1528b16ae7b5abc08c8b4eae7719bc3368b50ae732d8cb9c8b36900f201c4135739854a2c4ab9bced522dd5b961f096e497530ddc1c1838517515cd613c827f072209aab99cb3703d62ec2b98c20f04f15cbe66482a51a655ca6b948cc4a4534ffc2d9841aa417482c1419228ae5b07bc1c1970129f2062a5c9d72d054a0e0c1c28b92ae5b0e0c1c28bd6ae3b1d5c3a487550e825c72b95cd911a760a9466857299b020a946975727812602440f3572582020d7c1605723856254bab90c4830a015c7e04e81e6ae3b509c11a571b89aa2d1ab8cc11915a15c5e09f9529064d5c560ec8372ae27138426f8d26ae23083c10889d32caa26f2b5bc5bf2d6d5c3e26f8b8aae1b04a419356fd8da2144c0ae96fcae17138465e4b97821e04545cb570989b62cc2b83c51515c956b627095acaab3083c10682112ab15c161c19564ae07217c416570183de0e0c1df56ff88fa198ab5fc12f1d5e0ac4b5f8804adfb06343e2c7c528152dee1c1837716f55bee33d932aadf30c8c190813b04615bde623837718915bd61be80daade701b40a956cf8a365b3aab8c7490e8255c2b78c15b06fa1fb2b77c20d04220c82b76c5ab0bb55ba628d95239f2a0e040ad9522a93715942b5862e87f70fec58183fb293540a609f96e9205145e68bc849122d15bae1c48b7cadd3198419356a9843a53ae1a0823e87f75aa41fd96a929d653c2b73c32d18a153aeb5484dd29d50f861f083dd09895b8e10e83410bb20902a94c21107c219842ba488f867a) (ReplayFast.packedGroup 6 0x84a099c32f05621a24369875f0cda203440288c711a63abc17a86b10dfa15e4099881b06b2071440a86310b3a00dc38d41338cda1b4c3af82b1065e203446986fd0dfe1a2446386b10af2201475782f5006e204418583331e02168c0e38133102a18c45b184a70a32046cbbb85c4901b203440b8a92aa370ac47ca8119155f2abc40d54978a22546a36cc5112aca525c36c57c9871e5082be3c1cf275d5f0634a84c4a05b0edc316875a9f23408c81682db203d05d60ba97c09c973e447c384b11c955496a9286feaf8b194c32a8eecaf7305dca5384892f715f0e0bb97b98dd60dbaa90c51b2a4218fa1efc3df0b265ee2be0c171004952f6a5e83bea94f05dca5357bf8dc61b9c2ba40ab802a02aa2d6c5ad0d3215d2bded01b1e2d000e29c853500052146bd3818510a221fc28f57bb83ae1322bdcc5f30ae95ede42095e6af6b14e429a808f0bda10aabd9c2812bd521eebd6887b2f5d000e421877d109e20cc212800307d15e9e29c85352f4d5ec62f2824eaf5f14d429986f50a395eb629c85350bc6108aaf3c5390a6e579abd5c87309c95ea60048e2aaf4f022c21257a58a6a14dc077847490f720fc43d4abb81fa00921edc3db07de2aeabd1c77d2b9d5e8602883f8811b4d7c046825302be1deab99c52d2e655e7e3ba83caaf3b007411182c0af37178c21457998a320e1c7e547f184121fc2766c1fd1d995e5e1da86970eb55e563b685330ff24eec3fb888d116e1ceca3186f10c754ca69948234af235e4417882db226d434e85d82db21a55e4e34e84caaaaf0d94aab5791a2020b748d6578fa9be0b0a32cc65d0cb21d6abc6c6bd29fd1ff63fe82acaf1716c411957898ca619443ad57878d7a4fb2ab9d57306ad51ae068946aaf0b1a4c3488574a8f707e4a3d5783ab864ddc213547ba8f6039abc0c2a919395df62e6977caeff1b7c36d87471c2619e4b56840127655df62e993b29e531dcc38e4c1ba1460b748594bf59e2a3ca478884a318ad296633b8e1289071a54265407b8906141203cc07b000201e2526ca4d17ea29641518c1aaec74a142519270ab835704bb156d38b6e1d6a5f7d6d32ef91da63b4845a949b2fbc15482a514992fbe5f782a714a55df6617867318855dee60e8a5b055230fabbcc20d05415dbe0fc95dcaed70dfc1c28cfaaecb07e41e05761a8f60392b13c5932c4e187abaec65509095d6e5338c5b2ea30aa46394c5798b60ddc62b56c3ad8649ac94284b522555d3e2589268ae7315642b1861ea4ff49ac93f849f22555cce1ce861d0e4959761c287652cba560ab39c13f1e464decab39672ae3703040dc5717814a09ea105c20b019d52663b7949907795c4e2c685630be24f642ed407580a218d42bc8074ae1f178c7635709830a0624890569f87ba5c22b27cb6f183e0e046014baf8a2e14245d7543b9b12364c2898bce9e7f00ac79f51398b0644e28f7c5f928753e062c591ee993f06ac7c047938c06327a199c3330f2540a63509028a95318a4a545003805e400aac4c5851ff514ae36f852aaad71a84b4f55678b76593a7dac1391f693e363738f8ca7ff0e54ab5448d8a6a12322a6c5390a992e4e5c993fea4532e4c9144c7f98fe559cac457098b6615d2b7ec6ab0d5e4a225ebcbd71ae15bd657d8c7109ae31b26b1cd63095212ac89856e9899e137457e544d88aa09fa8bdd71726f5238e471944d095612448bd56abad5635bab66cd2717561434692487d90fa20da815d6cd2056443ab66c49d096a441ab61d6c3226212bc89156c3896612c49384c0982ba056c60446378c6e3272b55d6ab169a5aee2678b56ad571374b5547f18bda1fc4462546f8eda51bc31d5547aa8e3272b16c4d31865580e5ac8ae5185e1384615543b8b6a50ea5f3cbe717c522fe22687208c6f22fc31b55ddaa8e51f2aa7c4af07d5551e45f8c92aa2f12542539314a2eb12b4252849322e951c61078276a8db45148a8849d2291514e2c4928aa81715fc98e51ef8b0615f48f753d78afe16142c5930aa7934f5c2c4858b24e14c6698c84b5093e4b7298cd2d909424b428f3c6450c8e41c2815c49f23cd358e93884ad224534c68ea91010942477268dc76d28d933d624884a92131335e66b930f09264c0266bc49109524c6266ac6612ec9332601b9038993f160c9e74b919722327a658c76f28e251fa64ad5472e26325264fd7472e65155e0ae850d0aad32763b783c2992b5c2459b4c938ede18ea31bc76f0c6d2f5e6b184d7169d2e9645f947c828b0514815971b16952e4e1ee83db08352e46ba381f503de2b425c2c25502d60e441b847018da6056cb66870096ab3d8c9e494c2961316cc317485b90b62abe4048eae9533420407090dc9043226c5c983892ec120561d58689065e0ac4470881510422a4e78081c106b12a0e13c835d04fd226e66a82a91505203ea29940a8fdb083c13a47bd87122a6210dc05904351da6b0082788e730e743a487410a5a5dca381c7030e820fec7839729198e1d0478384e114411c0e1fd87490e821d3c3819767067a0f2c9d7837507160e640f481cd039e0c8c15793bf2ed61ce4bae975b0ed25dbc5698b2b0f7a2daa39cc7390fda5c3c15384e1179d1fb6aa78bd48e731ce43f6810f09c234546c995232dfa141c280974e8fdb0a9c19c810f09c2334c653866d16aa3e5239cccb1021e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d24a3e8f7106f62b545c28b2c9d532d7c5b6893116861d047838ad514663b04b8b94f69d1f07c40fe8ad528aa2cea5afc93116d218845af8e8f0c0651bc0fd8a329d1f3a3c56a8ea92ae12d7e7548e8f15aa1d243a0893f127a141c39187210b26500c5a797c50a122d7a754ce8f15aa24c41ba839b1dfa2cea747cb0503e224c45b4876d1d52150c448882f1d1e2cec1c1947c9d1f2da40f8876d1d52150c44393b7298e2cb4b788b4e92630fec7478b6d1d5224c2747c3fb16d23a3c56a8a3305522ceca6397409d83092412a8b5516593a3e1fd8b690eda1d243a08f07170a2cec5968ec11da60dec369854315de3b34442888711220ca440b88c1105e4fe474782d12a1e09241ab493187f62d94498873915a924c61fd8b6914660aa459d8aef298e223c1cc8b2d16460ac41be861d12613bfe0ad83549dfb2d94a3c9475105a217c5b2850716861d243108b4f0a2e142456a8b5f2912107423080c914653b4e5b283fb1da62db4779c515169d3b4e5b28ea98c3a1d243a085070e460e745a7851715a93a3e1dc8ce32b7539de9b081229ccf4ffc1b786e50d012aee01f8aba9c3b0eb409787ca9c0f0324ada4dbd869a0c92497c37928fe056caba453f969a14fc5a546898e620d6229fcafb0d122b3451481ed0eda381c6de853f27c60294a6a8b0f298e2c9c3448acd2d2e2d441be8afb1c0e24bc5a787770796387419f82b11639381e3448acd07320e2c5a89697164d14fe5148afb0d122b340f68dbd27c63a744438b0f276e531c593815b06fa14fa6dec92f169e1ddc3448acd0a3236f45a8492f925e2bea6dec5070a1a2d2436f9772925f2b94703833d163a24bc1ba8399071636f45a84de3889e09fa497cde3164e531c5878b4b0d1204845668a2903da2d3449782a71ec64f8c3188b510a0e1144727c6e10fc5378e703833d163a1a24566837d1bc60ac45a88b4d1c3b1a245668b4b1452187449885070a1a1f8c36f8b489263056ca319477110a029440b827b04920d52497ca29126224bca6387ab161d381e7008b510d4628a43448acd0cfa5cec1c48de3164e531c1c58b0f24c60a9c5a64e0187325e7a6f1c689159a5a5c5a54dd385ba469a6dec133164d1a260ff8689169e566c5724da38ab21594340468995f628a49f48b510d12531c5938ae5111e2c7464dc37f02651a265a58f070e7a07fc1cb83c9169a1a8c9f48b51161e0ebc31382a715ca0cf433e866d163a498c344837f2f2a2c9ca7d93ea84c7098c04c971e988b0cfc34b86c897db4c64a364beb8b9e17542ba4a639c0237a24fdd79125560b648b540afaa1602ba457c58b0afe4b5240ac5630ab6176a406c20f2ef11f869bd8896849f1a5c19142198fc2086210bcf1508d22fac5318dbd009e27ec6d18f49102a3edc4578ef30bca20347478585005a084c3e9935f26a6093c158821697d727ec6d18f491e2a22bc40688151f6e0ecc1da83b71f6218d465482b11935298e78a88af101a0ecc1db8beb047a298c5f64beb9d1e27ec6d18f49059a3daa531c8af13f6368c7a48f15101a0ed41db82b117d527ee45789fb102a5452463c0e1015922be7478f15115e381c53180e11b7a31141db83b32c023e8440a8fb70bc611a4ac48bdb0fa618d49a98fb12c36231a622c3b7076658047d088151f6e22bc70385e31e2a298c1538e8f17b716146d6958894c722bc70383b7076658047d088151f6e3a3cac4803314c352843ed48af9d1e4e4c4578f8493f70ecc78a89fb188a2f6c15183b704ca15ac1da8263003e0b247a48a63056229825edc3b113f60ed462883b318aa0edc132856b04c6007c1648bda988b0edc4fd83b5188a0ecc132856b04c6007c1648f490562311a4fdcf1507660ed41db880d188e31144fd953f17b527ee1da83b7188a0ecc6238e4f13f62f6e1588f4893f70ecc1da83b71dc6387c7d38fbd0942312a40acf1507660edc1d8881513f639dc40696f693f73a3c40a83b3076e27ec77985f504d6007c7b083b3076a0b024fdce8f06ea092413a88af814a3de240acf1508d23e145498ef3101a20546de804f115e09cc70396150b3a3a3a40acf151f0a2a4c40683b5076e0ec44fd881517b63124622823d1ed60cc45794815952611a41398e071d1e58ec019881493f73e147d888af04e6381c747803300121f6c3d1861d1c0e58ec1d983b113f60e8a457cf851d1e378c7de88af07660ed4a9f9616952709bc73b4815902a0164463c4111f3520567798469038e203623482831de520169b08e628f3f45e4255849526011c6e0fa81f9145d18c6b8490a5030e43122e2c20901121dea20bc4171d5101d60708074882f105c53e844b1f5d12ee9c08f40882f1c6c7d7841708663f8220bc4bb1ba61c6c7d785c50afe105a2e2ce1d011612ec6e9871b1f5e00cc10282130f3e17143184417882e033a2e2c7db08163f3c1ea879f0b8a1e2402c841704151e7e20b80068e373874019858b04261f6c41d83eb0e364034a1484911fe91c6e25a849d1cce121c7fa44bb9c3a00cc79680e10e363f8404580ad09761e7a38dd6871dfa3b4c2c585851f5e10f480444bb8a7a013c02884ba8d6312e4ae7463185e240322e2c0ef01da3d6cb418ff488f3191423c459d8112071e0e385470a8a4d5412841c78426071c3e9854b26be0942185c57f1f8e5324a7a41c79dfe) (ReplayFast.packedGroup 6 0x4d069a083eaa6074cc493151e7a3ce41dc3279098a5ff12a424992fea1971294251848f26051446288851b0a2e3632318c631219560260f881ef03da2a52c03c211041e1bac1b9580583de07b447f5803870a0e0c5e354e3985a538c52a580186863802bfec5d9048d52be43c94af11a95b1e34b8324a9430e3cbcf544b8e8e1c829b1d36329e94bc60ad87f08aaf043c2ab52dd871a5fda508c381289527fe0b0946690375b1c40d48898eea22224fcc49525fd27be3128b5e93cf123c8b1493fa32a29f49244939a94212a424892dc926b1d94a3d456784fe09e41c5826a8abf1dbc152863c87c3159c2af83e1126a24e4bfe893e926b28444fc89ee92670e1caaa94f92b0515c63bb94548adb4bc424892ec8acf159c4f789f91265159e26784d31271157e2b8855f0ada159c4f389ff09ba24d2bffc49509564b92bfec4db126528461f084df09ba2842bfdc4b9262d31163bb85d918895fe634b8320afef05ac1b5447b8a6e14d423d459d806616726d6c02d0b0a36b410957f58eee0f2abf9d39107d516a63a3873d0d89086e2d4821aafe31b0cbf7c7470e3d09f6124827cafdb056c1c086d30fe14cd61c69334afd73d847ad57e9863208cabf3c1fb28dd5f960ff959aa92b04bc1d694952aa95f8e1cc861d04fd5f8699c82a0a1a7434c8785285a4824a1416d91a0aa4b433486082db2161530e15887c6a9270734acd509da1e24274070928491771dec3c8807690b3521c42c88ba87c31a541f047f1823219ccb6746678702056c36983ab0ec2189406485390a36063ca4995250f76181c40b88571132199ca6194871d0216943f857df8552324abeec1fd06f6405abedd4f7295e53724fcc4e109ae5f6c4fc869513cd5f6e26b83e113cd4cd699a9454afb359c49df8101024d5f5e19f83caafab0cfc34b8323039e0f42be9c65d090955ce3699572afa3477496c82e522d55f3e52b82a918315f368ae91d105e24be2be5d7cb05da3d6abe5d7cb221e0b5c87d57cb85aa0bbc8db57ab8eb613ec32c848aaf2b580422d5791af2206c2b20d64118715e460b59636ae8307c42869448813f027c21843658bfa0d9413549fbaf2227eab28d74112ed2fe619a8bf8a9df1464a7783872ca2209ab20ca57054e2fca1eec3dd080259049aa57798bde17c43ad577792d223d41518960adaf5c9cb6b577395b60a9c50e5043a0860f3aba0c969055223d2b8fc40122f71a848bd57098b263b02b7bc61b0c2e15d2b78d4030aea17d4393563b89b658eab61d6b902322b4ab5ec7730d9158ee57284e1185d2e3eaab83c70eb5291652282a3171d587e08a95c0ac2f3ec4082937aac2b07443a08726abaf096413b557b89ba36028f2d1e523ad4f5e50e8ae105522bb28edc13926a9476636487730d013e069eb8f8123b615e48ec55758cee19e42ba5571872e5022ab2c7771889533e59e837f16493386670832d06562ce2646cc65299e3232a8ac897053d53eea7d91530952457aa7dc4ab095a4bb2a71c2a91829340e1c48d0297ef2dd45bb84e1157d296e5fb82a714b553563a4829aa9434b4424992d899c32c8419a8ce0a92f45ac2529164a8db12ac2549186a3cb124425191e501fa4422a0bc6ef0cf916de2db869508093b3e14185e51d9e002c12853938dde504a9aac69509914c0635492149fc317d47f05179a2160b548d94fa18ad63e8289ac1dd053d410e0e8829e89030f742008139099212042ba500da3861aa48e343df8caa0f7a804c0b501553fd613f809504ed2cc629f8b309fc31f441328099053d3f3e01a8089015a1e743d2935f107a09442a383e89f7b4efc9c14fb783e214342a14fb18d425af27d7d24505b244c26c7cd8f1ebd27ee4fd91dc9f4f587caca4fa184b223a27cdc37f0562550cacc952e9f0b0544b14447180a20f643be877b08e2573a3f0c7e128a13de6a0b85c680eb00a403a4f6baf5621127b0c2db05da0bc489a4f5b9eb60b6417592a09eb7457c16991409e93087414f4f2d88ce1ccca4b47c7825e1f1c199418f82b60e040c74f158a26410a780c55b0ad61a0277eca5d0552307a779c2831ea92e765d48bb517393b4e06081b69d8319543404b2d895e3fc2591c1ad2bad24c680086ef074522261cc83ce86af22241ab861d160922265b48357126222247608a3305522cec5828aef27d2531c4478e0107322b545968b2305860f3c1be82b1253e074431a829f04724a72760cb691d820d5a444cb6906ae2224760c77516760aa4519488986ae1b6c5b48931076e28cc1548b3b160a0e641e788890e3d3aa629e94e291130754bc4435786ae2cec51982a916d10d5e5198b6d16ca1d8c0fd8b05298e2cb43698889110a221c40b93b711820d5c56a85190702056c7ca818d05ba1bfa1abd4c7165a1b4c498839728120ca41bf8aef111e2c8c158835691132db45b28b691de6518a1abc889110a204440b835906ae07041248309042a0a6a498c93116c93a3e09096c296bf0aa4aee493196d22d0c3a486210eda24c45af8b6d1d523a3c28385192af62b540b69489083a28cc064846110c2215c3d788b729ee18ec05286fb036e3bf40ff8b3a9d532d7c5b689310e820dd477e8b3b160a0e2c7838b2d2d2e2b52747c93116d21db43a086211d1e51bc2a18603111622445829349105e3b047548b3a9d832d7c5b6893116d2)) (q (ReplayFast.packedGroup 6 0x2036283850b12de05b476946898da6083c1c0851902b63c64a3b864b8c065c5a1bcc8eb04a20844101820f25ba1eac7b18942849b093432542ff8422083c1bf838911fa4b74479425185fe263c17f82512b5e1d24107820d053207641bc89d5101a1a2421c844f0a06281c108837313821d3caac89b912c20e641cb8a1312ae144c1589240901b0bfc108820f041a094414c81d92b5e1d241b989c10e9e55644dc81d106f227544b083fb12e60e64acd8a131936283a344c2ff131e0bfc108820f041a094414c81d92b5e1d241b989c10e9e55644dc837913aa258450689df07320e5cb988a1312ae180c3b082b12b1e20747ca437986f20bfc4ef898f120e07e450686251c0e2d7c2b7c0a50d110de617f825106ea20344e089a513aa0dec1bc898f142626a44ab42ff8ade0bfa4d2c25106ea25824cfc98306fa25124ccc99506fe260a4b0c20d041e56bc14c874129e512361bb896685ff0bfc4b0848d04a20dd4406896706f60de44af897b1352250a17fc2ff0ade258649584dd139924863b68625280a53da2b7c48d12be0944246820d041e531cad7829912ce1d040e88f0713620f3a2b4d10d059e46d217fc77103fa1234128820d041e56bc14c8621018a15a417f92fb014a25dcaee86032e62257a17fc2512b5e1d3caac820f041a0a640ec80c50e920bfc47d456987725942246c56903fa12343b68251041a083cad782990c42031449082a90ade4beca3c95dd014a20b441586030f5a22e4b98898727ca5adc31e456f841e0dd42b7892584ee11443f6492184220944ad78749041e083414c81d906e61d3caac80c50ad20ee447d82ff133223da17fc211041e0dcc47e81fd1242243417f88f3124a23dc0609730924b180c2268437202e140c4824921841e23dc4e88960923b21f41f2456f84a20dd44068377130515a62b489ad04a256bc3a79559041e083414c81dd06921764121840f0906267a2b4c20f041a094414c81d12b5e1d04acd83cf04221d240ec83730e9e55642b985610ade15a44d28925124224f464d8941073224724d2c20f041a094414c81d12b5e566c3a781dd13c2090c20789a493c310344d2c4cb09c22812246c251041a083c484829903a212344eb959b1276138450a448d84a22694ad789e1091a0dec1bc8991142e1ce44ac49038a2a240a17fc6d303fa0eb4299815b1ec614644428ecd102e1e3417f835893a30e74479832b1d9a145c481499986ea60644cc49b18732250cb4b897a935b58fc49584e10bb227624d4c20d041e14b439c80c12fc1123606481fb041a083cad782990e9e18843a481d903ba55644dd848d066224ea246c771075220c4766882d0a0e217c231846107e61074265850314062824347813509192696108820d041e56bc14c87492e2a270a180c35306020c0ca1249a38d0a0c9a4cfc9d51256135c4e8499b819251ea4ccc8ff11fa0de447949978a3251d24bfc37b1305251e4a2837913052036108820f06d60db40ec87491019247e0fc89ee91f30decbb2466783da199a3dfc62519250946128897e8e67083c13b82750c06029478a46898c065cc22f5d3b7104e0eea128d58111f20944b99894686ab4bd48e682db253509463df868913360e0c0f789ad0ede267c1df882b1172209440b8829101223e4499899902b61bbc48f972d06b20bcc17b83550e6617ac2c48033011209443f7935f0f4622acb0490012fbd24ce108820f0726410248fc2b1132e26a4108820d1f62268c26b891e91f35604344899b136223e44a38387302a20b441287c3102e24cc4d2817713320e8c7ca981b02120b747ad49338d12266c0ae85131266247ac0dc68913360e1c0f7815b031602943f6499f8d12266c19a891e91f326c4344899b300e26641bd89ad11f226a47e58515133d606606087ecab035604c0bc5730ac21a02c0ac6891336560c48f58078422083c1c897f6ab0326b4c0a8947135e0e4c38b899902b61a244cd98070ede247cac080a52e615606344899b03de043c0c593b7104e5602c0ac39d135d601e344899b0422083c1ba904106ee2662344c97f0d1226c41cc89af841e258630e82768d1325fc4b08997135e1a24c0389990ae608442b086ef302a251c1cb82b10d024a82c0ad81512c2265c196891eb02b25844cb89af0d12601c4cc951b133d25864b08211041a5f1e190831f0e7e5f1a344c689135f601c4cc837d06fe60544d84689b02e26c433689af30321a244a3866504224cac1cb897eb02f1a24c0ad3e9128d1a2648f8689135e60544d8817b300e2664108802300320ce4087811d302e606c87d82b1132e258619e8960b03708447b0839912fd605e108913305b643f2344c6890f7f043c48f4689933e601c4cc815b123e1a240f5818d0a2e26a2344c7bb102e1efc40898071332056c0bd80230032247c08e981706520cfc4cb812f05620c36344830cb02b05ec0118019302a247c08e98071332605cc0cc34312c1605e108820d2ff2265c19682b1021e44cac0ac66d135d601e108820f25ba251c2b98561300e41041b589b1039a07640ed8389302a605c3408f5b84223d6c8e95817876200649b75815928e0e2410880230032247c08e810f1ec243fac03c38b12fd05de0bb9806b02716c411d942ab02312548cf580f8b4615fc2e3580d8b1615f48d1534180724d02c05c6930b79) (q (ReplayFast.packedGroup 6 0x163c35c93752f12172e2fe85748b93172c2a285c8935b00ac74f49a98b665b4a1f0c3e12de126961f0957493470f84b7b499f87c254ca4ccc3e11f4126561f08aba93270f845f5498587c25efa2d6c3e10b5905d61f0817482d30f840b4498187c25df24bfc3e12efd25ee1f0978492ef0f84a55497387c23b7a4b7c3e1271125a61f0937292cf0f84a01496387c24d6a4b0c3e12a0123a61f088e892bb0f849ef41bb87c206ea4adc3e1276525561f0936a929b0f849a3413d87c204f2012c3e1004915d61f08574861b20a44128811102e0c324a5cc1b217d2526149827907f5251e92182db251125166e9919292870b64921493d87220472142c1f9050923e63b288f89277129497f455f8c4e157a495c3752f95249601a83e68fdb15cc3f646378ae618da48cc7772fad242e36f96d49213161c596471b83fa1c6a0b8c1f92f0101ee0b8807a91f71a4452c48f587c20a04128944e8e030e0438048f183e25122464c5132da1207619788c88c7f07ac31f47ed8d365cda379c1eb2771192e3b19592841308249c646378d3645ba2b0c4ad2a2d12361bb8bb486a716d4a2c435183de5c12143d09b029645fa126c2d924810086143802127d20932182c251060a0a8c15389d6860b5afc128424d841e249412688f5060a09441d78211041a083c47b8991130a031c31382a703f21dbca3e921923f23c4c412835106a61e3418088990252268c4c043058422083c0109041060a260a142c2a307850936143802127d215841bb848d0ac2084410780212082094447e89c3054607e43138983049a327419b832b050912362b08211041e0084820848c8ac30a1cc0c8984851351e49de828c850f0a1c010861d28e20a1e2b08211041e00848208251041a18dc4c18945131e056c0f886f311ea47e41a98289050e0ac44c0864b130a25844af46f38422083c0109041133d192e2998251075e0844106877128f220b441281cb1212226231bc8f704a20a9c4c845618422083c010904104a20ebc2b08775079e0f2c18288f703d224644c18945131e031c0ad853312be25841a189812986264a2b0c211041e00848208251060a261447b894705464862182c9af00410c0e182851906050c164aa850b12ad0c0e2898a0685ff144caaa42859366250c4e2424d905622e441687ad04a2083c649864b1fa5055636686d10da65c42099c359049a0d6a010c0210422083c0998155132a0a14485838706d605ac4a2428585fe04cc0aa899506060c142b985610cf60a143f64305865208341a08981123204bc1c282852b0607d447a88f10fda20a416c86bd0f725bcc1214303826605544ca876505fe09441d78211041a58fc2df891903ea25ccbfc898113220cc431382a5193a0c1431b91f71e1a48d441286f3060622620aac13305fe055440e897291e30944106820f11e2465a182c251041a083c905924682ab008c00c8155303225741c1811d1282043c18247ed84a20834107893a82ab1fb40608154850b23d41288211041a083c47d415586520e1414288f5041e09dc1288211041a055447dd33105b623c68c8828323150556af68827118207bc3b2860329de055437e430584a20834107912122320a0c8894285870a23d43b28329041e09dc30188f10682252414282b1119e252c413817711822554aa9850b060923c612885730ac20834107867b127a256a182d80712ad0a160fc81f511e10556108820f0d9a1b4c1b689c082670bfc0108211041e276c4c287ed060a23ec4de817706d604ccc0389d302aa26d429a8963004225341288023041a0064495811d03d6043ca4a9121050a444a4b1c513018225324a1c211041a258a47dc0210422083447d89b51286258e1a097f8928700844ed82510ae61584106820f13b219ec49ec66d1277498c9078283245923ee15888f584a20844106820f244648dc1419204903b1764b1f43058042261440e8021130a276cc03838912990bfe17f802112d10bfe17f802104a20ebc1408211041a083c4bd896711f61d94bbb88f523f23c4c90c9237018e07e447c828906a220b441281cb2b7204a41828685064e258a485c97f13092426342970c91f725ec1bd8966903b60644e34379a696150a17fc97b0422083c1b5816b00420bfc1bc838512991cce01a8ebc86f30e2417fc02112be0844107836b02d605dc4b4896f12861d940f7873282670844106820f06da0dac3a393a880430de44b0813313020844107881d25ba0944140802105fd207640e813306f225844dd876111f60944107894903da26043f68277014a180c98f4133826615cc108856126565fd433d413386f20d0c2b085730cf60944140821100460084107801902665f2c08e92dd13320bfe060963682670de440e83430ac215cc33d890904a204cc1538211041e0bfc96e890b0cda498a485c2112a62271217fc2110046006408e8f5b0cda3d844ad893d021e43fa099c2110046083c00c82ff121604cc33688fd1eb64b7408e4909921209440638211041e24ec50a81f31936270c0bb92dd06d628244ac81550a6a144c1c49494903b20741bc49738ae608442b096fa92c30844106833d06420c7c39f81cf079920764a0880d14321384509480d86865fd2344c1ff29d90de64af897304a2083c47a897712f60a9c0fd862706f2259c344894303fe203474e864b28dd) (ReplayFast.packedGroup 6 0x17942bc85a30c1e22ac45888ad26be4d4c3cc87a30f025654aad80771d7a171c0ad83010f8d06060fd80c7054e1db4299862710c2215c3fd87af116e4fac14680e701ca554431e804f005217942bc860f115622c49af93530f321e8caca955b00ee3af40ad8e1c811b045c0bb818f049601540fd8251054e1db4299862728e63a040c0808d28de13bc2788522811b09442b7841f08420f5c06382a704060c14a3189bd1d3a373c442802900a215e42d088750c1e4e3c45586d5011a11c427a430584a215bc28684ef09e20c140fd8251018e0a9c1f9876d0a66094431383af042208342d2863d26d222f445b8685097e3f9c9dd812909820a322d2c5790b424db445588b1115a1df43d187811d7a171c00084d507f915be21081fb018e0a9c3b6862727d65f6c3fc93bb111a1eb445b8fb701ce554431e80290af2592a291c3f304a20a9c31383af042208343f9863b29d222f434284bf1fce04a4260c307064e132c4db430583f6094406382a70eda14cc31383af29ee557c3d384c1277622641468307108d06060c7811702ee092ca39805504a20a9c3b6862703021fe445e93eb2aa218f42bc818a8497092c010418184a200840c0824b93c627241cc8986830307ec06382a70f5a039407380290eda22342a18533075e51cc740808b0496130426781cb0302148c44087a50161092e06382a70c4e092c45b93bb27d60a34af2935d2739092e15386272aa218f4bcd935d2b9d063e0bb8021121a063c47f839911ed063e0bb890d1202015412881170c4e00841ba82a528ea51e40fe95dd105a2094415885f277622e4a7094dd0abe15e40c788f30a1a062eaf2883f26b105de08b805504a200841ba818b02ee0a94481947482ef23fc0bb88f311ee092cb4b88fc831701540fd81170eda094418285a5263e031c15386270c7622f43d680e7005222dc9dd885f28de14640108375202e062c2b745a58b4a180c12885191d3a029406382a7137a01b431396630b7e0834b98895e8b4b09441538627018e1db42b785a52906094415380c70c4e07ec2d287f9051a4fac30286070eda14cc10685bf0c9221843d780e701ca01b402785a7048623aa324c251054e031c31385a50ff20a349f586050c0e1db429983af040651cc74083d7011e016432485a729ee3a743d3850b0de222643c5868d0d16211a324c2510ff24faca39808f07ae0a9c0638627051a168c30286070eda14cc1d78203137a142c37895e50f16227442686871141169e40f802106ea09441d7820300523e9c75e86d30f3a227404681328b4b18140fd888d0f5a217cacf80e701ca00a4a39808b26f115be010894f13920e5c4c343038c0e0a9c31381fb018e1db429983af105a209444687ad2776150c07380e527d60a3437880290112168c1818898860b094408b82a70c4e0154063876d0a6600841ba83af2f325dbcada947528f20a2430386f1105a209441588990f5a4eec45c85a710f24fac2af802901120c0e35394b880ab094408b862700420dd448382a7018e01544ea976f2b6a180c0529731131d015602a802112ae0e5c4c7417780420e5c47b4055920e01544c74155aba6171a02ac02100aa0e6408b89d504a2031c153862700420dd40bb405583da045c0aa802106ea01544f189bf0ec2271c4ee405584a20a9c0bd802300320154c0b811d0606250202ac53903da09441538627075e084410687611382056c36988ef00aa0294b9886030fe6563ca7488bd0d0a3f9c0948307064e26e2181c211021e0826898911d05b643e20bbd76f0ade56d20aac11700420dd4128815502ee0a9c4c7838b126621544ed876f2eca20b43e1835113f905de010890d072623da0aac1170ec20d3c010837502aa23dc0f6878302ba1b443f8898882ab045c3b08177069e0944313802106ea0ebc1c58305300a0554480890511fe14e4068815d0da2144ca5f83c110b2181c41688251046217c9dd889928ce52a4a6e85a5041105560bb817b06061d840bb834f00420dd43f789d302aa05743f889cc8413192410447ef84a2031c3b0862700420dd4101976f2b6a5d9430280a7015220b441287c30f5a217c9dd810d10f24fac146804f28021fbc3c483d51d0223b242ac1771266282a3c1c98302ee2632125c177120a14340ae802106ea0e2c49988ff121a1dc4766953705d25d020c7c021073a23da0c5d4e129525374a3595e510aa21343cd88412c52135c9ce41178042045c4ac818b031e0c120c5c0210316275c0c7c3971321062e506818b142e00841ba94750a2a27ca0c5c021073a264208bca0d00420dd40c58117142e063c4eb94750a2e27ca0c7c0210732264208bc02106ea1464a3a899113ae0e2c08b418b80420c144c883990716285c08bd697138501560ad81ed0a720944063802106ea0ebc10180e52abe1e9c3d493bb102e215c9db94dd28d63e54a70818f0316092c02a82b30a26045c3c1884f2bc9257e121895e9427163c3404a0f8b1a187a504d6f52dd22c042698c7a940f05145ac8bd680d301a476b4a058ba617342ba4a038eda52024f7cc33184e137457349e1842a509c2d8820a93b32abcaa149d1a3a60b748d549c78da64bc24e2c7190caa5a8ca1049bd83f6510a4ddc0e1005a2984ac449b5898a3c8c34c82c493671d3c3a086c29363011cae24847908e086a4d7c5b1041a)))) (q (q (ReplayFast.packedGroup 6 0x241c14e94290e32082c751849511e6255c6d8802b009e052c4d687970f66046c0bd852e92af103c74c4941ac3e2882483c109055e03444838416921b28bc51584d5146518a6157846d01a2105c31489051c8e367c483d787053924160689695082d18a647f86291d1923fe2368f690a7a23fc35e8a0691ff39340688417000e21b470248fd94460cac513485581f6398a236c0d1082e11b448688551d760b8cb4a8e8c90ab11b4486885501f60b9c16f8f9901a2105c0d68125008e29f47e0485591fa23fc7b3446d920e082c2c780d1082e50a419481e10a7a1d4442a8323120a042417289031d4611b438c814d12b12416483820b06521d440f08855064a16c4b77858f0646195c2ba80d1082e1d2c29e81db120a38c442e968506e224ce12e8a08920b14f4194875103c2215419294510646195c16f89051266034420b94290a7a1c647c58f8f097227ba482c3290ea2078442a8323120e082c2c785d92ad12156483820b0b1e034420b9429065214f448289030e322504a28981310aa39847188e571b560b3425c815112ae390242ac907041624144a0981301a2105c19489030e32163ca14853d05ca0b3c751846d1d0a21544acc4b912af388c2ec8ae6928338dc1728e78920f0ca40688417120e240c486871912820b941668d9f1c82253e2c7967a9283241c718890d01a2105c19489030e320b3c742865712671d0c3a8867d14261b22486c90d1d760ba4718490d85ca0b9c73a490786521d440f08215064a24143a186c506521d440f08215064a0ca43a181d52cf1241619480d1082e1f9c42e8dd51d0a0b2c74649039206241472382df1c99241617282eb1ed1240e7448db31c61240629e88f691ff0b9c74248fd85a20b3475d48f78b5e1012479c4b90f1657ecae448ef865a337a476c03f023918a63148f9905a63d9a475c3110695208e72b82d91ea11e2e25c939c88df17d438b846e8c530b6c1768f46897b14ec29e829d1c5a12f473044998c8a191c75196831d0903463c5849901a214f441181211b3e043c5e084d71779126631484988f8f17442ba46298bb21f1a24cc62929fe1262314c4990c5214f433b8a0691431af444ac53d140d21662c794ff0aca176a42ac14b029a36e2411c78b01a259da409c10f17811f1e3c580d10a762dc4615850d18511e2e24784992852034425381211cc112663a1874b0a0e18a424c871c8c530344314878b2d1518a629d85110c5214242878bd28c5314ec2888bcd0a2a2f2224cc62909321f1c24384a51cea12c440944998932125c409c4491f811f1e7ff84af08923eaa314c0d10f1618a4b45478b81a214ec3c5964d17811e2e29d8d9a8c531874638861d0a7618a42868c6e8c5318740688b7e88cf013445d42898bb219f20dacd711ad6142c6bc40d188ce0344314850f051206d41ba850703aa076c0d980a5018229a46358c8b073631847038c8688cf0a2406881b5021206a4243878b073a0e6c2338c611c2e001c3e38f75066a2c023e3c53d18f6134464486bd094a3ffa3c5c487036a06a408480d10c52143c1448c8b0f8e0e5c70b80070f163dd429e8d8509a212946ca86bd1ffd1e2e69e833516cd18a614480d1036a141c0ea81db0a7632040608397073a06cc69a8629066a2d72314c53b1b1a19cc24381090c52123c7ba8e171ffe1af400346298a7a14ec993428981a206d428a8509051214f429d8d7f073a31e2144c4cf01a306d41ba85070a7a075429d878b1ace31bc6ae940f072e0e746848d251ada07f4adb8ce9185214ec6b3853d1a8e07843a880d1064a0d0450340d1842a087465d80d10c520a241518aac8f1706d43c58813104614f4423d3c11ac9208e0da839d0f16204c29e8c6d09ae2bea409cc71073a35ca3c5c1b506ea141c29e81d503b6142c6388d5f0182503c1cb81b31a16349c3c58f9b19d6204c10a84870a7a357c4118f750972383a411c215090e042469388231be6001c11c8c2a904714f46af8d490972385c00385bf154659946b7481383c21d4419382af2746205c412958316951e2e19a8b4a836b141c0ea81db0a7606dc060878b036a1fbc3f9cc770a1631ba3f7c5150a1232120dac1db0a0e07540db80c1036a119e29e853b18f632042338c70836b1e2c28381d503b606d424381b701823e3c3f7843908a2225437d8c8a8fdf14ec64047c78a7a14ec6c28d8d08ce35ca3d7caa10a2a2aca3c5c50703aa076c0db874b0e86114439145e9854a577225ecfff05e23a8a14ec29d097a39d214ec29d0bd1025e0278051012d1e0e2bd857f1d751bc642f88128dab55f4178974c8d1b184c30c897a8d0f00549fe46498c922c3c2708cc08c93136c26e8b168b4f15bcb1d85a5985e1374577456f95d6148e61d84df185513d6ab38f2289e3137c26e8d5689df4d8cae744c1936a04e426344bf8b1e1af471144218d520f9441c8835116a1e049a1441fa73e529a181c82b11721d8431397992aa20c0c31e43d785e244ca182c6df2cad0c063ce8ebc85ff14544de41559f8e1f4c3ea93530f02556c17d81548497057417f4203a4ae465416d9234831f4c8c8b2417783f6039208bc76d0c790236824954d20b90156010837504a20ebc08b862700aa14cc3b68177031e0a9c06381fb03020234bb795b528f20a24416882510561eb49dd88b910f24fac2af8029009e) (q (ReplayFast.packedGroup 6 0x231e01488c693075fac4e890fe92c3097c0b994c50e4d257e1ae93be92bb019c03181e692b30414330946892af15ec9a749558996120ca694937899204e40914933813a079a483c6972d652416149974483cb07940f349038d2a1b222e5c3b12faa1d443a185ca9203103c265406980d205440a590fc80d341340a6902e800f001c03448ff800e26ba473c00713512286003978e912b001cb6b485d800e5de2422c0072f55208e0038b8e900b001c73b4263800e098a3d9c00720591e3e00388048f07001c49b477f800e5c9a32cc0070cb11d6e00397888eb3001c9944755800e5c4a3a8c0072f2d1d2e0038f1c8e87001ca6f45eb800e55e22f3c00712c1016e003805a8a83001c9cd453d800e509a29dc00711cd12fe00393d8897b001c4ae4499800e4dd2243c00712a911de003936e88df001c9b0446d800e1d6a0f3c00703cd11ae0f783830bd60d4220bcb37099e2cca1ecc3d9082e30ac21fc4d7184d105e26e962c87b32b9457384cf15d5082e4bd86c483cb001c0ca936e83c3001c10687050e1a184ca13857483b70e1c76641d58faa1e04b1c414582ba5d02076c55d0bb503462b2867e819f0e5c1a640978f1e086a003c1450416001c1ec80970096034475d8e991b6238c4015814b081a033c21f87830d525062068c3d9000e0784206814501a1025e1ec80070416051404b81e11202034672b82f11fb1025e75d8e991c624f74480859b019e1e0c3548f79012d001e0a2800701a2105c0769695097903b600380d1082e5a5410580ed03aa22840a28fc105e2394a0eac4b907e614f41f18491140e106c2ec8c2681db076c0a2800701a2105c75d84991d4612e424980ed108a1e1c23b80ef2d2a38c2076c20b1b6201440ed8ea3097203b4742800703aa1d540f2878b0d620ff473c80cf0b360c4411c8487045e0074b6f872687b32414003420b883207860a287430ea21b0444a4145800e0754068841728521c640a281e107b211ac25f80cf041610fc7518e93093e00e42be83eb106620f441a877d0f361e043c58e99012e5a442ac87b2812f36c404b89ac88d703b40f08e8487b3078400380d1082e1c6407685970d02195c74241e183c214ec23580cf0afe001c06884170e32217407685970d02195c3ac8db683c314ec235820b019e07840a28037040a034420b94290a8211046e5846f1b823eac7d2814b012e0f64077808b0efe11b22a0ca7d1b82382c7dd814b2b124e64236453b88d6082c0f0942908de14ec7058fab0bce15642c996911f763e7cac485410f15179e23780ed0a763d340f08e0b000e034420b846b019e15fc21f87191c461a8c2e388a90fba002229dc00701a2105c23580cf041615fc21f871910ba50a407693ed0b2e102c35186810b8e195c44f8f5710461df43c5446f87c605142f39344853b164c23741e1800e034420b87190a7606bc2974145800e034420b871910ba07540768d9f097e3902003c0ed01a2105c0a2874b053a07841758d9f000e398c07d8121035637ea0f0c1e1053a076c7c788ff092a22849a28f888f67388c35185c6853b07840a280ed1d0a195c3a5829d03b6082c06884171ffa1ecc450c0d1088e105a3d9cea3092a103c7518e991d6a3a4c3c5858300725fca0a2c1e103aa03b40688417028a36ec6d88db705d6195c6d580fb2bb2369cbc68006828b1d2c06781e101da034420b81451d0a0a7432b81091ffa1d642bc8eb4828b1d2c067843f0afe05142e388a90f2f1f747e341458a7a05123acc0cf012e10fc29e8d9f135a05147bc474b83c211ae45081d483c3034420b81e108d63aec31484471f8118a6248934488d711ac06884170c52111c7c4462988d63a340f08493268911b6016804f00ed11ae07680d1082e0bb41778e851c6203ec23580072bb237b2235c1e105da11ac749849d05de38c40768e8503aa1d2c419877d0c5239e4243801308d91d2e2c380ed1d0a034420b90031b6200fc07881ab1fe237b2314c2ed03c211b400989010f163a62243c2392c1911b617682ef1c6203b4b3f8e8488d70bb41778e3101da3a14232c0fb2d0107860ed8ea31ffe0bb47c741db88ca50a424384bc83ab11b40ed8f8303aa3da41768e8883ab11b40ed8f8301da3d0c06884171d120bc472380fb035a0754a2d8f6c83ab11b42358f7f0e8607549d781e11de2034420b81db1f063a241788e47035a14ec29e80ed1e8638b47ba849d0c5237fc13c93f1069e0e7a314c46d1d1203b47a181db1f060bc472380fb01a2576420b446b88da034420b81db1f063a24178846b1c8d078623681db1f063a241788e4701da3d0c1ae87b10aca1d440f0953f064a5a1c7b980d1082e06b407d86290eaa1d0c0ea93af1e1e0e7c136826f1bfe3dfc4dd8db9007e017c11d896f291d18a623681db1f0603b47a180d1082e3a241788e47000e03ecaec8dfe874b0d741d241db88da03b47a180d1082e07843a881db0416085419287e712063a2438c967b0b2e29f47b641db88da03b47a181db0b1e195c06884170d021c6448141db8b1e11b40768f430cae084406884170eb21d2c0f087430a7a076c3a8885d0fce5a1419283712ad21a044f08933134903b623680ed05ae0b541698ebb1d12228414ec0d1082e367c003886d1bd903b6157862915d218a416c846d1d1218a416c80ed02120abc06884170a76) (ReplayFast.packedGroup 6 0x495a5aacb771876310c5aa8c0e94b7296c61f4a37946e2972902d0c70062448a8ffc03521611c0628d8700a2b7005ca17513da2b60bac169913ca2b74a7416c915aa36b46b488082d52391250e8968943234546c64318e48a2e3478c95982d922e1464675e80b1011648728c5c33f2ea5078630c81e086070aa418143e180aa0f828a5c673229539ae1368e6a9ee71614800499fab5e267a4ccc55b133125fe4c0897e888b00d4222496980aa25a2474c05511d1258632f8f7281a7034c4b0407b8dc601ea8c0c07f00fa45be02a80248a7b085429e515183d652521eec3dd0905086610382189ccf07aca9047f187121fc2411c3b1104515560b58e6688e31554238514b8702546a8a4c2a3295d450eb8f8f228db30df436c51338d4259ca3aac5ef0ea9446688f919505e2495a889c2eb05da4542851c0d703cd0afe0b782be9cf3128c73c4c85990a525a7fecffd228a1254968509ba22a0b64903502da246466416c92389cf312a473c4fffa32a447c16c92349ffb124425591489fe349c48cc82f122453dd632b8f749fcf056caaa4fd985da0b5c8d84fc198323ef619a8aea9d770c8cb77894c863f3aec106831e9f7709e4541826a8677306461d833b15d53ebe6968389175525deb778976969f0cdc19a8b4e9f5719642644edf96ca2ca476f8b6691df23bc7d3c33506562c7a7d2c39304d50afe01082bf06e13e8608081e69e333c645724f9fab8622cc9c549f7803e05cc4fb4c0198022bc27cccf9907060df467f4f9997620ddc5d14f9586860e8a7bec7652979233e6b98d0b06f6349a430c7651efa233a405c80b10c13e3e6698c9919a2326c6534f8b987a0e245ba4d0382b654aa15fc25d057e0dba246c48d1a053e2609e84c88903008c2404f839752593a7bfc6952d793196ac58b05066a31926d8cdb108d92516084894497072e0cb758c669ef35a941604f758caa041a7b9c36105853db60f783c29ed30e0462a4f678eb653fa7b0c7490e452e0e1c283831705128625a84a125c908be10a822f0a7b11a429e44f589ea3ec2640c50f19011bf63b286fd2976560a7adc021036e06e401f8168975f2ebcb664f57ab2e2dc27a8c1d7014625327a6c37102de27041b64a6394c611627a3c2f125113d0e26b8b3096a32d245a5850b16a13c765758c1906622ffa78ccc1506622ff261acc3515e2135c61e4f158a2e14545bc4d7f8072428a34ec69d1afd3c4e8cc927105b648e2787c3b303cd2f3601089a50e3d14262848bcc95df2b8419b8aee9de3465c93182f122413b7e64d8b1e9daf00e487c4ed38b0a514a760c1f314853aee63c83229d6b0774308829e9cd70d74161856b1cd53a8e63c83269cef39dc11f4e9f9e4e12047da4e998dd21b945024e9396265d546684e8d98161b4c61e4e89822a046456147938b0e162c3c991f299d30dcc3728ce88cf71d6c33d4e8591c614fa73ccc85230139de2d8875897970a4c11f4083810614642858bca9ceb1d3c3a086c49cc31b9437489929caf38ec25e4e538b5e5e4a720c75303be132a1b1c7471c81098e1b182629c9b25ec3604e4790ba187a720c60118f11bae37596549c6f1ddc4814e318c32184c63c4e2d949e0cb450e4e178686091a707d6b92d862d32705cfbd26f53816af58242920f1ddc4834dff867a091a6fdc01f01ad37ce29e87589bdb583c1624dd598f211b2031c3b705361c9c0318db89ba7018c1194dcb812a03726e0d68f238d309e8e28c27229d36ee3b98750946f28dc5aa8a5098030cc46004db98a7a08ca6dbd39f098136ce6d991d7096647726d9c4b1096a47b26c6c4dd1b1923be4778b368be317c437285749b633aa434e85749b574aa416c91689b4f15ac1344d9f882e366e5988d2309ae349a6c6c4d3155535fe20085bc882f105c26e84d31a5d35e62878d349ae32aa45538a7f19362a2269bc5090a2a34da3d7c7af0a12142c5544d6b83ee289a684d49f06e633a6374857499270edc47393c680f3038403c4c89930a5bfa5e2cd711af214645e24bd997b214545e84aad955a2a9a642c4ab095a129c9844c7ba2964b7c25092da98f31a7c34d8574921b57dc4864c6f930a05d60ba850298db1dcc14082510d6a1ecc4d245fb8bf611b2617c4dd2eb5309e16c929298371ad435d846c97d717d42ba4bd781c2252a0a0c5eb0342065c0a0436386c6079a5dac70b0e2611b25c7c97b0d8516e62dc97e896bf085423481e7129a1d625acc7730e3d2cb61198169129a079a574c7470e7a1b0a4d6c4ab02963cfc9a0883d001a1e6c4d64ae7a1fa0bbc8e341418282079a55dd2cb05e2450a15fc2bf0ae92ace4bd84bc955f1dd48214aad89c22a8a530c03b0b42285a52cc75b0ae9286625b939c942f15f4a0d4a15862257aa506c2e923a5282e055951e93a303ec012494593a225124fec5971d8127ce4f981150232286a4f9ca29021e29024f7d27b24e647fc479923c93c71dcc4ad871c93c30b9417491a6937f26144df49dd8ad60b0a4edc1750a01275e4c284fc93ab03fc0a049d384de028a4e8c2f11f5d273609e84c6939300ccae149c790e6138a4e1c5e317b527063a182c4937f17ec21849b9885a18024dbc9850a0526d60b98024935f0bac1769130935311b438e83b3074526468ca82e121f1263e0b9898d82de00924c4c6c50d220b124c3c7810b91))) (q (ReplayFast.packedGroup 6 0x4d06ac793b51d014c7e0fa8c9ca5ff04645724d8f8b46363a972c33517f3306426e8c1493831dcc4e04add97f22b7296ec69507b149f62e9924ca4f72574a4551af912e46bc241524d8d721acc25e875b1425492e3298707142541fe224907ea45b3064ab28bfea4470b448c94abb957646e2910c2e7232d47f671682c69f5f4cb4923498d8eee3762464c2c5273e476a1b6cf8b1191097e1b6836f04be2632284c5110a2a142273cd8031f5d27e616c929693cf0e146b9418fa646063c25389e6831f4c8c4fc818e96a31aec3ad91fc834f069c5a84c859cf232120d3c4d7034d303e2b58c0ea15733fc1bf8d3ca05742ac16c90d49a6340ac698521f84b231e26c2cd8509a62d9a879d0d105b643aa86bd30f217b0b6c9544d87a1e6435c85e4d3b89a6361a699cd331a76134426c8b309a6734cc59984df1a45196636086591409487662d88df18e1481698482db254945de8bb849122cd47f63768c1aa3f70b4c95551f58952124c97249839256260a8abc4ab0922455a423c8471ae5452e89e91cea24f1db43b08d729f4343fc25591c89abb4bb417891529a131c343828dd4834f35942858d5c833b069c0ce81e682df1b1c34a97c12d7a27f2040c16f1a1101864c2850080bb06940cd81e680a7014c01e808100c2169c02e848307b10d8e3a783629e3b0b5491a4f0f858e526c3c142ef85de43e2786d345232938b607f8fa08ac7158c5754add95ba0cac57048c995d630e461e8b75186e1d840f588c88ac738b455f405380a610642b185a71e121ddc4e04f09a43a538a73ec4df29c538b656f969715e128de2c9885d0e0a187a2b1c56307b1208e91196aa8ac7158c19484190d0e014c2078f230d2a5f0424183450252073c0ee8777079e1b041ba86650caa376c4118f0704f20e2c1cc82492cd238b42998a37188639f426e953b0da62b7a73ec53f16e252c46034e2d98562ffc5ba8c0b229630f2621cc3109ba2bc2411d50907f6208c3934be79866192c5b949ef84f249f413f49258c3a38c4382892493d30e6413f492587f611b22b1c40f0a7711141a540538d0e014a14ed123092e44a2126d125263e49e20bed73d0cae040407f8f0f0585014e4f48053083205f4126829d22b65cf449287770d4610547c09205081e14ec2b149c192060f622b1d02d12860fa441a8781279a572c2d191fc8a7750ac29d89c10ab2158c2b2934108b52706a15853b0ab2159496e8680924b0d2c33e8e0117cd0a760be80530832456c492424d82fa105490280530762103c20c915b086e1134492973d13821a8c600902d128615f41f48833106a4d7c3c0824d053a50747f18c4303c2603c8fa429d8aca1954a1591fb301e310a126c9c10eee0ec412681b90c622b32126cddb053a15949a5865528560a044f788c5049a4884275921e9803120cbe081d70caa4bfcb84424da40a250c816857d07ca20cc41e883f0f4a093414e863118022b8c85895e32339300685295e3224d2b8e1758056849b38b412690b115c64682126cc01049938b689395e5222d300616c90c115c706148c8424d849a44aa4e0c34b26d524961d889250eee2702492c34b13c111167918a0685ff466c8cf8e7d232505f62078f2300a61064ab28a0680a727a44928053081e10648ad806d24f61b1c926973d1ffe338478c83d912061dcc5718c011c5a3c7406482fe819b111490b405785b248da029c40f082a1064036834d15de3c3478492492186492c92a922d227200d4005804b00a6015c41e80810f4a00fc88f80b1015a07b40be80cc924b2494207841924f61b1c1ec89032f821dccb84527b881e0d14926cf2307b147de2c9927a94331884aa34925889a10dc2078415069a2bbc928924d2492430c92584a3124a022c419883d0efa1e949b9944523ee2864b015373a49247fc8619251223e0614058536fa32e4d1492c46c38ee61b0a9b6c57d2b9600d4b2c4aedaee62bb29b5c67d26d31c5cbcf53618e2e5c229aec61d04f209fc1c99600a6b70b941679192a6b329f481649e193c244629a7ce4d26961a024e0d59d13814d2ea4d875aa68f4f348d145fb8bee17ea9a1c47f26a90af615e8326a68310c436f8680a40b481401c803521494ca635d875aa64f0454b6449e193c243e41739130a63f0bc48cd42ef85de469a4e0c9c104114bfe485848aa5f703ec99544ed89da603a7a3cf47234530763d9951d0a812bbe577833506723072978c70917f54b763838bfa9b731d446dc527d84aa0e8a91ed19d247a0b6c93e52db81fa23b2965c7771e0d462e3bb869723154a7654182c6a52717f42fc8c1aa3eb444416c91f4a4f73c0430f48c9821e23227a3cf47225925161da869710b908264a28208982700ec6094b8f8ee62e3a939c7730e4139067208db09bab0ed46ea5253ad5a281a600cc01183d493e0f382912d8d47fe01d91fea45b4954861924924a6492c01a858307d21684419877d07fa12dcb014d3b9676135c69d5223a4465aec5b1522389a655ea90ed3d709ba5f3cb344d7f806a35fa609c033006e42a25fdc7470e7a1b02076c56501d92b8e5718bfb0662304a907cc07182a0dec61852018afe56f28fdd11123f6127c900520ba492447c24f924e988746648cf849f21f130febb184a9094a49aa5ded81121f12b365e08bbd09ae2b32607c55d0c3d2ddeb7e92530d52) (q (ReplayFast.packedGroup 6 0x9bc10787790cfa57c450a95eb063242745848d7b0dca58da05ac0b5017600929b9c3112c212b8e16a8ae32325035622880d4a45b048433e8982a2670bb49a29270a17f33ec1be8baaa147038485f4fcf94fa3c4a6c7d1a7168b29f49384b3592ba0c5c85149d9a1624d1486349b5a4c2418492c8d8f23f10dee1a682bd843a090a0d8c1d902e707440d840d58c3a09d40b98391136a035415e837b1b461ad46ed86bb0ca62764121834108fb1b2c11a437ba13a11f42b2837b04860d04bce823488fb4efc6d082c304864dec1ec42bd81aa012430e827502e626d423e85931b465c2435a82bd0486087c2268b931dd64d5215ec345057a4dec9b9447dab3a1c9c0ec81d1089a06ca06ac61d04ea05cc4da839101aa11f24ecc345076a2c2223ec37b04860d04a21437b868a44cc1ec40d584ea05cc30e89b500aa186c30b837b05360a64ace862d03ba03541ee8b9286f7187402a827502e626d4194837507225a540d0861b0c2e25ec1db81970212180c23e86652e12376c35d86532f8a1d6c2a08c1d0c4256ac2dc8d3d166a0deca3282a919fe34d44ec8cde966b2d1426e8b1b164a276459a4b459d9a137428a8b449a7b50bc5e9c4a3091e49a22dccd4f15423df46898d27293235ba23ec27502e606840cb83b712ba187402a89b506520dd41c896950c36185c4bd8281021205ec5fd85b906820884a9f89a30cc603f409180270c062e4c21b847d23223df4916837b28ca0aa45e98fcf1a7951965408a8b15722ac433989d8a45b13745a285151f9f19cc7e74b45968a28d459e891f16d53df66a78aa11a26351e6938d6f05522a8a689d66b1a252a866a38aa11a4a247c6b44d13964e2cc4bee8b488b7309d40b981a1032e0edc4ae8d7b2d2a18744da839102f60dd402a860306520d14b2d85b905f608a430d861713462e4c77284371d3e009c8c893d729c613749eb837b1dfa19cc9168e8d0df90dee6c98d391a260dec38d8f7ca3234f2461f8f132a4a0faca859190936b0d3433e83490486087418889b5213b48cc10449b5869a090c1a4821d044656ac1da81a1032e35ec85141738c3a01544da861b0c2e25ec13a812100920e8c84e8ddb27ee527c0b9802528ca1b2c1215465868a1b2c193509d84ea18741d189b50242012402a959d213a090c1a0944328b7088410f89a3293e25ba84ec9b52b3a2fec13a861d074604841a2945b06220d7c14d8a4d2139516e13a83a306e607643938a4d041126d64da945984860d324dac2750242012430e8055069a186c1d18349266e088c11289b4a4675704878ca2109ba331a4dac9a319d2527c4da46e58dca268a193c1d706be0c9a84ec3a32896358c9fb8dda9f9f427491990f11f9e4c22a29d345234d513e2268c3ea89730c46158c2d14aa3054bcc8b70a68f47fc9a29346a89323d43935443abd6106aa17d1a114fa49aaa15cd7b0246253407d8326857b23a414c81dd057a23d2584cb0908352ea641a878112ad2e76a678377070a2cba246cb9d175212326c4cc3509ae2f9a289c5190a26362469a8d53123e2ac2a14cb6d0a322b52a02c62711394c06980846c96132174584846c9a57501453e8d2aa2f71cfca25413ba2f60c9c09d8b92a84f4ff42644199834606640f35421982a308452a96651859506e17582ed22d54c0629e862ea5db551c3138625196d028e051813ca4234c0490850ab9a2242ac1aa4d11a8363442695d1c9252e0b6c976465faa7e1a0c32f957e954f353c3368d2b1aea2a9c48f8d4c976f2f0c5d58a41123e2eda9bec94d064d474e36f97d29a9f34b46bb8d4f123e2aa2865d1d314fa4bb249dd0cb127547ee9be8eec9a1f5dac69683771a1d42ae25184a523f6477268cd0ab070a0ddc68c4f579eae30aaa0dc4a3094a4bb298acd2728360ddca738d0aa5cf1cfc9c249e793ce349a6bcd37b140d24ee49d930909224c52688d2f509524b9a1bdc50f06f62ac46a9891f1b110dee1bd850f1a212f4e6bc8d3c97932f4c2878bc8a837349c1c18bc0a8331b8445053858e8e1d3c6d84fd9908e069c9c243559fb20d52a02c2d305da416e53e92aaa097416c16b904a9df3335477c93bea807187433e51ed806a58825d1cbd306fe2e8a7eccfd923da0b4c95e53fd8e8e1d3c3a98db0a7e34e146b9534f8c3a186c30b934ea7bf239c2ba538599d6357c6858f9b1acd314e9c2860a94932924196833918a514164c2850499df06b4a20432f865e0cdc1958cee865f33741978d2aa7bb146c5ba53d99f1a3b942ba53cd81c25e0a86fd08301c2437a9e1c95b0e3d24ce04c89328187005c061426384ce098a3c1c0fb0f054f0600e80d71c594ee660c838518794ed6a328bdc94932bd41978b048f7b29243de8a3ea70b4e141f44f5183ba3d429d9c1ed145d4ea60fd81f114353eaebfc8adc9e1b3c349244e539ca615d42d68faaa35b46b416891dca73b4e7417382d120954e7683b82cd20b54e6e94791bb05b64b629c6c0bf00913b6e76d821282f300740bc524ba496126282fd38d20bd4cb69a292c4a49b145c7e55221841e49327d7d32d1f5e4884931539998f20c929c7c5a32bfd05e600d817912b92d6e9e18b5aa71b05440a69030a713184c2ba45db8b1e176a9bcca0526eb17e42fe8498a35f3c8c8d753738d962e4a4e3c8390d52271a9b5cd7309be36529a5c6251a91) (ReplayFast.packedGroup 6 0x288e93693452345274e8d0934524d526fe03f9181136f095c475492b9fc657043ad8e7f268a085a47ac8f5113757049e48ff11e8e363c9a2889b07c923d6471939f2139053e0a7890d054e59f244dcba9231120869368a7d23451bc6207807a8dc7459c16c92a68be301fc47a8fb504ae46021b6d53906da32522d7c3c70ef116b67f886831e2514eeb94866d0883226c53d441fa1260b6c8364403a7a6418a18cc4df1a7501ee228807a836b28ac51a8a23144a3e6c516414f9d265d5c5888b168177107c161407b8632053c05d86bf076201ec3aa86b71e0e04840248055140a16341ec8e9f081a10dc24181d7039e07744e983ce829f02ec03d94310b5e14ea03dc3190686187433e80bb0ba20cf402a858d0c2e268c03d8a070b5a053c1c583970242012474f8def0411053e05d861d06320cf41a1861700aa163403d8a070b5a17444d1867d04ea2c240a781211af63c1c3a085f12c6e3ad40d8c40d0995053e50380491d3e007c12d82c1125501ee02a80bb0ba2187418c833d0686268c30b82390b1a06c4137838b078e0e5c090804900f6053c32d82c1003e3a7c503414f824219f40a78bc513f6232c0da904a80f701241d884410a5e1b8c03d88eb0e063aa450341b188063c1c0ff8741036217c622694da836317c40d8943f053e58da2f8cd7b2c6e0a7c2269338880709d402a89a30b1a048402484030be2096c15f8f27140d100e090804900aa185c2c68403245a4e7c160801f090f3e24503440380aa16b4503414f824219f446590d301c2053a193caa70ce619bc410431981760c9c2018319090d1a263788c3e86330c64137805501760c9c1a283b508061afc35b86bd0b1a0c4434485b104123c4c0908d7b2d2a47fc0bd81970342464493d89bf18391bc6b4a8d628d13100c05d86bf064e0d144a2831106320ed49eb8a4d00aa1af4a7181150d1227ec25486e594fa443a344c6b70d7e1af409081ad032e068449d96350cb1121e1a286bf128a16343724319890e02ec193834508061afc4a2858d0631121e20180bb0d7e0c9c1a289450b1a0c44308861d0d7a09d4243944f13063c4ca92930323fe0f9c41e87a50d1205ec058808b086e48f2344c48d275a0954a45448780aa0ed452682931ca60f62201c34d064f02ec2ec80bb0c3a08e4201826f0c2e1de42c68349064e0e441a4877900aa121c9df83130c97509c50344879f62281a193c0550b1a31e41d18327090e0d8415d89731ba9121e02a85d119d1100e05d85d9017608e41a4858d04ea17d48a18a0686db1c6caa34297ac22228414b8f78836b29f45eb414f9bf627cc825814f148e2af4547973f150902ee05d8403067e0db40da839900aa0e5c1e3838b04de0ec4301861b0c2e25ec194856308361b0444b8665090e362461a8be717fe30e46118e8d18161d84a9a448792f60f7420081dd0532121a201c5a706db06d412180bb06860cf41cb838b073209cc19482150c06113420d83f308060db45b28bd1156e33cc6c88d171aae07cc1d6812f1d02056c29c80c92a550db6299868903f60db437885190c9619cc6ca46f196da365c6ad8cf91a3a3a0406483ad025e340a1b6cbbb17aa0db43788e808d13291c55e9697151d100e2018edf09be2f62201c4e109b614fa1b6cad517362e9c158972a836b114405d81b5068610dc2268777079e073c0e68f070c2e186c30e80210762180c726934f0cca368c1ee94c7136e158c6c4836c836b06d42d342719e2a3d5a0dac0bb036a09c430b861b0042106c200840313461a642408688a09735c426f8dfa91eb23a47da88eb91ea0a62344c275048601247028355852625ba138c41b28a2090a0dac0bb036a1ddc7838120836b113405d81b529b604820dac1b5089a187405d8689024235ec33e8f07267258dc3a0829f11d60d54825827095632ac4551427184e2295a825c7af04e32fbc6958271234e428c82546898d1204820dac0bb067a0ec413a8243036a1a0ca9f94c726660d9c9d681ff12b906d605d81b5266a04820dac0bb0686187433e81b497472e8c1be975e9b2b50bc85d909114fa41520dac0bb06860cf4226861d02421a246ca90ab036a0d526cad0ab17b314fc270936b19d6326c6854ab19572143c5584bc5978a2f6428b851b1b29381619e8e04a177038485d90ed2ca643926fdca231466289464d8a34962313542708b108adb47d42b64125a75a11dc6fd81249a872d3451482a9166120866cb8d4305522af23dec8210f7940be09089829613496493184a926dd126e93f849b2e9d04ee0178039205d0356107822105262aca05dc0bb01aa1d043ab87490e9e2c2206ac0d501760a4c31685f5041e186c4d190cb048618b43a7959d0cae04ec1a250cb8176035414994589a23090c1a095ea84e319f45f790ca8177035405d8271149a18741248329089a3444a2797091a7934465f88c15185a3f5c52a46e5868a0c668a183d884e3035412a83b701761874138826f06320a7c0ec81d1089a06dc7c1944b1a2219f49948fe28633035412a841b01761874137820f278a16ec22689a30fc219548558d0f29c64c0a05dc0d5048618742fa827104de083c301841b0d9616ec05d83412bd6095412b861b089a10144d1897b09023a7c160804902424cec9ec83dd2156343c7be930281770354121841b0b760854234861d04e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf622d4c0530b5109c613893dd187916a62d3825f0b520e441ce83970d3a09bc1ba8603089210dc22686c727f6569420d94892e121f8414d8a4d1a7a30ac6188d13154116a630e869d00aa169c30b861b089211344bd85a90d8e0484b84818f289516a634e87770d91097e30e825e863f26944bd87b2857f14f411a425f8892234418f85d90d3a5fd402a82bf162216a42c98d4d048e01f403f8617134625ec32a86530cae097c228827504ae3e2422689db1a3a208c6cf89d71f4e33f42f881a7055234f24ebcb9b267e33ca3f6c5f1055234da15fc2bf11a21a742d48055063e1764123824100fe275c11289a31af61fb24ebc5d9048e01f41208da304690c7e33e85a8857f234434e85a90b26015418f843d13fa3c0433e8fe31b46115c22997f50bb2194c32b89d704ea091c15f91811c3248cc68c431f91a21a742d485931e0219f47f18da32fea176432b8247048201fc23e831f0fda073c05c8e1915761234919805697b31a5c5ec48d1889216a44688121018219f40908f010b2601541ec83dd089a4cea468c45100a616a49c68fe30ca6363432b88d10d3a19f4bfa8f0100aa164c0dd970904ea095c75d8add1b1211340dc4d89891a362215fc01f057e09aa6c6c69d0b5219f47f197f50cae2eec5268add248e465416992349b134b14923915729c5356e9238f1d223d35362e8822104813506248910681c707cc0714d3b8482106411f4d1d973a343a68cd71b0c621234284925e9a2f103c11b980a991f28bc54a965d157116a62d48c1c951f4eb411a45a98d3a283422680552fea33e436385a90b1a173430b89a312f62a3c68b8c8f1275345ea718fae9a072dd426e8abe99fb473494d82cd258d2a3e02389b1151e048a5d6cbad06fa33f20aac57f02a92e7668c84dd173933e62ec86c699e7470453e92d298e70b349624beb941a1ec49954bcdaaee2832040c02301012f261c694da970704e49a1499980aa2662133c5f904cd274610889d08e63083c5f541338e6204ca596c20d1659172e3bb85ca96bf07b4a484aa7841a2d7a0f2c04303c91bf63b98bcc8a270e1437e45099b8e14245e440bb9306180c6078b830176144c5534c1d983a169a0b2c1650489319e6398a67268231a21b6d53906da189463384f11686136c5a04c8faa524caa0d8c9010362091a60ecc1d2a25319e59f8d4909c2353260ec45104ea112403d861d00aa307400a807f271a5914123823f0ba247bc4d18c67190f55c40904c678ef21d0c9954c1d889201ec60e4a6f98ce29bc6474c1d983a2832637ca0d01e24caa630c3cb2c2a0f22051c1d703ba028a620c91f1a910f86b9c8c0f07c130d60908a0c983b4bec0914be7ad1a02c25eccf5106452f5e6468bd709be2be41548b0297af29b426f8a1e884315ec254842097ab0fec14d8a5e97a329a464382a918c1226e44d9202978b07dc9d44101858a0b0c080941084cf0a5413342d785ae464a5ddc5650d365be25dbc9670e4d2a1e1538a8696db471c53e92d8957750fcbc84a0d95762db45db8a0d21fd2ede17182e1221d2aee55d8ae7a2262b9a5d4caef1622338a5d3c73f27f9242692892172186495c92491ed12112e6e99691b896232c44a8796b52a4e1d1c3a785f50bae37525b6c2e505be0b9c8af4b11aa1e087412b823f064a01fc4a64ad5aed25ca2558ce2d05812a9e8ac91cd05e24bd2289cbb70a26353a495c293291523d61a0824305265c72479c2a91a81226e88882f12311191e3228647247d1ebe77e8c408de3101c79145af8b5e4a0a34ec44900f51976a4f83a286ab087c1aa462d843e25ba2f8c7af156117be34c89368b73468c16d92428b5f41948d0830b24e9130692d91f924ba23cc91b40b381fa273203dc07b016606d611e8052824b11a478d878b1e49015e8908057232d02ce03d80530c3a049405981b4824b01ec02985af024a113426045af80f6014c092807b0de208dc0da807f068626fc00f874f00aa5b9450341b58b5e04940da861d29363f8a2d7c07b00a6113409281b5098317bcace84510e0618bc61f93c91b1e166c4ec8a230d524d1c2e39199115200ccb0241b58c36049403d805512ce18b431086f10c3a180c1948053046e01f403f85f1137e1134260867d068210dc63781b504aa527a0dac8231b3e1c6caa382a9036a363468785b889831304ace8124898301ec02982370c361bc4092805512ce17c4503412580f6049402944458afa3ada092c6f1024a1114a0186b50d7601ec22680550c3a08dc1a185bd134619543ad83b7042e4c8c49544458de2049403d861b0c2e015430e8053046e11141d88343067a13042d78a070d3a4e1472089a30cba1312260c983273e1304503444580f6014c03f807d046e1bc4092861b086e1144226861700aa187430184450d460d04c058e4d18de226c137829b11e9226e0dc8983273e238c73c889b161252747be44458de211141a441258de201ec02a8053046e04941a1980b13462a9c35d875b076e085c9198ab794fa39fa553c07b00aa1bc40298237024a602c4d1861b0c2e25ec5fd803f1cc65714547c0fb0cc50496553807b00a608dc137829b007e015454783b1078a0e5c0924aa780f61134228805300fa015403d8a8f024207fc7ad4a8f80f6014c11b803f0c2e186c1a48c7928552a1618a836108d929ee0878ec92d5d) (ReplayFast.packedGroup 6 0x569caa44b7f99f25b72560cac1170213745bf47678ece1db4aed476798721d9c61d4cfd80f62d62011c0190046048a679c2c10586007c6d342538bca094a649cfab15dd323e73a96ec98cf304c6bf455f854a2e942af4c5584de037a620c5890b164b6232ec65d074d300613c8ff504b60e8a5fad45324e12f963a08f60955f0e64557427184e23d5a5ecc23700a5125e24b8e7297af00b4a0a4ba98a5a06e25cdc41300f92df6224807c96f714b43924b59872e09fa38fc7730e3e50645ac4b6d9aba47225a7c5590aba37b2588c5b30e591ece389870b0f652aee82b814b221516ce2d993b0813b0c4c04e81e6954302ec4ea465d84da197245fcb7b117d29b6050836a94d316042bc92888e3f1d043a4871e94b329f420f4a378b0a5214ac44a19a3b21b1a507c5970d764a4c52c49f99f62568420249dd8926423a4ebd26b260a18d498349cd8dc22d6247dc5e511f507ae0f5863522f9127e890925d093e49624a2ce77048d1b5636a92c323e60b648c347938f264f3a035c20d00d60092068c55901a1249636f910286cf145c478409d813a0d9c6d391fc92130d9c55848fb8b02390a477c9f9239121ae4358e4891b744f48bc914a917f31541be8b7c905f01ec13c475d8e8e1cf451b42c98af60b22390d07520b20b6c8504445888a414a34ed31d05b64afa33ad5a7281a09a437384fc8c9741cc84f45ada3be4c4416d92ac888b41bc16d9094877b47a498d82db25710db654189dd1f750b26354867483d747ac8bf82d9257505d638d82c8811f1c6c04781f3152904e60f593b2811f1c6c1648b3680fb0154051808f06da08dc03e8175077a1a542078901027210dc60043bd8b26589cab4867f0e2e1c341de4175888a01f4047836d00fe01542078174888b028c1fd807d011e0db411b86bf06861a5452f829f03ba2402201d5c512750c9ec0691990afe49b20bac0bb041235ecae289cc81773c8c6db407d8146023c1b6807d140e1dcc05d870506861ad43aa86030652015430989a51b3e208c193871b143102ee1b6808f047a281c5fd807f00fa0d041a188fb0ee61a8c0518603117e0dd422680bb1276571464240bb86525d6c2d68d9f10465264b308623105622e4222863880fb0db4047807f00fa08dc11e80a30c060ca402a8c0f140e0d041a18451086e11347f18bfb02ea121449d975b0176367c411871b25d90ef62b586551f62509c0e7967485430b4c88e419387f63d2452f40bb97f65674301832901760dd40c98d4f15420a8434a86c10eba100caa988db105e0ef469382c9202d100e5508d4f0be2142c6b78c411a4d0a866cf88230806526480b934a8177303c05d8d7b02421a0c99c82a1291a1f4205dc1b901750db6390869d11de1c3404786030652015432583b5067a24941b648ef8e2a1c1438687170b26023c05180550bb20d0c35a867708361d543f683b317e9192e34e87210692164c33f86550ad61c3438b8055079e073c32547b38c2636c23aac3fb14be0edc2364721811e1a7435f85d90836384c34a869304861b2c20246bf8146544a34ec0a3181e3f8c34e80a3089a1afc04785d904861c843018c3f08361b2c1f985b70d821d746334721811e0d042ec80a3089a10dc607975b12762fec9cf90ab032650cc64246bf8e421a7419486be8e43028c34e975b01462f5a35fc60306d91a76051808f0be70d0ca8945b98d5216e2201c1f503f228a2164c1fb1ad5081e5368a1f09c229a2047c0530b4e1a7419485bf0d7a023c05193f3089a30fca10408f8b4e015434e86bd0d6e1afc04789810b9a163405183b10eaa15d432086bf0d6e0ec423683fb0dde1af43518451089a1c841cd8e8f024214fc9908403118641a40a59130811f16340518a0f181e391c06f85f3128a0ec41db83b308d2085c52f820707a63cec6da8ee71e3e013c801802f011e20cc3bd80e905923c1416d8e7e8d3b014c05185a70d3a1ecc47d87050e2e1ad435d859300aa106c3f683b1076e387c5f28f111e0a0b4c73f47ed90ba4f7a3d9c0a3181e3f8c34e447d91f6384c349861908f91a762d3869d25ba384a34ec0a30c0611343d993f300a630fc20d83f30d391ece2d3877725ba1b0234ecc2d1842295489393408c37065c08e461799260a7a2d4c69f0f6511f602a938884e71c5cb13425f82420122051c61d089216a412f80a30bb201ec123807f00fa015430d861712f60904139826f06ea180c226840f086e1b1c9fd95a50d9205d43bb847d1a9a2c44a2d8727289215d41d181d903a23ed4b8486570366042434e8ce111de1fb4a178d3d034d1fb67be87ed23ca29f416692a48d3b24fc679933f1ef911f605185a90bb2015403d843704be091c03f824104e609bc3638ddb1b46195c5ec847c8d13323cad68ab8864f176468b40a38cfa097c051812102f65a54137869d0362112413983750c0601543448ba912120c9c5b64689aece1a2448489a3969e32520d8c3970241028e12f85a90d3a1124139826f00aa185c30d8437140e2e9c0d880a300fe4e32468d2d905b64a3a362c5330a6e14e46a845a980aa16a42d385cd1346103436286552f820f62362c6c50b52169c226840d082616fc34e8e7511a230fc1ec8f231e325082468c5a90b9a097c1378a4d053646bc1ec46c580aa16a42c685a70c2e25ec206869d0eee564436281cf12aa)) (q (ReplayFast.packedGroup 6 0x74c2df8469042a35441224265876e0ec4526424583a616fc2348215076e0ec41228a4c83a7074c132871d023e35fa132c27503a6085c1d983b71e223b9cb008f1f08b2530476582651e6a37d42ee858307660ec473f8d4d146e0e1c7b44459823e11644d4c07b04fd116678884591e16370c6454459935201ec4e1845884eb09240e98217023e09d438e8ab6935338e478882e11e15074e75581d3076e0ec45268469042a0ed469d85d92bc11da69c58e9a8e3b0edc1d88a5e83a7074c17ece3905fa387c79d82f11cfd0bf678282d91cfd074e75581d304c7390473f41d38e8a047c1d887530e9a1d540e9850707660edc131807b0ed1098e1da83b1076e29c40e98dc3042e403c2348e8305fa3a1a0e9c1d3023e370c1318df71bd20b6c714426383a6370c131871d1d4a402c16d8f588e3b0ecc1d88b2284c7074c08f87932d2a1d341d987570e8a1d4c1db83b113521c74752817b0742353413c96011fb9074e6e1811f042e11a41d98757076e307c5318c811d4a4d9c3e987db26be1e8c0e990051de65e5477d41d383be0ecc0e983b70762098c38b8efb074605ec3994c81842e0ed41d88efd268a3a0c64084691d0e0bf41da83b7076229c277ec4a3042d3aae10b8a7d1d55061e0c38ac094c7047c5314ef1abfa57325b9c76f1ed913565b984d516e93b6e32b8554830f061c8ae90ad031245fa764d3ef023505260a481432849061e7648187030643ba764d0e3030a4bca008c0a700de0042250c4a128713af622391589d6f189c1464eb586560ac41794e4fa882384a6c8c57512b621743914c678e92110cb908ee083cb476c9bd82c483c7047c0f2409983c6026234cc20f1b2115ce2b98698983f3d1460f4bb78682014a0f8c38f1c9d05d61f18c66811f05d4047413983e204e2116c2330aca08342ac8bb7045929ee08a8a7a91eb23d41234b35876a2cd2702ce05048d03561db80d49d534c544f34023804650aa688cd11048d3a7e1d98f4c9d270edc92745cb841e172a14bd613052d2b8e1ba8ae28d33159434c4d098b1e488260fd24b27d92de62c98d08952742d453e90da8b531dcc2d489a51e5126be283971a8f8f175c3e3437b86f60d22137c9af183e0e0c5bc42638bea09bc54982629d1f0bc49864e7984fe3e9413c4e778b26028c30f47b780620fa441e87b701e6003c08d46e59cee1b948b54e77882639dc8988e79089642ba73cd1851cf211248c34e798c6a15e407080291f3e10cc8b948e580a2239273bc415208d2f5e028802d17ae084c18587d309b25e8a644c2cd08211a6634c8c889cc707640e881b29ca706e45604dd383ba0c8c6e94083810650ea721d7751add2ece0d587248dbb18ac36e4a3f976623cc51f4e4194fa085a08fc44b042e029453e811e9c33140ca194dfb85b63c12645c2cb1e09320635e834888af115c03e47efac0e09aa3efc7ef1902322a36bc7df2ab50ad636b82b52a19122605d84889bdb0a5413c4ddb8956128c8954d3798720b941669137092244ea04cc0991a6d197e551947515210fc61f8804886d705ac32f836a8c3703e430d4dc7a1020b6c8354db7875a0ea462843a5874a28326cec03309d924f607d893d2a7d270e052827e84fb029413e47a1a7f656946dc46fba5ce1312287c3fb133d125e004843d8d525742208d245236e3674955858b26ce4d143ed87a3107610449618451086e113486c87a1256a4af46a680e1092e12c40bd9077256e4b6c8a04411a36e36749559345082210d425192bc882346dc6ce92ab26ce1f5c9c087d3107e4d144e192c1256a3fb4208844f257a12c437d851b0a1e450495095e50352489c1368ac0882346dc21e920926ce1f5c9c0858b256a4e2c3ed87a30fa64d4c86c87a113760a9c83b961b08224ac26ced1b708961124219844721b24b0c95a92bd17b756242c285e3011635343e98a37107e561a4e1d1b717b64aac224844b08664b0c86c92b50c6a270a5edca7d236d10f68db9245087a4b045ed86352586112482d4bdba36e10f4960857f1b3a2f6c22492c297b7371c21992b50bc646dc5ed8db69b8f46dc21e92c10afe36766ce92aa9b6f112c86c443da48a36dc86c8dc7087a41da3d0d0d90f4246da6e3c23b00a536de8db844b20b536d6136872683ab15fc0ea969c93931a5c361443da36e10f482d47a193924ad221ecdb71b6a4b0c07091b700f21e543d089c9087a4ad26dbcdb5258603846db8449255536de8db858b268a56f4088817b024245026dac0e1236e00b42c295890fb61e8c056800b11c9314e2c18c5296df56245ed87d50a9658ba058c08926a21e849c0959501620e0480049af87120e145b742ef9de226bc1774db18142116a6d3d4fd0cfe06ec32a8f889167022c7f688b329b11b7636e94ac9b2b3fd48c04d9192ce5d126c6c0210ee6173c2ea93c287871c6c1e14d898e7e5fba6bfc0a304fd2db6a0d8b6c9ad7013c5eb4d5d8b0a3b6a4c9c21508d21c24a7e93008db71c7457486dd0db6264a43ec87d07d5033692a90c3019a49226a8c24100a52ba6574871c9a9f022c0794d4d806657547fd4d41806600b48104d37aaae099c2364d1d9d7a22cc8004d17a01a1abc35591f08b2b165403e85930b1a345a68cc40f24a5345e36395128a9f15742ac854e9a27091cb6e4c39987212ac6a04c39a3aa12548804b81a73e) (q (ReplayFast.packedGroup 6 0x29fe83c8a7594fa41324d0c1712e063a024cec1f92ec10ed678083b4920734dc7fe47399a5a348c6928cfb1f363372184ca8914fe2aa455185192e7d071e5f883092b82071a184c309189629d458781f319821ddc7838343101a2e2c7008cbd0716043c661851919465cfcab28c96861333042ec8bf0838f071c58783090e7233045f8980118951ce66608777038e0ca4a1a8bf11716330c65e8b0f198214647b18c4b110e20349db838b16e6328a184c335195d071e65e8cc1038e32bc3bb8b0f06121ce45c58cb7197e267428385190a1a330c65d86df2ee237d426b8bf119720d0c481499d8c4a29d40648cbd0a66071c6578b0f03e63304351899d1342150c6e789bd28de3bd4442888b112216fc2d0857900e201bc42b93492aca171ca3994f7192e227c04595031c391ce60e38caf0e720e5c62547399982071c2b88cae86131db465f41c798962c3c53a8cbd03e637dc1dd882d10be1f0c4148809198209440518dfb194637f47128cb90d2a071c661877312fe1ce414441c7961e29d47128cb9014607cc6fb83bb104a205c416885f1052204440487b90182071c7e58cbe838f1b4c53a8b0f03e6141c2858cbb1c3e04a40e781dd027e3bac64b8109100a0ac475a8153004e0d64b65830900de058c0e34e2589ae2c3a70fcf8d198229d41288ee509060f6c1f98cb708b610747684dfd99460ee45878cc114ea2e2c09084d7021e155c5b98cb9076632ec28383a30dbe3ca43328eaf196e325c65f8e8107e63c8a6fdccbd161e37dc6fd8b8b0242043c1d9839303b6330a6fdcb0f14ea32f40f98df7077620b442f8391018237ec28388de9bf72c3c6608a752676135c65c8483197e0fcc7408cb69bef0e0c1c28c4b171655bc6614df58bb25b72660cb0f2e163302409c813169537ce2cf830e9bd30cd41958b1c9b870e1463b4dc187062b026dccd451ae92dce1be8fe6854b0a9475b93bd16e516f62c2948504250166a7285bd00b136661fd872714bd15862b091750dc90f5e6e083d70dca364616c841087af0b6c1eb42bb9baa2eec2da91ef12ce0aec6744d6da7460d640ad8bbe9a132b040f781ed14c9322e1888960985b30846168c151c0e2952640c1210765307e08783b280b301646c8480580b22012499c05912651bee02c86fa8f4301643d047b380b21eca38fc0590e3d027602c809c921301644844c1b80b2395a4a2c0591289283e02c8a0e956301645584a8580b22a123f6c0590fd91e3e02c878e97770164980419980b206623c1c0590f052ed602c8f6696a3016493d4b2d80b249f20bcc05902f12c8e02c8d08956f01649ba4ab380b238b20cec05903391d7602c875c94e30164949405d80b201722fdc0590bf5298e02c8db88cb3016432c4a3780b22ed233dc0590cf5050602c8140942701646f949c380b2306a4aec059156523fe02c895c91cf0164596400780b2001a450c05911fd225602c88e690bb0164450484580b222523bfc05910b91d6e02c88448eb301643bf474b80b21d6a3a1c0590eb117ae02c874a8bcf01643a1451180b217aa25fc0590bcd016e02c805a897b016425f449980b212f223bc059093111be02c847688db0164237428980b211b20f3c05903cd09be12382892dba09b44e18511146e0484509865717762b74137928c946f01642c7826d1386144433e93752c163b6c50949c3afea19f2288c0c10a21241602c89048a23095413680950a2219f2482c29311fd14467c180590d7214443ad8657120a0484649928c8a23016410793788a1314247ed85111b3235b24dbc66f0dc91fa616687b785ca44da3b4c2e70dc91d5e02c8f0f003e4f023a9d0f9224a44b4818821717ad1d361be83b28203040482041e180b207822eec015003e1772316c0150c591d161c8871d84aa09da36bc5d9120518b600f89b68bbb18b44cf41db8a32076a2e2c2af2fa9170e19e8e008603171418042b9802e0ae475d459d8c62394a265c4a909561b92234c1850f6d116602c858d0d721acc2e7885d134a391a1dac05916a219f21d9c3b322a6112c85383b322a63af41d99153076a457487f8bdb08664552204c5830fd223121dbd35f26a63b3a1dac44922a60ece53e90fe8763573cb1484d929e90b2e16f82cb05c243ea1a3c2a91ee10bf601985851a390a0e88690f90c6a442a13ac3af280909962d186d684c7087c47542178b0a15fc9434177854e031c0bb41e5858a4e7c00e81df83ca48a20e9c53f024b046455f411f89723bc202cc11f00b211a410a81df0ea60edc1d881250812132c51095c109a629da092c265023f0bf408f82751e75047e73f811f04c637d401982171e5e220c3e9877d03a63c2c02c8469042a0ed41d885972dc20d1c204812484eb39fc6e18dfa84c711a410b8f2f023e37d43518d9c842f104c02c41d387660ed410b8f051d86085c7828dc303a638e210bc2cd1cfd074e1748f3a80b3098c08f827503a60edc1d980592c0211a42d182170afa0ed41d882830c6a0d2435185c31152228c3ee938126ce1da2141c05908d208541d98757050601ec7f0428383a60edc1d980592c02085c2be83b11c4a3ac47f48a5f1a9a4d1413f845b02325a54736405980b20ca413a4245814609e202cc05908b23bba02cc469050611641228dfd1d0e103c2ce80591edd11663a687450ea60ec4417875484eb) (ReplayFast.packedGroup 6 0x1bfc6ac442f8af614a42938533174510b6433847a880314e42998435085e1b14200858119ca14d46a9842d13be35240e48427168213c44d28d59065a131c2d98d210686308a2d9c4270cca1cd4251965c898f128c7bb442f8a6614e429a8d53086a10b421789df1a921b140e483e3084e131c32a8b4109e21a5450296e5007e106a278c53909e116063628f23086e1b142c08fb126f6109c32a85350a6614e46a9842d13be12740e480350b7615d42bb83e910664d7c42585b323de25241408f371eaa3ba2425c5390a6614d46a984270d8a16049bd84fb270635244e1884a898f14d429984c52f82131c3a381d70a02359c6c584df16b924761c096ce8b0310d421387e72d0a160432b94232b7e1224206813f287a0abc10881090cca14e43978533196e10b46aa8a9d109655944d28d211ab20aa41c29765105220245a0833505ed212e29985391aae137c5a04581ab4e15ee29c85350a66354a0e4c57b1096160472885390a6a06fc0e4872f0a66354c0b68a9d0a5206e40d98d5506ea2d040ff8d2105525d9441687ad0296039a2c0ce510a7214cc5dc85390a661602425c57b109624742838eeb084e101c36289558b2e255248ec57b088e212c0bd849d1cca00c42198fdf2f4e21469bb95e29097127429c84490866111c425802910a221ec0c290071fbe4f34795487b8a7214cc5dc4851909610cc72c97a7109a21045c584071ca9212e42584151b51212e2238433082a374425388508b0304646a4457b893a16042bd8407081e36fc65d8fc71d212126051845a8af7101c3e9883f2f4e3e8c65d85390a6610dc6aa857b1f71160621385390a6a14cc2c08f9d0866111c6a986c50e5a3c8cb428d0519ca0ac47a745818b02212c43e88490fba21ec6578fb890fb2e2c20c8dbe90f7160465e484b8b023eccaf38843109e5e9c7d1877d113e168421b97bd1f71160629c8533089210cc20984151aaa13e4421884f2f4e3f947f586351e4113e6af38b8b1bad127624e8e090892389c2198407082638447068e210b025eb224ec4f91c1a212c70a887b093a379421385350a6e14cc206840f1c42369446b88331072218c4398e4909c637e43518d790fcd212e213849d1bca21ec29a85370a665714090802702f637ac2c583eb106620e441f887310fe212c2718e1b0d46505c290487b893a379421384a30922386c70a95bf0a52048227cc49d1bca109c43d8843109e21f425184911c3613e470a487d90f61df44198cbe90f712746f283ff1716579c6f88da51c4208eca22484b893a379421384f98caa13e470897ad089a389a23dc64f01ea11ea259c57d07d5127624e8e1b0a6e14cc253884b1c1200e42598e210afa0fac28e88391c1a21cc272814b081e3692259c49d1c36129c20c840d1b4a12cc706484b893a386c25384151b4a12cc2038e0c893b12742238e08893b12ac24e451d992e3fe224ec4471c1200e421a8e11089a212c713442790fa12742138bf10a3a389c5b984470866386c43d8e1090fb147424e842716e6111c2528e1a8a3b112c24e44b38a6e14cc0a58f6b171512762138b731972147424e8e091f5a12cc7288e9105da3f0c7c346f9af5a3e8a24ec51d1972109c24e8b728a3b32e44e3891d005e34946258bf108721474803884b1fbd14765b9858707d620e443f8833107e2fc429a853310fa14747f586f92f6a3e5c7388f02989732e44e3891d005e2dcc6608bf116e6399443e8e6e938f32e42138bf116e638247dc8c4b1f59247665c842717e22dcc48e8e091f723eb44e38c4b90f610e47d149c7923a32e47d684a516e524765b984a9189632e45f8891d200e3a9c01d884b1a5924765f88b73123a3774759803b138e1064808491d96e6161c48e4c4b96e6161c65c842717e2389c70d84af123b2474bd7449d895e12746258e1b1fe6010cae24d2d88723f7a43ec58710f934965b98587084e2fc47138e1b10fb21f4bd74cc3805e00e46d44ca38a7214dc29984e510de21cc3be88391945330625a85370a66400c0a5966c9097212cbd64cb9884e2fc45b9844f086a389c7048e110bc65eb441f883311564dfc65c8de4997f39cc6f54cb9884e2fc47138b73245e5a547014581af6e21321ffc5390a6e0ffa2bdc6351e2d109e65c8bf116e6109c7dc840708263f5480895e70af61aa49b14427997214e429b8581197632fc20984151fa2375c02883f91086213c21384331fc932fe65d85390a6e3e747d984191b7e01441fc88490fba32f6ac48e909977101c2068fb28b0332e45b98581080e103c6df8cb7094a3eb421a80291f4614e49e68f168b032dcc65c86a90a7214dc29985811f3a32ec271886f107e109c2198fc499772dcc25284471f991606354858126c6579a65ccb73095232de29c85331a9132be421884f086e5e9c7d14ca38c9a0fe24e3c5370a66271a428c5350a6637244288dd0992f4e44af349c7938e3ce2625c4af096a39925b9cb7320322fc629c8533014631aa5b9ceb916e629f47df4b8b8a7214dcbd04b7396e6112c7154b7396e610cc7f789bb1e792dce6ef8b73083240525b9cb73082a3efa5b9ce8b2f522dcc2258fbe96e72dcc21c8fee96e714e429a85e3084620fc4198e2e94c318d45304b0f95ba093c5774a898826103449f8a9314fe038454491bb237a4f2c8e24a8994fa4b5c966858511c9)))) (q (q (ReplayFast.packedGroup 6 0x1ecc50341b3835e28dc02a868c835f017429681e30e4a45ec60e85d90d8503c6a28861680bb0c4c5be81af073a017414e80f103c64fa42968e3b03660744af8829e836706ccaf894b2862706bc14e93e906920e7452f839501e208249df83150626132450341af80ba03c45d4405d87c60e541f2805d08ae06bca20829d03c64fa41fb840d081e5d0a1fbd3bf03ba133450343e581e208241f181af073a0a7407893e9191a112c4fd8a7d2eb636cc4db405d87c60e7414e80f103c64fa402e83490626064c10443e388ae2dea1a3c2910fdd0a761a3847d05390d1e2ec81e2853b078c02a829d0baa173c35b852d18350a76709852d288103c60f1805516fa0d1c078829d1c2503c65be8b7b032e06842969733068e03c40f193e906920f8c22d83e5013600fc11b802287cb0d2411c8c7f081a02ec7d8409b813623fc12143e3a7d20d244d88d78813729acad581e70136035a1a3ccef1b110a766c685d50b9e1adc0d68c1a83c755bcb6e41c984120c444f041c591fe08ca0dfc49b053a49fa0c1d6dd0bb2344a078c1a91765019696f91c105b64a42007cd2f19fe34d4c0486d8801b130c0f3400589224972001c003081a00140328eac800b000c032800f000a10346eb4005800a0034255814b07fd01960078005001a12ac032814b2ca636ba032c005001a12ac01c85370a6659b4259400f881e000e001800f1b8a001400684ab1d2e1064b298fd0801f000c002800d095600e40c185370a66052c272887310720fac2c184511fa900360018183001e07142078cbb1b7e3a442178fc6800b060c002800d000a01940df84070306010cae280f11f523d2c21683e2837f01940c180430a7214cc0d595c5080e3ea47d6848f1a9101960018183001f112c7ce4005800a003c0c180fd00ca06fc0cf932480cb060c02a80fd0086000c0488025196e0194251844f1f9906fe0c181bf03ae078a0dfc183084e1954a1180550086000c29981e7098604f464f8fcd2012128c638400f830632dc22781be800b000c0028e55081e00140018e55001e1034734400f800a36a46618e5f09220fdc00781511c89003e21385350a6e235c419935310c611d423d80e91c7e5cf417d831103910016002818309220f92002c00507f2000c29b85331ce620cc41c883f10c621cc43f84e30d46003c2068fc8801f14e429a853708ea11cc00780e90aa619042158183084e14d4299886d264a51840bd86ef0a4234b2002c3f9000a060c29a85371fee12441a343ff8a6e14ccb368e7287ef14dc299849107ee13921fcc00500063ab42068e9687ef14d429b886f10e6218c41c8e7b08e50016001800507ee103c74b43f7800a000c2078fc90922594a002c1830a6a14dc0028dcd092236bc1a3ce731066218c1fb40058afa00bc00283eb1066218c1a381830a6a14dc75083f788ea03a46f343478afa00bc1f58797107900160c184910946113c7f94003868e001400184f8800b0d1c00283f30306109c29c8537007a10042118ff71cd21954a1180fd00aa3c8c00183ff07f20fdc76e804b0b36009411a8095289240241fd8f308847000caf343e5894621b47f9400387ca060c5f8844f0872000a200c3e5068e12ac28e8ead07ca12ac28e83470b1639cc6518833029a1df47bd83ff17b23b721f2c347038a3ecc20095e6868f07141f283e3109a21041a343e5830610e42278bf1084a000e3be883307ca210c42785390a6a000c2a3842287cb3fac7ef858309460f92212c183087214e429a853717160fe41fb800b000215141f48833107e109420c8dc8885f1f4c41f83e28803210c42783e38306114421c86f91f7107162258182800b00140c181c5091e112c2278fac838b07144328841000a060c2258347abce21f47d941c5800a14d429b97a508ea03a40e241c9aab638d20e2c1831bce060c006c44b1ca1001629c85350a6e12440e2847508e6001400641c58a7214dc4328787108220e41fb83f90a8a1932006c00d0a925fcc1fc41bf895613c20c1c5350a6614e46a981830a4e10bc39a8539038a06fc397853310f6131c6a44183893a07241a3842f08020f8c29c8533177231ac65b84fd1c96060c0c48e6489fb1cd429c81c5037e1cbc2998399098f1fc46ac43478a7214cc635842f0802127429c8533098e10dc5dc8d55153a34841a384fd1cde061480344fd8a7214cc6ac82a9085e2ee4200849d039200d439a96890bca24bc68283930c610d1e29c8533085e2ee421386650e6a1cbc1a38387104e230437f851b1a91131e0e483e3109110be2998539080210bc21a81c91a92131c278c4a31cc9131e29985391a9212ac0e4442f8a6a14cc29c8d5302da07241f184270a5614a427f970908b510062638427085e1954a11857b080204240e483e30a7214cc6a489df1ab213c427e872d08b6140c68286030b264d84aae86e70b022ee499d83dc8b0306fc397870089fb14cc29c8d490af61cd40e281bf0e5e14a43f88bb889e314cc29c8d49084e19543328735038a06fc397816d2d462ee448e8d04898f109c2178655284615ec20081c907c61b7c485852703ae116c2c993610e1a184c0108ba70aea1fb4bc9442f880215ec0e483e3084e10bcaf484fd08b6194c7f1442f8af61004a53852910f615ec29385070212109c33287350a7207140df872f0a6610bc0c687c311b2) (q (ReplayFast.packedGroup 6 0x7b4568449b8aca194c2a0823487db00d42c187db0fae1e8c41d93810e660fb428d900089171b9420882cf07ad12264a4870288fb5f0432a96ac88f74c9c97f8abe88eb376c253912288e709fc13c8391035a5e520dcc3a315060e9a0c3c27f0372061a22bc02d199110be85191a68857179c94e436385ca1da219dd37b12be4e0a18ec5872a9d0c5633c867712ce36ea108c8f3147107969f9871d149906ee0878383076505f699b9458813b02740be41278706316a06bc315063a08fa007c00f0856544a007c42b001e0a7434a8a08801f1c5c38886790422195c38487190856035c02e842f12ce0cec1b18121031e003c0f2842d17c1003e32b95b30e321c5c33c82110e1210ac06b842f12ce0d8c09395a506762edc0078ec313ee06ea217c657066e1af4029818283cb0b1400e939f283e4d54108841b112a15d40f293870c01035e38b80d6885b19fc34b8341066e2862215c71701ae0e4c38c97d90e2e003c6d8827886c704149df84891622122a19dc65706ba13cc00f869883773b8422d40d78e22195c06b82c30e12165c0dd87510cfd06ee209865701ae0b0c2cb871100ba08444b387570cfe559410040d786ba165c384821101ae0a740dd84330c01035e32b833b003a007c1c7859700ba08444b380d704022aca19dc39306ba0d3c007805d0dde0cec1fd9681294644bc85290f9222e1794a0093571ee50cee32b82c506ba165c108829d08660d8a19bc5d929fd003e19b867908960174007839301864c9432b82c5071e0d7405287190e221c241ba833b06220c744c9950f0eaa30b40df848b08721cb219dc6790b1e0e4c06193250cae0b141c7835d014a1c64388837506760a7414d8a850d42297c120941d037e30b219dc58f01861d3ca9e88eb053200f40ee82431b790cde225865700ba003c1c980c3058a2d4c1c795b30e321c4438483750cfe1a5c3aa84390cae0844162867f0ea2259c992872d19aa06fc19b831b08550cde052833700a62edc69d4337a9d630b2007c42d00ba195c163844b01860e641618137003a1c64bec93bf2d0a0294388870906ea115c19b842f2d8e55ac007433780ba195c16380c3089610e4216839905861c64bec93bf2d0a0294384837504221b742d4937b001f30b40df90372ef6003c53e82e5066e135419d91650a1a305a22bc05d0cae0b1c0618439085a0e641618137003a56cc384842b0dba31b41a6400f8ece538cbbd84d502323024b9684db001d10be29e8230885b017432b82c701860e6416181370e325f64ad9842d085e087400e842a885f09041218341062a3462216c05d0cae0b1c21c80c307320b0c09b801d2b661c4438482110b1e17ac2ba86dd08570804422442794fa4692128c0070b6d078e140825112cd026e4038eae80bb078c213805d01361c5c38a9339085610b43a7872700ba026c38a8717037210b49f4842e857f0904123805f057d10be328874f0b261c14386842f035e19fcb0e82410ea20afa217c0550d6a38c41a4442d80ba55bc21686772a2510b6ab7805d01361c1438682890efe1c5c38a81b90856539cb42933b0b2601549f4857512e616d412082432b420d24ae39355141110ae02e809b0e2e1c5499d81b90b2601542fa842b0cae1f9c07d873116f231e4b4085b500fa0c92215c09b0bea55bc9ff8d7b04d1109e228809a84eb3b0c02b4003800609d20a4c0030291109600191508847000c70e4401800656e206dc00301b50ffe00187c887f3000c3e641cb8006072a1fbc0030f190fc600187ca87cb000c39d43e3800623821cec00311b90d4e001889c8543000c44c429d8e221c24144409b853a55bc02e809b2a2601544e1897f14110a76ab795130ee6069636b8a08817b47ac258910c8137026c2d5805d0b1e1d043a780550a5a02f4209840d0bb2116c2fd85750caa066e2628a06817b017404d858f00aa176405b80bd1b4e281a04dc09b2ade0174123819b034a026cab783fb27d20e720d2c09b0e9e5af20cdc7410e9e165c364840b2dc2131463f409b80ba14b4ab7809b03361d3c02a93e9053a007c1a981a5080e0a821a9c01f0e9e015420782a1adca282214ec05d0a5a55bc04d969b03361d3c02a93e9024659c4775829d034a103cb9783490906282214ec05d2ade101c4aa8a08834b1d043a482430a7a1d3c22d85fb134a29ac9d8409b8a5a2f940cd87490e821d3c02e805527d2005c03f82430a7a0fc4b4081970342116c2fd89a501360d220cdc52d0e921d3c02e805527d25a6c0cd862b18da0d24535821d007a54149be93bf1af1066e5f281a503360a84121829d06a50a86a4d956f0e9e10e4207852b2d5a282214ec2432b561d6459a41b383663b5c8cc41b3807600dc89141af88ee2ed202bc05715c60a8487c405dae6614b40d981af00ba4fa452f89e083674fa414e805503c601740d981af14be0e541cecc65127d0e562098415048d0c4e4e88eba853b0a74370839524e6307214ec1af27d2297c02e81e300aa112469d8c3f18ae2c243098713032e06843858bbb1c62284a0d7c05d03c606bc10e8d3a835f01740f18d3b00ba06bc0f1829d0bb226ca14ec1af052614b471d805d2ade0fec9f4817b19c6495c90b844908a2492486185872c4506ce3b986da835f14b402e81e3035e06cc3b985d915d106ceab79512835f06cc0d780550c32) (ReplayFast.packedGroup 6 0x11c02183608d1335bc1548d268a6f34bc1548d8088bb0aa4691436186920d84090414180f614da04dc6f90bb208d406f8047008620bc01f86f9008e026c688841a8137048400b80df04aa0b0401f86f904860a4412c823501361be406f804700860054009807b135216640d6814112d2116c2b9843081370174009801701be0954160803f0df223d411a83430652011c02181090cca270c366807b13520dd40d6841b08b60fcc20e845d0d121c1404d8cdd1a3e33ec42d8ed081370aa44188d0d013633b2382c4dd0e0a2ce4a9d8b3c8e0b0aa4766851516d51a2638282a90d122d8a382ccff1a72337c6908eaf10163a02344c2a91a2a364c6788eaf100e560a22ec45d0d12137451a8a270a2a3b32344c08f152a2ad45458ab915021a2443082b1094618d4953445d95222a6c5528aa91452560c312970308b908d6382803f0df2091c06f8043026e478406f86f9007e091c02180a3026e1c1411a89e919c508d606f86f9007e091c009823f0b6208d402180a304f2095409b8705002e0b0401f80430cfa10be2a2939d01c210bc16890b28e0b1be401f97fc8df31be406f8c87008e037c03d80df0df2010c380cb5902411be61a28add008e00fc02194e327ae137453f8a9301c2295a18fc679063d14de239812086c333f4ab840df8d620fec06f9513040f1ddc48c97d50ea20d843c140df807e5b7436182470bb2004c01f96dd0d8608fc12385b1046a010c37c87750e0214dc60780df18c21a0c10382730e091c06021803f0d865b7438082468df3004c01f96dd0d8608fc12385b1046a0fec0218015275e0f2c0e886f90e4d1c1652480b48df35b7412386f90e03292454446f98a6e1f441c78c548db751b48b484ad261d1b6677693ad13b513962728f6520a200a485c468d8ee61a3414446938242017478045598ab215943498a188daf05d4362841526411b1660990b90062440227ed4a309f91b0eb6e85f30d631a846178bd08d4353c458146998e3e40ba1bfca7113490d6636982b106fe0d62326c6d30f8a2842318c15b2a81185e64894cc8c23072444d459d84fe1672300c58516dd17ee4c388ac8beb0ecc94682e5059e46aa2f5c657001e1a022f3c0290ef61e745f345cf80ba04822d9c5972dc112562a7944688b3380433e43f987f21fdc14544538e2a1164b1342e38bb22722170c1211b061472122d4a30477048428e41e18cfa13e20c1c16f0835059e17182e10dc902be05781670826604c20680692376413428e85a9237a56a4b144167b02602bc20993452492350c28e806902964d1483c40af82ce060c05781e1020a2fb422a8c7a83c3059c1eb418382ce604c0578a8907ae04145f6845318f5059ec09851d00ca060c09b81e11eea059ca5141e183060074bc598130bb22a240f094608307604c032823b018601740b38f750306518211dc01d2f160cdc2d8801d046a019432a8f75039a07640b382450896147418e920a832728a45a68b312cca2cfa057c4a70a390196033806506361034550406580ca08ec05786110bb2544c09bc0a3151102d605a8a9901c2433c16d90b4816b371c82640af8c2202d41eb80f7015d02d6032823b0c2207740e781d70b6202d400b801f01ee2a9c28e8fff0326184405a80170b62073c0ee81d7003e2a9c09b8245a75e0f243a08db4826f01942ec80b50c2203dc7ff851d0cfa55bc18e40b580ce18441068137016a4c9428e8fff048a0c764f98d830552383a122c065026e17640e788890cf904de032823b0c2207746f3851d1ffe04dc0c9c3fb0e4e09bc02e94a2826f075c0e785b10e8601942ec861103ba04dc9d783c90e2219f209bc1931ffd02be1eb9395265501962d985b100ce08cc18d81370c2207740e78053092a20140908de7048a471c8ca904d004e011c0bd90b527364cac070969500ca02bc18e44958b6616c40338233063604dc09f8611039e14741eb91952c8e173c8df8741275e1254a7145cf8b62083459688588b6716c40338233063604dc308820d0b66091428e8fff05b25b742e780b508f5173e029906b219e038452a8115143909162d88067046604dca4581211bce017433e8905048a5b722d9c5b100a6019c119831b026e18440ee81cf2656080c1eb93952d2a20140908065008e05ec9cd8c410b6612bc54c95bd21b916ce2d8806704660c6c09b948b0c22379cb6e81212ae2028ca718279040624142d945b7832e06840f345b381da21641018faf014603ec9ca929c8b5710cc20d413b807604ea2d4c039006e541a2c0d6b9190115ee13f96dc8aa7111c9204549ab825ca44a089b68207040cb6c454785d60bb4372454585ce3222163c2c7161d15062f58895083514e6018802b204d14de2c682468a6b1f7c3f98c708a671e8c3da81851d9114b6060827882f305e4119452b870e265a290c5851a990f8e3fd83e28a3b148487e83950a391486290914f01465b72290c521206a43f42c2852d0826101c8a68bd7228d148687e852b082a103c20c914f228a451c290914c8a5b147487e452b8a5611248a2452b94fa43f2290ca61223d147653e914489ff4d8c35844fd82421b9227cc6730dc913c635a829d0cee19e44b3427584ea0bba16bc2ed05ad139601a802f0076407a271c32b15e91356383870f0511133646a82152315131e73093fa823f168408f449d83f6))) (q (ReplayFast.packedGroup 6 0xdfa243c0c91a9511d65f7807d0dc9078637781e088a70e2460f413982722f1476042458ee63634bf8420b96fa082c9d787770d7d082e05196dd03a2082c12281bf0b26589c3ae83e10eee559415f4245814607fc1058b7f07ad082e02a80a300ba186430993692f3e1dd4385820b024227841fd82451baa29221ebc61709f9082e3bb820a879f1cf41e542739bb611d49354041854e01020dfc5d90146589c139805508a62e6c9b48449079e0f5c4b983fb0caa195c0df89a31ab50f5e2ec80a32c4e1c345da43cf814617642e79626876f09e45ea434b83de143471e427da77609f414542278d22198a00dc0130036089c4bb4211947e084452242a3a65e32a41518a8c861f0064b3f42e792b61dd49d3426baa22487ca8742519796543a002c00524b1074e31a93e0835747cc0e992e105ca06ac37241d3882a06d498e930f03a61b6cb2941d3a61e06d498e96532b8e335a0d5c54508ca29f4987419f8b0a502a092d327024906562db93ac8283189c2f440b387ae122c173826a80fb4c9c0e9405f97b226fa020ce89038d00968ad86870082017c012405b91aa529414540238bca3b1c1db88aa80430d5c58b400780fa001c02d8239033e065447f82370352008402180b7004a5714011834923b602cc11084050aa102ce68885508047010c0038341004501f600381a9033e0f3c39f83430086571449b8a0680b7030405b807d028201740ca819f00b6010c225840f035200840d584bf13a2265405986c31a7a366c6e184c08283001c0ca819f00b6010c0d4802106860f3c39f80b7132a121a03ec0070be6001c12180070bb2010c1a48023ab8a35e2003c19f032a014c011807d089602dc0d48021008659fc20d8007069657144a687e113f101f601180530aa206540cf8043000e59fc6f395c501ee476c20287e104a256841a287770d8201746d1402380461adc05b81a90042010c20696e501822822011c44b00fa0d2c02180b7035200841a6840d28aa1cfcb728195033e008c63f8b51028209da042ccf5010902ce00f80b2843308641874229872e08a22b5c277035209e22a6c0291a3913ce6b78d492cca349a261c025043e267a22bc02f07d5027e04f8a6c863f1dcc18f42d785ae4cc21bfc37d0c61083e107837e84970e2412542e386820b8a218c5851e81098e009826282cf059c573417582ea1b12217c00f1c450eee01d84568573007c15c439f8c2a1b72174c1d905d10d962ae857286c315f4b1e433b8a8a2342193c32919250c5e1078a0e85d3073448442d196ae0aa4599426b85a20ba487d42358b4a30ea118c0152cfd08a60608d7e84070e5c2b141e79ee20e1ca7c863e828f0e8402e839e827f4d14079c4ab0a39037e228976c810b277484940278f56518a00bd45d1a7d00560518043008e048402e80150cfa009c6bf81ad072e006449f8c3f134500560238019008635fc09081ad04f2009c0cb8391072e02142ec801515ba24fa00ac0431afe04841cb8391032e06b40138279010a17642e681a1002e0054009823104d63a4c09f85d907b102160238019008600fc00b8247127e2b746d8954b27060f62013c0a30652010c6bf8121034206b40cb8391072e0174009803f008e0dd400c8027002e09e410180f3010a368c33e86bb0d6a1af420d845b1726037c3ad84c31bda079a06fd42f17a6037a079c95f06c902160238019187e010c01f817b08b6023c20e8085169a2cc459f8a292cc20324b819486810b4f240428a911a52347c67d8f13011a549406c8625075603cc0a380870a9902161d483bb105a4f24789808d2a4a03cc0a38087010a072a101c27907225e520a7c5f90bfa12f206fcdb109d20c9c51180df233248e4934886b1105037e1f48a7d1066464c8d8919e816b1764531409b8406151491191a680f7294460182a91819006606f8047016a01ec05a809b00320d0406f80470086005c00a827f04f204842398391032e06b40d0825908b60504218954b1f620f620a0c3170522079a00cc14101be053c04d803f057a006410e89990ba2175c2ba840d2052281a0a7c0b5069a010c06f80a30e01050606f80470086050405ac0df014602d406f8043013600fc02380170aca1a7c94e8321045211cc12f40b581be321c05a8361002a010c06f809b029e005c94e856b046a10bc13c827f0676580a217c04301be005c94e856b008e09e413f84f30b32198400c8b8f2d2a27bc1b2d1fb1b610d8604d9383029e0f6219cd3d71f820b1e26e94e2816b037c0218279049209fc0a7809b007e005c00a8013067608c411a825506c224ac1b282c7040e55c470085db067202d4486433996aa0ce42b142c780260054021803f01be026c0a78017046208d41b0836504f224ac163806527ae2bbc19a88a1085e294a163c013002a010c01f80df0136053c00b8231046a0d841b2827904aa0c8c34d82c71511159e49c94e286cb004c0a780df008609e4495825504fe026c00b87b1063610ac07687730eee27bc0cb81a11d250d8606f804304f209540a7809b007e006400b8a8906c259c43d8855d2732323c89a4361af8e324a11ac567149908c613c856b04b24a7411897f91029053e04d80df007e010c00c8017002a08fc123821d0bb2175c38180a3046a15ac94e9383029d08d613f827906ca159c6ea8e790ef1026e04d823501be) (q (ReplayFast.packedGroup 6 0x117e08a84f888a72b9419a8c1487eb132c4fd43a1afea0c0618083a107ea0cfc4c1939f087f238c06d43f58eee515a1f3c00726490e860b197f486030c04bfa835b86865b72180c35b06025fd435e833f13064e7c2b080da86b75fd45be944c86035fd417ac2dd05e7001c09042dd96fa09fa15cc12108e90ace1c59666850b10bcbcf8e2284fb09f4564832b158909f619a832d172908360638285133a09f441241c3822a5c620e0c67703c612620cdca351572138455e41638d7a163c33f86550ca210340cd4161802a11ba0afc5a9220104c681c82d920d9044e2198a7e8217175c085855d0226057c3d8813107321644ab7809b0ace00549a6415f8262147408983990216164488c80b3277e4c64a71413182260e642ae855b041a28143e38aee8227175c085956f0aba2fac2a7902e82170e4c2c68de30e4901960328322810f021c02e8160810f2d2c08580db1a4e04c44678d7302c205ec6858aa30d12060c4f589ed010e03246a4408791f2209440b882d0f5a1b4c0fc95b501ce00a403781130566179c180808706b5044ead196cb02be0c02085c0db1a4e2a8c34481311a1635cc47c8825102e20b43d688cf02c205ec0fc89ed03060ae41d080c102c6044c08581c105ba568cb6581c32b6a039c03783008383058c089833511f2209c4608825102e20a440486d302f61dbc28986ff0c0e141c77581c127460bd428f96051101070615782b119d60f9c1274163866a23e44128817105220243dc81f90a3a058c75783f482c714744f589ed0ce210fcad182f30382057c0b181530dae084c03795ee887f0ac41fac3e719d50ae647c88271182209440b86d307660ae4b218d670a525c6c63842b98ede1bfc4d78c7082c3036c69381311a162f040b08ceb1696048419a810f07ce14720b0c30d169504c663880db03062a8c693876f0d122d2c19a83c3104a4eec09881c727d60924754882d0f8605845e08121021e14741d983931ae6092c6b386eb05720f9e1a08c2a85730abc0c180db1a4e1dbc5518689066a0f0c414881119d654bc15c41618146060c55180db1a4e1dbc3448b4b066a0f0c41293bb0262071c9f582490722535a098c0db1a4e04c41c189e718e23e4c5e041318306036c693876f15461a245a58335078620b442f882503f20ea44f589ed0d460ae409884f31a92189448f8e070192266c740846107ea15e4045802907ee53d444f883f0ef60584bcd42b98306036c693876f15461a241e1882d10be1a8c2798d49123e266c132ce810af213ba0f6ce9927f5051613288d481b70f9c06d8acd07ce0ee4598813903da036c0a28121021e060c1dc8b3105720d0c21f42b987b214741dc8b310572071c447845e857314741dc8b3108a61fe415c845f89ae0cb46734453818e0a9c184c7ad02a2039a15cc309054e189c3bb88d5042a5b1cbfc81cf079a0ae42f543098bb2241a15cc5d52ac9051609083b91662060c5e0810f028a14741968c2b19d6223c0e38e430c4e13340908bc107722cc408781450a3a30ac1968ceb111e071c06383af0d2e357c09887770ff2072c0ad815d1a16359c15c93a10bb2241cb2394a7294217dc6d1862e81b7036c25f8c2a828b0d0c61540db87ce036c0a2880d16e1051606d83e7024207b40c1830908a6071c0a298010c3a0ee4598810f07660df4603896d12d607c4283802688a70c2406d83e708a620345f0445382426004a63807d0e9a301a184c0db07ce0ee45988121101a114c61840db83da0f9c06d838b028b12fc5f040db8242036c25f8b7081b7122c1dc8b3106120dd40c1876d07722cc40ad810f11e2051428380db097e2ff206dc3b91662043c1ba832d025e0ac428e80db068644745c08c2886133364087832d0a3a0d0c60341ed87722cc41f381391546290422f8aa9024227cc0f683b3090e2a7c533838b0612122e19f8e0a890f0ee47a1445f94ce600452a43e7a59607fcacd8be083e7043c5e341ed87122902086c10d00b5060eb3493e12cde07b46948183178660044068d771ade0e2cb4b8d0c83db13f40f6845f1ae907b65a681ed09b235820f6c45f03da1bbc0c18db90cfa048470786e483db117c6ba81f3104a1dac5a683a907722a940c18bc303da27c44fa8d7709162df40908e0f06920e0c2438581072634340ad972d07ee029c054812b025a1dec41988ab07ce183437891688917060c260445f8306117c6bb84c1169a060c5e183410242383c6768383061a0ecc1c98d0c88bf1bbc6b78d770306076c5e141f38ed6060cb808bc283072d346b781832cd254e425f8822830734a419a96690ee22a946a580c903e601746bb83852b063b34270882d0a0e142c6ba882310be35a42ec848b08be060c7c68b831cee164c4ce899b014a01b42b945939a522a94ba895c10182017c2b9c45b083610741f98ed08a8b0d0c4c6437983f60de227ec335169913060908e0f0a39060e5a685d91efe35dc363866527f635bcac18385066a20b4b2f8ecd10be35a42838d4b154a2e0cb62952d083a460476883f3030512fe2ec83431c6d122e5a681f708be165c02e8d770a1635a4772868088bf33e419483431a52176402e8d772b7620b442f888d154a0e145fd959f1d9a35a428396c5170654b46a5841d2302032422f83f30b550c360ad833503de0e0c09782b1061a0efc394872b1036) (ReplayFast.packedGroup 6 0x2df41408749063e036c03e81210b2619542d4857702760a0c10987db0fae158c41d87ff09ba0fa4155897518162dd46118c3d2072038433340b58d822fecace869501e1019e00d8067067e3c22033c41300ce101c00d8b7d00a65b749658121016a154412c8278816b59a43bb96dd2596014c2a889e9088e0fbc13885f52cf607aa033c345003702d4033801b27ae538c08a810b0a3a0064ae281212c3a048c02e80f71b464d54202410b8672006e05a801b0eee4ebc0e895a52aca545205ac0530036106c0b783d880c75694364806304b216d2033c6c700375b7400d899900ce1ddc9d781cf03a20a7c73a858f07ba0f62033d3d700ce538c090831d0a3a13747e0407b95620a5442e406780ce01743d796dd003615cc73a829b053e09240ec81d103ba3a4c04793d72cd201ec05a82c7183102d619582a9149d019e2c7805d2dba006c4cc85e929c659ec32a93d7064e045428e84d309ba00642f78c328037006cb6e80a300ce1ddc9d781cf03a202d4482829304da042c0ca801d085602ca0cac067016a0a4c2d8978b0ba6172a085c207032a5e2a05ac0670eee4ebc0e881cf2dba3804ab8801b014609e439380b50032065405581c4816b39d42c780db0d02112c2278655031d019eb6e80a300ce241413c80b50182163c2d886b30382241400d83a303da159c0f185eb27ee075c18e8b0f0a3902d603389050b1e16c435981c10d72006cb6e80a3003215ac1d193ad03da18c4bc580b50c560aea033d6dd0146019c13c810b003215ac05c93ad038b16c4116978b09de1af2085d6dd0146019c13c810b01720712085d6dd0b62028c03382790216113c30c41c5adba16c4051801b00ce0794059827907460d7c10080b3038a02fc4b141e58a5a5b72033d6dd04b217a400d96dd04da0a44149825904ae16c4051855d0be61ebc4f793d700ce117ca714067803216dc0d0806711cd006eb6e80a3074207947fa8277120a2fac506932b179a1a4400c801b13a11af634b8dd28d3f35ecb9a8120845b0a64393822d0e9e0c4a34dd1eb0c6a47a2285d669078251d4416882b0f5a217c45c869b0a16297428a8a548d37309428a8c208a1751d4a7b94730f7e00a4621808b8116142c428979a8d1b15ac0904689966e0aa451743f1875e031c1f84687955a28a233fcfc729920f521ddc1190765057e148896880b32f9402c413b82760eec0af46719b0642fc1d9466b85a644da331d62b26e50dae213926e80ab01541b541c180aa0702030c05500c107b602a81ec8987015426142e780aa0b9a135c05504d5009602a80248cc3015436c465980aa1a32263c055098d13c602a84f0862b015418a42bb80aa0aea02cc05500b1194602a8ea28c6301544c7462f80aa4df230ec0550df5186602a89e2863f015418f461580aa2e9a309c05519d1141602a85048c1b015432c45fd80aa3e222fbc05518f117d602a8e4c8be701544ae45e980aa28121eec05507b90f7e02a83de87b701541ed45e780aa26120b4c05502d1176e02a89808bab01544bf45b580aa25ea2d4c0552d3d169602a96e48aeb01544ad456980aa253209ec0550279134602a857488eb19ac73343ab875615a218ccd33121a5a4c154818306320b44268835688c3309c23084748b271314203879f0c6a45da2c8c2112b820a8c08c874c8afb2ddc36382348a6300149b74039886e14e420a83b30b2214c48dc8fa123921abc2be803907d620d43c094f5081e472a298c3b30b22105429882e5258914c61d98531086d164621b841516fa4bac29891d08a73164484185390892423229cd0610b2610dc31a85790b22420c2d29027088e10cc84490850bc64e2c45588b1107e1e8c3c2908713620ecc80e85392bc510a604595e302f6178c4198837107e4e042148fed09d22d822d2c5a50896420a2d2d04f0b2610dc8308451211a4d9c3eb938108725c3c84245938826420c2c8ca7d209d163617283b28b170b641d94589800e282a28dc80f2995064628d81908b0337a4598832d19b9135626a844923a1135620a904f082610dc22590b7080e472c03a9196886f473c2c0926108664bbc26a8415211610dc9648b7d25ee26ec8e744d589aa438221bc4370b125b0221bc4370af6135622584d525d110de2c48451239e1124974858b211643847fd87db0f4610dc977808b118e49822c4d1cf082a160653e92e889ab29f48e743f983f64e949f2436d8b2e17aa16ac3af07f10b2e2fa82cb0a3a0bac16a91a886d71ad435d859709aa1d2c7808da30ae9067e2c4819e84b70db413c825b1bdd05ce095812d0f1105ae12a839102d61f3c1b581728ae70954a6a8b8486570ac419583772ae656ea2b4c15b0395128625083b28acf11dc2ed448d874612341d9455b95ba1d3cb7c85b5064d153e1c989cc8a3f048428e81c38386204a289c14b1e7e21c427344fd974a18e227cc8471b0a13745ad42bb98f20aea238c38d06d50f562bc93651ab901ce2f185a107aa15e4449805107aa20fc3bd847113fe5e6a005c0730016231a279c54b1b590e9e4f783a682ab168c0aa44ef802a274226cc0a31b291336a39954528c50196032832089970e1457844ad8996440425691dc8983031c15389bc8933431c873863521d1122e00a95c4890f3b8c8ed82c085470a8c6508a870546340223ac5692389118617282cd227d))))) (q (q (q (ReplayFast.packedGroup 6 0x49a08bc05d00ca0404383877305121a5408b4127aeba001208bc719082a04841d987190a4e5d74bff4101822e0df41c1805d026a2e4433b8679024e078c38c85070202050459c4101822e0e0c09a8d9f00ba19dc33c81270e32019426e8f99183210b408088c90bf227142d4861c82832cdc5138b0d125224b4592876d04b9045e09a805d0cee19e409381e30e0e1c6428380650422340c0aa81411592243c4888a1b15a22b0c0138116828313745d88f9914862e3419a842d02823f5a0aacad309ba2f3a0a0c249020104d633b8679024e1d3c38c806500ba0e8450c83431a060df409387190742559433b86790e9e28641a18065026a23240a089c52f765f220a0cadf09ba302a09ac1270e320e8433b86790e9e28641a183d8824f1c6438389c3024e1dcc1e541278cf21c1c3b982890d2a1c64032805d024e37041bb838303fa05045d041278e0e270c02e80650ee61d4433c8719024e07f41448695026a2eb20a0c4cf1f3104d6170827d06fa134c59241278cf21c1c3b982890b6a1a543a8871900ca19dc02e88bf020209242ff82612f72297c5608c491b6e29946848c5118ba317c063813502ba0ffc16a88771e59019633c805d0ee6036c032814103021c640c28155175642fc0fe8126830b060428380650ee6050406d89c30ea201742c082e11d9a147a0c0c0650ee6050406d87510b02036c032814100a21dcc391805d05121a544e1875106ea0484170851f159a1474418810f045620a45a388112e4608941c98afa82ab09940fe8dc0828319e433b805100ca1dcc0dd85070e460dd406d81e32b82060c0e386210e9e017433286ef1722021c3b6818102aa0f040a0855f148220b44128579018e56d43d693bb01ce1534145415586ea1434a3f8cb1202620b441285bf0af2217c9dd8a1902aa2a6ca70818b29b90556194947f104a4eec41687ad1052202465880c72b6a21e446a818502aa0be20c0c6770cf2060c04381bb0a0e036c0f181c700a201743778a91175e347c0c094731d0210741f981d7124906ee06d86770cf2078cae08183038e188402e86a30dde06ec5c8808728ea197c0c0966328de347ca398e810af2178ca7a94b50c1d06ee33b86790306078c0e380db00ba0dd40dd8a4112a2254c5d581f904ca1dbc5e0825d8f56150a0ddc37501b619dc33c81e30306071c02e8383139642fc4e78a910376021a0fec75105123a7c12e85b483771eac50140658dc2036c02e806504ca42fa032c05d0e12320406d805d00ca205c41286e10e12070c0dd831d28f1019638480db00ba0ce4370870900ba01940ddc1210ce1019602e81212e8e19e42ba86df0dc21c2436687470ee61dc4132806506520efc416888d03fa0d2c0dd8b4883fb01742ea8acc80cb04841d982251ada07f4032822b972e2c72112cb27021e2e7a032c2af059e0c84032822504561e8219ccd27178204840dd8b4a84cb0ddc1c18b9e83fb0dfcaa18bbe822f01743b881fd0ee61a8c26784dd06720f04a3a882d1056145c3d6885f1172286c567869505122b4c5658621022e577413293e486730ddc1c18ac6865f007c63343278c2a120204fd7c3013d09ee5be827a85cf0144173431f80a22d62131c01d04c50c060d590a0826f04dc123407191fe126a008c07100210b461d280b2858f0e043264031806214ca15dc4b108d10a7e1688a2a84d314dc555425f80ba1a4c33e8269243215c462c407b84f201ec12d422d81b6316a0c4d0b1234646649b6919a80a3028c0c4805084171414297418984161ac2028c0a3089a112411680511a7a30fc13980fd11da2df4b6e81bf1a2501461168449014611445be86030306097cb6e8cf9053e16fc20684190c7222f444680510416316c5608d0918e213f40c493e280a3431c86190cd219240842c3815100a2115c0178e5c853f2ddc63a425f84be082c2248b7d13463c3212fc0a32dba1d745be81bf2b4a19648fb422d814601748fb8b7d089a028c228805d0416023c224822d030616543018b7f183a0dd412f8e6307c2071c0a08c9484bf028c5be844d16fe01742ca861f1f1a082c6078449045a50cc7868d79065d08b602e8c0f2e7234f461f827302061d741ef8e18844f0054091420791fa0cd4b4c41ed89aa47220f5cff509dd077634a85a4820f088416184d112d2057c0ec81dd020e121437389b883cb29f48b341d78d2a120c2ea81d71e52140c23e4033a34e43349459589006629f43e987db0faa49c43be87990f02101c20a9279076241a20e8c9d714fa1a6a0e2d6410036296c2708aec8383138411a41958ebe11d20b7cb8d021713740e3401b80362934576964101e3137406d401b80363c2205ac6530dd21342033cb7d13dd006e033801b2dba0cfc05a8163060203c43a4862b021610fc00c893d044e17a2085c10b2dba4b2c0b7817980324d320b7d6dd003602d418092cb0732058c03380db0a5e3212085c0f10c5602d42f4801b067e5b74a638ee302c60d941ec40f1adba1ddc00d833f016a058c35b84bd06020f14a6392cb0b9a174c2f381791332183400d80b52dba019c0b192cb024210fa05ac01b067e1ddcb6e94c72596014c033841b112e266405a86b507b203c4144874b0536410c55786ed04da2e0c12f899e81e30f6400d877700a6019c20d833f112e02d435a96dd133259a4a6392cb0772) (ReplayFast.packedGroup 6 0x4aca04fc825102e20b43d688791fa602c48094089824a3ada026c76d1f6e222c45c9349110a205c9dd889102ba14340fd83af0c4e031c1f88eb727d605dc26095512cc601342d18089015215e409380b08133029453e818880e3383c37281e11a8a365a020c04113e500362a58a16800b048402e867d000a4b2c1ad400580e20684002809f00ba19f40038b7d0652003413c8147243a14d45f086eb06821f9a038c05d0cfa00145be809f000e0ca413f822d243a370c283853514124dbc99d97c50281001603880c5000a2df402e867d0d6a001c062827f013e06ec35d86a32c3a058cae395bf136203f432a81030132116c3ad84fb02ce0dbc1b8852511ea4ed44da41679af6017462c825f218a14e421b919724b2497c1f68fc68133195476c400596fa017433e86b5000e09fc04f937b098a13243f38407039e026462c8004818b06840cb81ad013e017433e800702c62df4194800d04f24f840a393f70d02165c69e95c72b7e03f439686eb058a16ac1a083f317be292c4d08bdc80e3027c02e867d0d46368c003816316fa58940388053018a06b40cb81a11a7a00342cb818f080e09e43ef85ae818b09fc5044071813e017433e83410fce01c40d681a3013206b4b12805d173a111c0024099813e001c00697f680e3017433e83412c4a027c35a86bb2c3a058c69e8597008e5a04340816901ee105404c80c5034201c412140c5a4be123c92e409986ea02645ce409f80ba19f435a801b00325f94ae28937013e208c062826909a61a22062c4dd099e0a7a04fc183010e350c26b845d153d02765be827f0d85003602e867d0d7635ec1248b7d001a06b413f825f013e1f9c04e836904ce1d4204fc00d035a09246bd8b7d04fe097c04c869302c62df47c081bb02f6027c06290b12332353c8ce40c594fa431c29092668133165c2328554801b017433e8da3001a165c02383170d02201414a949a801b017433e8b7d0d6a1aec3518da31af605ec0b18329001a01b401f95c70f1e00f42fe88211a7a031427c8d9f13b224d49e39201031100366d8816d036e58746bd841b1b622e4c5c182270132003433a412385e207f202cc27f024601643618c6f0032059a091c27f00ba048c10596dd07f60834a04929502ce297c62c80fb0032083e06984c2841b09fc09186c30415048e02e827f024629bc3619408824709fc0dd82ef041a048c8d3420d80ba31dc0bd82ed05ae42c4b3f8047233222cc257919d086a4682105c2ef0376059437b812383ae03ec09180471b1d07f68d38b45082627848d38b7d1da6112c019928883e3101c93c41e38f7a0eec10841d785ae4c0c0eac2d3082106ee213926f0376105483341bb86d606ec8d28217250e2f5c20392768377104c1b541af867a0f14a0f82c30eb20aca0c7c5e70a0210ec28240618a0e17c40b68060831700947274185a20614220c0c0f3000105ce221820a82cb46948cb86f7234d026eb3f809a822f009408b41419f1a0f6a000c11308320504089924925aa014496b8635237622bc96a840f259a1684b1c81d5113e22a445288a30a3a1df43ee88b52702562444190db00020ff425b84b925a2327cb1292d325b2129437a860905910556178851c82831054089ca7520f241fc8268a7520f2044c2259024822729d483c811320f62f6c223907c826b0094363412788460fdcaad81730fc9049602780b18bca0224014807711761e443ca935f112602c415a8252822f01440318f290bb64bc2083c3912f8504061a0821d1aa25aa2032c0250ee6595a031c05d004a01945be806306821a62032c063004a0144122406380ba006c012805982420bba012c7730202009402880590bb61c8a02cc02502c61acc33b867900ba003c14e81e300b201942e7806280cb17640124059804a058c7008df4804b00940808059020e0164080805103e255942e78343003609d402c834300360094ab285cf00ca01743b986a30e1213c41178125206243e48969111005a13b2083d3fb2ee2344a031c47b0ab6147202cc5cf0202019402880630e12016400d857b089609ca02cc67900c615d43708709004a01442e7810100ca017412182210b220164225859c80c7009402881010ee61c8c0838063022e091c1218d110682270c29e97490906112c10782791411045e031810100a21dcc391800f13820d1427a83d880c7040401280510ee61c8c33c831509e2091c0318d12820f173c012810100ca09cc00d824709e20162012c025020e1064ad241078202009433b867903c6019402e8121007a105402cd0f104e500f61a18052804b014408086770cf21dcc083803d13861c2408b840b00b208dc0124117820e00f44e1805d0242040403285d523a6063a083c7730bb606ba01ec0530202014433b86791432539434b8f7f27f601743b98117007a0afc1208ef7098603740908393020d045e08080510cee19e42ac8773082a116ca1b82790349040608087150e32019433b867900ba045c31081e3024e1064ad28121076604d40928329068627ccb618e89063a360c3b7820c824f1c1c38a87190ee6049c37e84470a81049e33b81170e2a1c642fc8127026a113c13d413582021c6402e812129460eca093d5a5066e09dcb6e41178e0e1dcc14489c308ee1a5408b8127088e0592093c7070ee60a2434a81010e32019400d8527088e)) (q (ReplayFast.packedGroup 6 0x31c07280a52fc503ae08380eb022a042c58640eb825e03ac09c838b15e504be085811481d7045413d8649101a04540978153020e2c340838c49014a1bcc0754153822a19240288107053e09fc624412f822a041c0978cb500c61922097c27b101a192408ac115038e041c659827b101a2c4c26f812e822b041c659813907163132083c107022a09f4097c64919a104561508107852a054c0e38107022a14541c28fca822b04bc03181fb020f2c4c0e3829502a604bc031827b066a045426981711052209c40488c119a6313466283850ce60ecc17b958502420abc6668107051205bc1588c9882a709ac53c412f825e062c53c412f83160acc15181c7025e31343398391051209ec14a876f06ea0aa4bb2882910122c4c19a811509a63abc662816f193104be0c5827b025e32641a08b13066a147a097c18b05660a8c0e383750d462e344d389ab052a1dbc1549765105622e441687c3105220443dc81f9162604440c881e7066204bc0a980a70152055c037801104321e244548cb10fca0892159c05104f6009462682e32ade153c64c8b13171a0c3414442a399a6062e0e3837504f61764028829504d63f2c283851509ba062c58c426b838e1374032420b841609aa14ac295162907ee0858b1882df0d047054139851204e40b78af3163207ec150c649162507ee9658b132d2e2b0a0b7cb1315e605a43244139827205bc669813902de07ec144827b00a2334462685c30732326402e827705622e34124833306fa566477f41fb84f6334cc008c4c82df192413d83430bb204d413d84bf0272135c66541398dde09ec09c81ff02de3134ab8959b054105be0ff827b2b36192209cc13903f605ba150c27b067a3e3a0fdc289052a1d840fd42958216333a144c28919560a54653428985120a846564289851201745c3428984f60a24c008c46851332846548a730512329a150cca705423284151838528ea14540e342a1994e2c2c13d84d7097e329214fc80d04f50a764c1939f018507eebf681c683ef07ec0fb8064852b136c0e3428980c60dd492681c684fb137c0e3427b97e6071c26e8ada84d71894429409b8bb2014c2ec801b0136417c2ec801b0136278401285d3082609acb3d868116621954481426b8bb2006c04d89e1004a174c20983b92cf61a047ff86551206114a04dc5d92dba005400d809b0bb25b742e6805104d62adc59181210182089c13f85111bda1a7a135c5d92dba0144346425184a209aa139c5f70c5d09be031877307262172134caf707022c1a0cfc19f0425099e98e8bd726250996166906c84c30484003957084bf019458d82a9164100d641e87a5006a10a2129ca5f037509164a48242845f082cb32407180e2060a045caef069a022c37782350cda39f4117408b80a608ac3b2871b00a25b74577817b27ae01941e181bb105a223442f80c1069a044c8618029048a2da45a18b6528e6022c2a14245a7ae1bbc577834d0cda08be33e9256845b0eb4347835281d703045c440d981b20fdc0a180eb08cd08ae5fc8ae0844b086431d857913ca37cc2e342198e6e188c10c4217adce2be208cc11903c107369cd833b2359037633686691af903162c48a0b296e5022061cd310a8e1282049d6dd01260e341c780c3018a03743bb9325098e524c0e68373188a5cf44c441cd9b9609bc16840dd81260e341c78100818b024c1c6838f06860402049c0930a8a037400380c50d8619f417740dda812024e0e680dd2a3e4dc404983cf06e103760e68a0d039a0f2cbfa873d01b90736061833d264a1b0c177973d00ad037606180dd0d860cf4b9e932500ad037606280dd018a0f240e683711eba378206ec0d318c2037413740c5871e0312080c67d07ad019610b8a2f145228c4513876f020201945168a1b1f6e221c9db8350842f287c5178065145a28a410b8a350da228c43b08101143605745e287f0842f05a41124065943e28bc0328a35042e08ac0808a1b144e2884295422b80ca28d40808a1b13e604841c4969707660e2c5124065945e014436f80652c31085e5148217146a1b7c0288065044b28cc26d8a2e842f28bc0808a1b042e14ac1128a26842f089410b8a26844b040450d94c72d2e289210bc10114360ee40ed93d7152e5b8c1034101945e58c402e8a350456289c1c28217044a4f5c2ec8101040e3b3428a8a28844b08ac02e8a35144e0e141128a28842f017451a822b042e28a2115ca1f259658c210bca21042e289c112ca2f0a2a51d210bc385144d083647184470ac1082e06486250ede0aa40fc83a9105a209441587ad10be22e49f284632b1e01bc2d086070c0a54642e386cf113e0a843be868b07f906de064876d133a1abc49041a3854e189c3fc88bd11aa18f410a85bf0481065e031816907362b020c0c025060905b6092811282d30e64031416782320d9a0a0c627054e1464b31412793c21b1c0928051024e345c0a08283029a0d5cafa41418306049c20a84ac824f0d8c092c06d000204949a2806d0002049c092840f083246f48e185a106c218d48ca4127824a01b40008051268a4712092c06d0302000424895c7237e01b453e80008207040c66d8b9919ee5a5c6784103865a2b4c5b58b632d2e2caa07ec635001b003462940df9d1e459a04ac5fb1d8d024604a80b901223662062c7750dc2037a058d1e305b6) (q (ReplayFast.packedGroup 6 0x41729122812718a494c408ba54e43446ce920681131abc8b3407380da000416f82cd252d01be1fa934513f5009e16f858c8023004417588ee802319ac1d940038006009c008808a80075b74001808b16ea4b2c2b7405ba98e03aa014c1ff281e024c5e440038112000c0148c1106fa022400180291822056cb348c3d0eda05ec0138271021e23c2014c089000629745f49669187a1db44bc897d02f6009cb58808b298e0e2c08580ea8007009c0018a5509ba295a001c08b004e000c5f1801189c203c411a4003804e022c0448003003608d427081c5298e006c11a8c0b1d1a056c1c081951855000eb34876102f6009cb58805101160224014807301d60324008809f186e3e2cb3496b112ea1b4400180c70c4e0ebc4b8876116be029c054806f00b61eec45b88d3031a18f4aa893f9275605242cf86050d4a190ca8c405b818e189c1d793bb10ea0fdc9f584f7025617b402d4003818e189c1d787610702000c07387a70f524eec40b840107ee2304146812d01c9027e06389752d6259a404f8c0b1d1a0e04001806f8f82044461540038702031c31383af0ec201bc06c87f9103e2364001828d01cb4eac09940d98f86072c0a18a10813f59a40bd838b2c92027c3fc87c318563e2c31f4011818e25c44ba80272d62022cb34815d02ae05640ad8c3718160e2cb24809f0ff24eec3d688b701ca039caa880a902fe01bc008877b107a1f4c89c958903d903260bd827080e7009c04580512d6200a40bd80891846032413894c718160e040ad96b100e608d408784252a4617145ff4073a98e302cb58810f058d00a6b348f630a325a5c442888b10ae21d49a4810701d6531c0dd89650c0e3014ab18dcf099a3a049f28029014e01cc2d0889f01b1041e7b1888b11724d2444293bb0ec2189c0a08177018e4facaa8828d0af2168caca87eb0f02036627085c68117009c044808b1e1203642918f090112009c04580d9187a08ac5ba8f71105a1f0c1c38be31f7a043c1258c37020e04842464107904a4eec414880914ae59a404f86eb055e0bdc339808681b308ac19a822b03ea59a464e882d111a041cafc408b8112036400d808b0f5d036604480d92772036404493b501b20224013811509ba483a08ac22b004e03641ba80512cd2022408a822b03ea1d1413b80eb0492027c0638fd706121fe208ac38514b903660bd80d90112009c2d386a32cd208ac0fa947d105622e408a8c3d14ae25d44b8820b18450456b3481f50ede13742858a5507f2308206cd2e5004d027e124825527d603aa044c0270112017406c834d013d036611583352cd25ac400d806301b232741ba882d0f86045426e8b70822b1dcc028818109ba155c61440d98ee601440c0822b16ea30dc2358086813f009c044822b066a05b40a5808900ba009c115833504750226044802717c605a42914089804e02241cc96da8113009c03181c0804f2bac013823509b62b92013c089004e4b2c56c40278112009c56c94c702d2158a044c22b01120dd404f80630995027e044822b0996022456c822b070655bc5fb4089a7ae08ac57594750a0e022408b85a681132bac9eb822b28ea5c1c578404d818e1dbc2af97650d5e15e42e08fd7054a51ec027809e804f029456c8027014a03ac9f08065054e1dd40288b01122e246c0448b05032e06040268afe811301949f08b011236245c044805d1582145c57d4027814a03ac03293e1004e2c04583891712362c1409480898c4e0a9cbf380891d39009e07580a5068612fc01383750d464f840328afd16022c1c48b891b03ee0364560838d15ee1b4c08a81298a2a2bea08ac76d0c4e0a9cbf384c128c6346c3038885111a4eec116814481b31db415380c7075e14647b18115098203641bc40278eee02949f080eb00ca0a9c06383af079a37640f48ac116022c1c48b891b0eda146401393e3022a13041bc826901b322140ad80a9014e036447841158c4e031cbf384c11d3a518c3028029110a4eec75b828b009e5004ab08076821b066c5238a3b193628f2085c27104b9041e13894628113031c31394632cc6130444285790b824eec40b808927d50296052810702d2169a083c0a5020e0e2c1014107814a03acb34806515d62454489853f04523c540138562814b03ac0838115014a35fc0758107022a014403282a703760ee41ba838b072e042c094810d15ae2b2c56386070da604bc28a8b30825f0a9c31380c71d3a598c26097590a3631f2086c76d021a2cbc0ad81671661043603282a70c4e031c3028f630a325a5c44288871d3a1304491892727764edc05380a9021904a60858065054e189c06383af16ce2b4459487610da6056c0978eb7042a04e440f881907560e740948685060e2c7c19e832482730d64ad18b1f055e0cf4be3412f82b61b4c3fc87f50fee0eac40c83e502520d64ad18685163e0abc19e83228217127403240a580ca0304097838b093a029403282a7018e0ee407287a7089e112c9dd942f1d6e085469d833d06863b7c0859428825f03040528065054e0144406827704924fac3fc87ad02ee2d9c5b28ad10cda0e2433e9262822b041c5b18b6b0ec607dc1dc8115101a4b2c1c58ad316565fb4598411587720452083c3b902d2041c08acb6316d2042e26d8b30820f01441cc8277049203ac03293eb0ff21eb4153888903d2) (ReplayFast.packedGroup 6 0x1e43f3973d004e02ba03cca0d1f5e2f3407d81eb00320fec1074073853a021a01bd13326dd004e001807316fa003c00080790026090c0b1808901f60c3c1f38059006d0226000824302c60a7417794eb0111004e4ac8311169e018c06180fb2cfe004c3314063aad2018cb3d4089867a152203cc07316fa003c03c80fb000a022411c808b07ce0162045d34516fa00143c980010a724dbc9068c8307ce437a044c0730002090c50a841a80f301cc007807902c6021e9a28b6c80f3000409d807316fa003c1218f81142a084c3ea93450f0201e4175912322c245a4ba5916680f310dc9b792eb2e964b8a039c00300e6003c000805d2812091c028956d14be253c7d740738006003c000824700e65fd461a858f050901ce0078121004e04fc039403794fa4962007c205001e01e43f3953f273e0d740438089065200dc02e81a9035a11c40b5893b06924f841878afb1316299c6348c5b18ee1a8c117931e8113021c00780792a7e0d749cf87e700a200dc0bd81a9035a11c40b5893b2eb616040664087801e01e4a9f835d273e1f9c1ba80eb01120ca401b805d035a11c41c8893b2b82316c1a493e118ee299cb308303010d022600780792e4a1a0c3f38001011625140d08088811707142be809b01d9022600780790d0615940008a8f047d01e6001800f00a2000401b805d035201e4447821d047e53ac00282311e660edc30b8d8e80f30004007803703523d940d6805d02f6014403c8005067a1e4c10987d9116a08c41298a5f1e6630fc4e9934517ea037490d82fd218d01e600780370342000406b8051047e3b5418d807901120f441c68e0b18fd02260008247001e06b40d4805d02f601440448f330136297c6328c3f019901e627789330ad500de090800f800600dc03c8163001e00041218c8b0cfa058c00082431cb600744ac865703be270a03cc0370cae003c0008079000501ce00080731442448c17292488113003c32b800100f30364123403b800200e61238002806f29f401b8ff10d8600dc5be879300723a543eb93810fb222d401d80c104da000c044844f07720d0c6428b3114f601e2044c0b900024e341368ff116fa113c642879300723a543eb93810fb222d43ed87b5000204ecae08d4704c645bc03c80e905e2052c08d930f24624c2428c8f7280f31b948b4911b22ca03747b94073a7b6044c0a69038807729f401b8b7d0f2600e47f8807300f200ec11c801b092901e66418d6b01c24f52039c03716fa1e4c01c8ff11d2a1f6c3cc80df00e625644718183093218d49e8807880e7000412180028077485417891148073000481c82f1212500de53e836302aa5f42000c001006e00ec01c8005011210540394089807600e4ae38005006e0004036816d05be0b340494039807600e401b800105e64caa01dc415000200dc53e8010807300dc000806d007200ec00295c702da0b7c1668415253218a494b403b806e0004165809d00ad00e601b80012656075c5be81b504fe016421b81d303560b6c94f403790aa10540008027011201b40b68163006e10dc17581e4806f022c000802700da05b40288089006e00e431a809100764d9c9a287d50f0217241ea86a303c10246045808900a20004013806d02da00dc01c81d30c6a59a426c8105046e058c7c0911522c64fd444f877d0f16103c8b0403980a229f48b4403782c63e04000806d006e0bacb4e87db0faa20ec3c080390c6a59a49fa8237241a12ac259408b94fa000489182eb24b1022642a80010a8e10545b694fb268900fe2d9802513f900f61788d9080031054044803f0002001401e93452d2a100a01ec051007a02240008091000a06d43c98bd9012a3f0c0459211013e0b6c875930d1ff618d49c7409f88221aa49534095a17a06aa045c08b05b643ac9868d9d242902460028fce800329f401e806d02da0b3404495c70122014495480011ce248942f2809508324a9a04ac6af0c6a0252000c03d00da05b416680892b8e024402884190001024691c8629247d022601e8051011202440378163014e29f46d586e3013e074c31a88a9114609b43ee9381110610c4ad840a780a2022401e806f02c63e04048817504261f543c08a7d013f3e046d586e30c6a59a49fa82372135024601e9358811300f453e80a6807b215453e809f007a0224064800f0cfa000c01e809f0112032432b81af012246040828bd902c601443518bb70d761ad48ed8ec312c239ac3aa839101ca039c707911b222a008c8b340e792c2058c32b800f00a2113c21c818513ad03968b4930b242600dc27640c980a203940da80c881cb4f84b3480b901ca4602044c06d02da0d8c00786570112036604d946081130144036816d05ca45a42c2803d013e02248b3863503a6172413688a30976446a01ec09f01ce036400780510cfa2edc01e86bb0d6a3b0c4b08a830ea9036602881b5019203649f040e7813e0144036816d05ca0d8c8b490a9001e195c2c28ffb0faa1e04073946122ce022471940e78d46026c7199166813f215453e8051037616140d982130fb620ec054809f02c649b400787d50f02103c932941329e9027e53e809e81cb0414471818281b32a0c9df88e303064d14064c0df0c6a45a417881aa815306cc7f88d6307d500060368001059a4aa486892a70d5e18d430040a780da1fa4000409f80da)))) (q (q (ReplayFast.packedGroup 6 0xcc01480308067003c34e40318012104c00880050d86004a014c413002200144d880470002090c03196950012104c0098b7d0002003c1de802917f63ca468897c1088216b453b86f52ff500a6209801300520b6c98b848f2b8100a60098001001e192c20890d50a7626ec9ae80b08027003c4a3401188962df400484130052003c4a18013002100a600791828027104c01d800f137610cc8b84011801e40aa004c00900222df40078055000a075c361826104fd00460048b7d0022004c0028029077215fc2df800f00023d9402c888308361f5c70287ff05021ff415586351b0e038439040138026004600480010b7e37fc70b824300620044014c261018900461e280470c3623fcb4a89b1000a2df400886c3063e0e2c13c816101560d1a008c00f000235040468029250a220c50382db0fa612dc9408863002100c600483c70b7e000470b803d27da112c0048597007e16fc0008e1704862df499088830fa61f6c43180310d861224bf1867a8063003c0008a07096e00cc018905c80670b64894912b0023123cae4400996fa003c0048033002200146954011801e000402b97eb002200dc09d808126ce01e43ea86350f02010a019c44b00650156040805500f10206169858a80f3003c94f82eb227d015601b8fc70faa1e040078057005a5fac31a80438b924e4c33f403380122df400782dd006600140eb802703a64a7c16d92f88067002400085bf05ba2df400780572fd6297c0e983fb030e01545354009800216fc121800f001200cc002807914b2162405c80431ce2001c2df8b7d000a16642bf800f005a3f1c3e987db0faa1df43cc883b0f023d7c1d88ec50d9616ec202806b0872080409e80f901020c9c422839f074501e6019800500120164361803316fa16fc004800500b20064000841b0486018caf58d1108e605e40494059801e3f3a019c00900272df403c80010276220c3ea87810fb620ec0078f5f205a022c6d5400980260bcc00989b1008e001400085bf048615fc5be800f00b20b6c01990691f22479c1809099001218d40e980f50fa61f5c3ea827900c6200c9c087812716425cb00834f056e0becaf59639088900ce02c82db002600142bf8bd700661b0c0f840338026016416d89b1008e001400085bf04862df40318033012200042df82430afe2df413395eb1a22024e9bd969281233f1c3ea87810fae4e042bf86352d42406a019c57f0065016600989b1000a2df404880290d862df400980050122011c00085bf0486018c02c4091801e1044000808d1f22125c83a406396fa09e414883550a220804236405996fa004c00289b1246600a67e387d9116a003c20885bf0376191c91f85b9092635f42a940138896004c0a3803d0b2e00042df824316fa4c8444187db0faa1e040148221016a016416c8095048a270c5354059a7c22df4007800100c6016431a905c80c72df4031809102961a82031c00f088e00c2014c013007a2df40008a5f00520b6404e90308053003c000809320b9004e225803d000216fc1218b7d04f2004c15e822105260c5c1a4401380024c8444187d50f021f5c9c087d31006092401e803f0b7e090c2bf8b7d00260b6404e80592062018c31a938b0c9e03d481e9601069e0adc17d95eb2c7200a204ec0012642220c3ea8781012a101c2bf8bd716fa022c8b640958b7e2df400084070ea5004e07583af00024c8444187d727021f6c3d185bf04860854007809300b241748118ec7002657442ef85e1051e1ab435383e28127000499088830faa1e042df800f01264fb43518d110616172491d8635255d024e000932111061f543c087db001e00c4048814b14410246007913f011718d4279901a8063430488e92410296129c018403d8afe2df40078001007a1b5446582090dca10f474a407994fa01e2044c00f14fa0732043c2cd05b2147203cc00f000204c2031c00f000240fc16c907080b3003c00090448077003c00081bc806f003c000853905d60b4c8194029801e000481d82d920dd009e00782ed03a9003e001800f007600dc013800f082600041238dff00b20b7436182ef088e011c07d953f0052047202cc027001e104c00082471bfe385c12183c7078a0a5c1c7838b071a040201dc59706da018a013c003004e00de225800e804f009c0078037001e104c000824716fa009c13f93e100b210dc23282ef0c6a5f32013c00f00760db42258026807711940074027801e104c000824704860c445be9321033e1f4c9af8079028e009c1a786c3007501e600784130002091c121895906ea0c445be832904b609e4541825905223684160855d0cb603fc264933701aa3e540ce856117024fc439c81a71d9900ee0dd8123222e565485240378b2e018a013c35d19e5004e06380cb0159003e001800f0026009c5be803702c6000415e8ec30e3a4e7c00286c31f02000409d82130fb620ec01d82eb225a40c47af91228077127c9b74037800600ec0138b7d0026003c11c807901f6021c2c4805901124e7c2b680370032143a044c00f004e2df403c80870682544a043c0fb07ce26a203cc793000204ec2a38b6d042614e41d987db10763cfa01dc03b000501ce31a96688077009c5be8013001e000415e8243273e087c03981eb2a7e1624069805913a2006429840278006003c01d80510026000411f821f043a) (q (ReplayFast.packedGroup 6 0x20bc00b8031004a368c00e801b06822f643658009009223d40698033076a2e0c5c94031803a002c051813d0306046c18e80c1001604f400e80a30306046c18e805d01be005c5fd80e51a1e166400d8341065220bc4d480fd12be121c1618d9f0aca351c15480611d990076051800b002e1a8c7c08085036600740128da30116030c00f94d10085007e04584ab17b21b2c03c8b93096e144a00ec08b010a028c0dd81fd05de082400e844f04da000447d8054803b022c9bf883310c612d405181bb105e011c4af802701de11e42748db1014200d4018400b802e002c03186c70b2e5a0409a8da30156007400a801f0d0218dc1ca823280c7002c00b8121000e01ac0a9801b0146105400a827f00c6090a035c00b000a26c400a967f044e03a420a8407004e030c046803d00b21914249811e8017005c005806b072a006a035c01700161b1c2cb8135014659ec022c07300574d6c042400b814604cc20a80170006090c00580250b2e1a040158075018201142a880b90cba01aa03ac0170d7600942cb86810e96000c051815302ad002e22580170006090c015959d06820ca4051827900ea2564137972502262a0c2438da1041a06e404f80a7013a27542ae81831a86063c0ce800b1fb218d4143407598c61b5446580f500ea101c627402b80f2030c042802b029603aa036c0dd0281005e04a81230222028c0dd809502460ca4055821515de091c061806d0d5e2a5c00b80c70c4e18cc0d19149082a103c3d68b3b011602640714123812a0ca4055811595de00b467140ab8482000a04ac095014601ca04ac34d069202ac051811502420054002967f1af6054c2b580070ad209fc03180952b1a194208ac34d069202ac051811500ba19f40988123005a017cb0b83188267112c13f4115863a046ca9c40fd82ea318c4fd80fd0da902ae055806e821f3afc336973b0cde07ca055c34d06920454051808b1f0202ac090805d000e043a055c085015619f402e81c31c1e27cc6c18ebf09c2237c26d8b3f057606da08ac0a30376045402e8349069a04840618579015600fc6bc411586920d34225810f814606ec33e8a69015635fcb4a80152b8a00049bd84f88203103c01e40ab81860bec0e4861100b2090c3548957113e229c9a9883b043602a4205824c80e7049403780890156091c03940298052015a009c4ab094e004a014c0910052102405a40d98266036408a81db021d03ae203803d2be658a402c8791000a00fc1b6886302020412031c06301d5055e12280ea814b0a04052415584a203aa000c00128bd054e140923280830a04020414d800226420a4c28103c5051e000816480cf019c0754145850207120a1c001031105060af80ea827f0a04878405f80be03aa09ec001095904e61d380ea826727bc075413185021522097d5d701d504b614082be82570a04239412986f603aa05ec0010179048e53580ea823b1774075411b80020a0a08bc62d01d50456140821082270a0412d411185022b52087c2810881042e47580ea820f3be4075410580020bfa080c001177903fe0008c3881f700048da40f9a08603aa034c00100d103d6000894a81e300048f240e7933203aa072cb8501d5037e14095c081bb0a0451040d98502331a06bc88f01d50356000881c81a725bc07540cd800250b2065c8e901d5032614c80ea818b0a6c07540c38002468a05ac001220102c600090f4815f00048d940ad800246ea055c0012385029e10f80ea813f0884075409d852203aa04ac25901d5024e12b80ea81230004886408b80024662044c0012389021e000918e810b000487c40818002465a03cc001209101be000919480b300048d34057800243da02ac0012319011e00090b0808700048c4403d8002466a01dc001221500de00091f280670954075403180024672016c21d01d500a60009104804f00048cf40138002475a008c00123e1003e000910880172aec000c0010005002614094428003000400482470826002c53e800f05a631ca007c00f252e0b7c947400b800200241238413011206fc008800b1ce229f40058413001e0004013801304ca044a013c00f25ae0b349544013882600b42c282130fa620fc00982cd2456113c21c92d3259e579427484eb2b7e4b42009c02d0b0a084c3ed87990826003c9478f85081a4a8a005c413004e0b3453e80011eca003c009906d25524344ac4800b0fb5009e0008a8880171e8c3cc928f21a20544070800a8027003c91c82cd249100460008009048e104c53e8087001e1edc9474009801e002400880130826058c6954013801e236c21b8005004d00465be8011002600140188037005200ca01bc00f0002107c9a28f53010900a65be8011002600143c9802d04261f6c41d88cd0062004c002801100122df4014844f001e3c4c3c99205006e00b410987d727021f4c9af8e71087221a430585bd054e1bd497e88c5246100ce53e800f21ad00c60098011000a016400c800f000200c420f93452b8a0212018c01116fa004c0028059001200c43c9800f14fa00cc070803791ca10347624033801e43ca018ca7d0053003c95382db2619004e008800f002600240078a7d0dc5004e0b1806e8023112c00484130022001400980470002090c5be80291bfe0f1430d88ff0d860c7c1c5827901560d1c237402996fa00242098011000a) (ReplayFast.packedGroup 5 0xcf411c85d70026007406580c9018a042c0ec832f14f600a2008c00902c6001c1e383c507320e5c1c580a300160cf403d80110026232c07080f48017058c1cc83970571001e00481b500160bd4004800b02c6104c0518017000e06b42b584e5002a1a8c2ec801b029e06ec0458059187e17a400086411185005605180090826001c00a80cf069208e42eb82310256045c0738272802f0484005c0090826028c0b1800b0f26175c2ec8239027a005c1a480df01ce450c18c40178276021403c80a9008620f4027814b2c65002e194834d003600240b184130b7e04f404280790296064a004c009002e55c40058009002e0e5c051800704fd005e090800b8012002cab8800b0012005c0118053004a1ddcab293fb0259009600580170012380433e81268047002c00b8127024a0024051805b1c02014c06b8ec3008a1184081811b0c6a0b3c05740178072002e00482290012028c0058017028a0d0ca9c8041023500760a28343067a0e2c1cc80110cfa0a9c0384017801600240018343014a29ec0424011821a35c408c819a8017002c00480a300060d0c00880170cfa1dd49f381cf003a2f6407c8a070e9e240200ec00900b6000c19e80171d86028c0058343002235fc068867d003a03ec7c088db077204ec1f4883d10020ab4227811b0c6a29ec05e8d42803b11542cb85750fc5005e00480a30016000c1a180111afe09dc19e805b1306041c17482c30aca1574173817300e22e04284844b03a100461cc867d00e2046c08780370c6a0042005c00900b6002c19e83430027021413a83990cfa043c0fe400b801201f40424009802e002400986c7026a368c055800b0d960054b3f822701ee093cb5381212b8a042405180730ad6160404e80cd033203c2009c0090016005c0028bfb091604840038015014620bc4d496950cc236c2007c0c3011627648ff809929a25ecc0214009801e054c0048017001e006c12395a500fe028c03980ab005a04741038ce1081e0aa40ee8d9e801f002400580170d46028c006cf810186021404581b30006091c25584b3106a1e04a7a81008013005c00e800b0d46028c7c08031004a002400780c1063a02d4048803b023602c40c1800d00464cf402b826d0291003e0048017006200946d186b5003a002c0518bd90d9602fc05c80c11726113c8b7831d0bfa11fc007811b0105002600b8031003a006c00580090486006c03f89a9105e00941a080a3081e00cc1c88035027e03fc03f809300be0774bae8529002603c425180b4806b023c1248d4301be351c04984d703ba339c6918d650656341a019c0250652019c60080d901be077420b40098016))) (q (ReplayFast.packedGroup 4 0x26c22c800a802300440058007190d004600380090016104c50680b307164efc0348e848017002420c800b002228046bf40118146002c13b8009000e28342c78003047e00440a6808080230b2c034865700d9002e0088009000e026c00581110006045411f400b8016004400c861b000e002420980a302da02240568583119a20dc9c080130ba2175c09b81a904da4e5c04386131261004e78480118012001c04d8413014600442c795df27da10bc0dd8079011634f42c184571066218c206810480230024003841300de01e40458059005e1aac80184a902a220f441c879b10e6139c25b962900ee00f402588f6801700441ba8009000e026c20985bf0146002c332858f085e01a423093d701ba08fc0aa81150042097c0b680ad026e03542c180f308ae09b4419808726be5ec2005c0090022001c209800a80230024003809b0022175c009842f005601ba009c00713c10046004800701362bbc037400b80d204f46a14007801206d4003800902c6104c00585d90036022c02c84a901b5002e00582f5001606c4003400b8012058c00582ef0012058c4c180070826028c09e818300220cf42eb8687140e0a9c05d805b025e0c9c160401181da051402d81071af20b0a005c007072e0e2c00484130276058c051813d002209b49c6853f0016) (q (ReplayFast.packedGroup 3 0x10840009695028d002e003808b07a60024006834905f62df40dd80c30af24f84042800b0956003c03c817d0252052c4d68ae300ca2be448b81ef0099003e11b840f0086025c01e400d80122df406181bb0af21a8c1a0800d082a101c03c803d09fe009c9cf89b1007e0822006c00716fa06ec06185790116002c2c485cf000a01642548421001e00040a381ad0271002e04580c3010a06cc25584b3106a1e04a03859b0b46007c0214009800e00242ec8c6500dd00260288073000e3194ac58009000e0904111869700a2344c03f8395081e00340a18313016e282a004c007042e0cd42714007801210640088009000e) (ReplayFast.packedGroup 2 0x30002001c1a18004800f00140008777000d00060008002800f001c0d24005800e544a000c0070d620024000841302c608e411e808b00b2010c03c900310664d4c2ec834905f6103410d803c8003001c004800d069200043788c7e8003030c0048b7d0376022c005800500b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35934 : (runProg 6 (evenMask 217) (s35934,get4 s35934 0) p35934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h44 h76 h82 h88 h90 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,Z6690,(R u1 Z3 1)⟩,⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4681 u120 120),(R Z7314 u88 88),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u100 Z1799 100),(R Z5246 u20 20),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,Z6058,Z2750,Z2750⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3749,Z6828,(R (R Z188 u72 72) u76 76)⟩,⟨Z1129,(R (R Z4834 u72 72) u112 112),(R Z7556 u88 88),Z1129⟩,⟨Z2125,(R (R Z5408 u22 22) u112 112),Z2125,Z2125⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6180 u82 82) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4018 u72 72) u103 103),(R Z7043 u82 82),(R u65 Z449 65)⟩,⟨Z1355,(R (R (R Z4948 u22 22) u76 76) u112 112),Z7757,Z1355⟩,⟨Z2344,(R Z5660 u120 120),Z2344,Z2344⟩,⟨Z3201,Z6340,Z3201,Z3201⟩⟩,⟨⟨Z680,(R Z4262 u22 22),Z7169,Z680⟩,⟨Z1510,(R (R Z5084 u22 22) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R (R Z5857 u112 112) u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z6490,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z6717 u88 88),(R u65 Z29 65)⟩,⟨Z950,(R (R Z4736 u72 72) u76 76),(R Z7407 u88 88),Z950⟩,⟨Z1886,(R (R (R Z5285 u20 20) u103 103) u106 106),Z1886,Z1886⟩,⟨Z2806,Z6091,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3794,Z6883,(R u65 Z239 65)⟩,⟨Z1181,(R (R Z4884 u72 72) u106 106),Z7587,Z1181⟩,⟨Z2146,Z5443,Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R Z6211 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4070 u76 76),(R Z7084 u88 88),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1389,(R (R Z4988 u76 76) u120 120),Z1389,Z1389⟩,⟨Z2371,(R (R Z5728 u103 103) u112 112),Z2371,Z2371⟩,⟨Z3226,(R Z6371 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z709,(R Z4343 u106 106),(R (R Z7211 u82 82) u88 88),Z709⟩,⟨(R Z1548 u90 90),Z5132,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2597 49),Z5950,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z6538,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z6744,(R u65 Z65 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4761 u72 72) u106 106),(R Z7497 u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1958 102),(R (R Z5311 u20 20) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2912,Z6120,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z293 102),Z3847,(R Z6946 u88 88),(R u102 Z293 102)⟩,⟨(R Z1282 u90 90),(R (R Z4905 u22 22) u76 76),Z7631,(R Z1282 u90 90)⟩,⟨(R u44 Z2198 44),(R Z5492 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3118 u108 108),(R Z6240 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4118 u76 76),Z7106,(R Z562 u76 76)⟩,⟨Z1429,(R (R (R Z5032 u76 76) u103 103) u112 112),Z1429,Z1429⟩,⟨(R u44 Z2467 44),(R Z5751 u120 120),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3250 127),Z6402,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4498 u112 112),(R Z7234 u82 82),(R u15 Z731 15)⟩,⟨Z1630,(R (R Z5174 u106 106) u112 112),Z1630,Z1630⟩,⟨Z2652,Z5992,Z2652,Z2652⟩,⟨Z3455,Z6568,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R Z6795 u88 88),(R u65 Z118 65)⟩,⟨Z1064,(R (R Z4786 u22 22) u72 72),(R Z7519 u88 88),Z1064⟩,⟨(R Z2001 u40 40),(R (R Z5369 u22 22) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),Z6148,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z365,Z3882,Z6989,Z365⟩,⟨(R u26 Z1300 26),(R (R Z4926 u20 20) u76 76),Z7687,(R u26 Z1300 26)⟩,⟨(R u44 Z2261 44),(R Z5605 u120 120),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3154 127),Z6288,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4194 u20 20),Z7128,(R u15 Z631 15)⟩,⟨Z1480,(R Z5050 u76 76),Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R (R Z5840 u106 106) u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z6442,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4638 u103 103) u120 120),(R Z7264 u82 82),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5201 u20 20) u22 22) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z6028,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3500,Z6616,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,Z6696,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4698 u120 120),Z7331,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1847 100),(R Z5253 u20 20),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2775 u22 22),Z6063,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,Z6835,(R u1 Z200 1)⟩,⟨Z1142,(R (R Z4842 u72 72) u106 106),(R Z7565 u88 88),Z1142⟩,⟨(R Z2133 u106 106),(R (R Z5413 u22 22) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6188 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R (R Z4038 u72 72) u120 120),(R Z7049 u82 82),Z459⟩,⟨Z1362,(R Z4953 u76 76),Z7765,Z1362⟩,⟨Z2349,(R Z5688 u106 106),Z2349,Z2349⟩,⟨Z3210,(R Z6353 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z691,(R (R Z4286 u22 22) u106 106),(R (R Z7174 u82 82) u88 88),Z691⟩,⟨(R u26 Z1519 26),Z5091,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2550 49),(R (R Z5863 u112 112) u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z6496,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z6721,(R u1 Z36 1)⟩,⟨Z961,(R (R (R Z4744 u72 72) u76 76) u106 106),Z7423,Z961⟩,⟨(R Z1896 u38 38),(R (R Z5293 u20 20) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6098,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,Z3800,Z6891,Z258⟩,⟨Z1202,(R (R Z4888 u72 72) u106 106),Z7595,Z1202⟩,⟨(R u44 Z2150 44),(R Z5451 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3085 44),(R Z6220 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z512,(R Z4077 u76 76),(R Z7089 u88 88),Z512⟩,⟨Z1394,(R (R Z4998 u76 76) u112 112),Z1394,Z1394⟩,⟨(R u102 Z2383 102),(R (R Z5735 u106 106) u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3232 63),(R Z6386 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z714,(R Z4354 u112 112),(R Z7215 u82 82),Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5137,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z5959,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,Z6547,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3651,(R (R Z6750 u82 82) u88 88),(R Z87 u82 82)⟩,⟨Z1023,(R Z4767 u72 72),(R Z7502 u88 88),Z1023⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5316 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2926 49),Z6126,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3859,(R Z6950 u88 88),(R u15 Z309 15)⟩,⟨Z1287,(R Z4910 u76 76),Z7640,Z1287⟩,⟨(R Z2238 u108 108),Z5497,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),Z6248,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z576,Z4138,Z7112,Z576⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5037 u76 76) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),(R (R (R Z5819 u103 103) u106 106) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z6410,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4522 u103 103),(R Z7238 u82 82),(R u15 Z739 15)⟩,⟨(R Z1653 u88 88),(R Z5183 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5999,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3462,Z6579,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R Z6805 u88 88),(R u65 Z129 65)⟩,⟨Z1074,(R (R (R Z4795 u22 22) u72 72) u112 112),(R Z7525 u88 88),Z1074⟩,⟨Z2086,(R (R (R Z5390 u22 22) u103 103) u106 106),Z2086,Z2086⟩,⟨(R u26 Z2972 26),Z6159,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z406,Z3886,Z6999,Z406⟩,⟨(R u26 Z1304 26),(R (R Z4932 u20 20) u76 76),Z7694,(R u26 Z1304 26)⟩,⟨Z2295,(R Z5633 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z6295 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4210 u20 20),Z7135,(R u79 Z646 79)⟩,⟨Z1491,(R (R Z5054 u76 76) u120 120),Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R (R Z5844 u106 106) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),Z6452,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,(R Z4653 u106 106),(R Z7287 u82 82),Z758⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5207 u20 20) u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2717 49),(R Z6034 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,Z6622,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z6703,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4716 u112 112),Z7359,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1854 100),(R Z5257 u20 20),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6071,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,Z6844,(R u65 Z221 65)⟩,⟨Z1167,(R (R Z4852 u72 72) u106 106),Z7574,Z1167⟩,⟨(R u44 Z2138 44),(R Z5417 u22 22),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3045 127),(R Z6195 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R Z4051 u76 76),(R Z7054 u88 88),Z472⟩,⟨Z1369,(R Z4960 u76 76),Z7795,Z1369⟩,⟨Z2355,(R Z5698 u112 112),Z2355,Z2355⟩,⟨Z3216,(R Z6358 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z696,(R (R Z4302 u22 22) u120 120),(R Z7191 u82 82),Z696⟩,⟨Z1534,Z5100,Z1534,Z1534⟩,⟨(R u113 Z2570 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,Z6519,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z6734 u88 88),(R u1 Z40 1)⟩,⟨Z966,(R (R (R Z4748 u72 72) u76 76) u120 120),Z7452,Z966⟩,⟨(R Z1923 u103 103),(R (R Z5297 u20 20) u106 106),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2860,(R Z6104 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3816,(R (R Z6903 u82 82) u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1236 26),(R (R Z4894 u72 72) u112 112),Z7604,(R u26 Z1236 26)⟩,⟨Z2154,Z5458,Z2154,Z2154⟩,⟨Z3093,(R Z6226 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4095 u76 76) u106 106),(R Z7094 u88 88),(R u15 Z519 15)⟩,⟨Z1400,(R (R Z5005 u76 76) u106 106),Z1400,Z1400⟩,⟨Z2401,(R Z5740 u120 120),Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6391 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,Z4366,(R Z7223 u82 82),Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5144 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z5964 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3415,Z6558,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R Z6754 u82 82),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R (R Z4772 u20 20) u72 72),(R Z7508 u88 88),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5341 u22 22),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2940 113),Z6131,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,Z6961,(R u15 Z320 15)⟩,⟨(R u26 Z1292 26),(R (R Z4917 u76 76) u112 112),Z7646,(R u26 Z1292 26)⟩,⟨(R u44 Z2245 44),(R Z5504 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3127 63),Z6260,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4161 u106 106),Z7117,(R u44 Z585 44)⟩,⟨Z1464,(R (R Z5041 u76 76) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2517 49),(R (R Z5824 u103 103) u112 112),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3258 127),Z6416,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4530,(R Z7246 u82 82),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),(R Z5188 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2683 100),Z6015,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3467,Z6591,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3726,Z6812,Z152⟩,⟨Z1112,(R Z4800 u72 72),(R Z7530 u88 88),Z1112⟩,⟨Z2099,(R (R (R Z5399 u22 22) u106 106) u112 112),Z2099,Z2099⟩,⟨(R u26 Z2983 26),Z6164,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3974 u72 72) u76 76),Z7033,(R u1 Z421 1)⟩,⟨(R u26 Z1308 26),(R (R Z4936 u20 20) u76 76),Z7722,(R u26 Z1308 26)⟩,⟨Z2304,(R (R Z5647 u112 112) u120 120),Z2304,Z2304⟩,⟨Z3185,Z6304,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4237 u20 20) u112 112),Z7149,(R u79 Z657 79)⟩,⟨Z1497,(R (R Z5066 u20 20) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2537 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),Z6460,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4661 u106 106) u120 120),(R Z7291 u82 82),(R u15 Z762 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5215 u20 20) u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2731 113),Z6039,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,Z6628,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z6711,(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z4730,(R Z7400 u88 88),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5264 u20 20) u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u102 Z2796 102),Z6086,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z6873,(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R Z4858 u72 72),Z7582,(R Z1176 u88 88)⟩,⟨Z2142,(R Z5439 u112 112),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z6200 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4058 u22 22) u76 76),Z7071,(R u26 Z478 26)⟩,⟨Z1376,(R Z4965 u76 76),Z7842,Z1376⟩,⟨Z2364,(R Z5704 u112 112),Z2364,Z2364⟩,⟨Z3222,(R Z6364 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z704,Z4322,(R (R Z7205 u82 82) u88 88),Z704⟩,⟨Z1541,(R Z5124 u120 120),Z1541,Z1541⟩,⟨(R Z2593 u82 82),Z5902,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3357,Z6532,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z6738,(R u1 Z44 1)⟩,⟨Z1005,(R Z4753 u72 72),(R Z7491 u88 88),Z1005⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2882 u40 40),(R Z6114 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u102 Z283 102),Z3829,(R Z6907 u82 82),(R u102 Z283 102)⟩,⟨Z1273,(R (R Z4900 u72 72) u112 112),Z7627,Z1273⟩,⟨(R u44 Z2191 44),(R Z5488 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3108,(R Z6231 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4108 u76 76) u112 112),Z7098,(R u79 Z551 79)⟩,⟨(R u26 Z1410 26),(R (R Z5009 u76 76) u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5747 u112 112) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6396 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z722,(R Z4454 u112 112),(R Z7227 u82 82),Z722⟩,⟨Z1606,(R (R Z5168 u103 103) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z5984,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z6563,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R Z6762 u82 82),(R u1 Z104 1)⟩,⟨Z1053,(R (R (R Z4781 u20 20) u72 72) u120 120),(R Z7512 u88 88),Z1053⟩,⟨(R u102 Z1970 102),(R Z5362 u22 22),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2952 113),Z6139,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,Z3878,Z6970,Z354⟩,⟨(R u26 Z1296 26),(R (R (R Z4921 u20 20) u22 22) u76 76),Z7651,(R u26 Z1296 26)⟩,⟨(R u44 Z2252 44),(R Z5591 u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3140 63),Z6280,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4178 u120 120),Z7124,(R u15 Z620 15)⟩,⟨Z1470,(R Z5045 u76 76),Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R (R Z5834 u103 103) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3262 127),Z6434,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4546,(R Z7254 u82 82),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2693 100),Z6020,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3493,Z6600,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3739,Z6819,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4809 u72 72) u112 112),(R Z7538 u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2108,(R Z5403 u22 22),Z2108,Z2108⟩,⟨Z3002,(R Z6172 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),(R Z3990 u72 72),(R (R Z7039 u82 82) u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1314 26),(R (R Z4941 u22 22) u76 76),Z7732,(R u26 Z1314 26)⟩,⟨Z2326,Z5652,Z2326,Z2326⟩,⟨Z3196,Z6316,Z3196,Z3196⟩⟩,⟨⟨Z669,(R Z4249 u20 20),Z7161,Z669⟩,⟨Z1503,(R Z5072 u20 20),Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R Z5852 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6482,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4668 u106 106),(R Z7309 u88 88),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),(R Z5236 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6051,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z6664,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,Z6692,(R u1 Z4 1)⟩,⟨Z811,(R Z4682 u120 120),(R Z7319 u88 88),Z811⟩,⟨(R u100 Z1800 100),(R Z5247 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2753,Z6059,Z2753,Z2753⟩⟩,⟨⟨Z194,Z3756,Z6829,Z194⟩,⟨Z1130,(R (R Z4835 u72 72) u120 120),(R Z7561 u88 88),Z1130⟩,⟨Z2128,(R (R Z5409 u22 22) u120 120),Z2128,Z2128⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6182 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4022 u72 72) u106 106),(R Z7044 u82 82),(R u65 Z450 65)⟩,⟨Z1356,(R (R (R Z4949 u22 22) u76 76) u120 120),Z7758,Z1356⟩,⟨Z2345,Z5662,Z2345,Z2345⟩,⟨Z3203,Z6343,Z3203,Z3203⟩⟩,⟨⟨Z688,(R Z4266 u22 22),Z7170,Z688⟩,⟨(R u26 Z1512 26),(R Z5087 u22 22),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2547 49),(R Z5858 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,Z6492,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z6718,(R u65 Z31 65)⟩,⟨Z951,(R (R Z4738 u72 72) u76 76),Z7412,Z951⟩,⟨(R Z1892 u38 38),(R (R (R Z5288 u20 20) u103 103) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2811 63),Z6092,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3795,(R Z6884 u82 82),Z244⟩,⟨Z1190,(R (R (R Z4885 u72 72) u106 106) u112 112),Z7588,Z1190⟩,⟨(R u44 Z2147 44),(R Z5447 u106 106),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3071,(R Z6212 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4073 u76 76),(R Z7085 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1390,(R Z4989 u76 76),Z1390,Z1390⟩,⟨(R Z2373 u38 38),(R Z5732 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3227,(R Z6372 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z710,Z4346,(R (R Z7212 u82 82) u88 88),Z710⟩,⟨(R Z1549 u90 90),(R Z5134 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2598 49),Z5954,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z6539,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z6745,(R u65 Z66 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4764 u72 72) u112 112),(R Z7498 u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1959 102),(R Z5312 u20 20),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2914 49),Z6122,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3848,(R Z6947 u88 88),(R Z294 u72 72)⟩,⟨(R Z1283 u90 90),(R Z4906 u76 76),Z7632,(R Z1283 u90 90)⟩,⟨Z2230,(R Z5493 u106 106),Z2230,Z2230⟩,⟨Z3119,Z6242,Z3119,Z3119⟩⟩,⟨⟨Z567,(R Z4122 u20 20),Z7107,Z567⟩,⟨Z1438,(R (R Z5034 u76 76) u103 103),Z1438,Z1438⟩,⟨(R Z2478 u40 40),Z5752,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z6404,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4502 u120 120),(R Z7235 u82 82),(R u15 Z732 15)⟩,⟨Z1631,(R (R Z5175 u106 106) u120 120),Z1631,Z1631⟩,⟨(R Z2669 u20 20),Z5994,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,Z6570,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R Z6796 u88 88),(R u65 Z126 65)⟩,⟨Z1070,(R (R Z4787 u22 22) u72 72),(R Z7521 u88 88),Z1070⟩,⟨(R Z2002 u40 40),(R (R Z5370 u22 22) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,Z6154,Z2961,Z2961⟩⟩,⟨⟨(R Z375 u40 40),Z3883,Z6990,(R Z375 u40 40)⟩,⟨(R u26 Z1301 26),(R (R (R Z4929 u20 20) u76 76) u103 103),Z7688,(R u26 Z1301 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5606,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3162 127),Z6290,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4202 u20 20),Z7131,(R u15 Z632 15)⟩,⟨Z1481,(R (R (R Z5051 u76 76) u112 112) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z5841 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z6444,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4646 u103 103),(R Z7269 u82 82),(R u79 Z754 79)⟩,⟨Z1712,(R (R (R Z5204 u20 20) u22 22) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6030,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,Z6618,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3570,Z6698,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4706,Z7332,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1848 100),(R (R Z5254 u20 20) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6064,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3761,Z6836,(R u1 Z201 1)⟩,⟨Z1153,(R (R Z4845 u72 72) u112 112),(R Z7566 u88 88),Z1153⟩,⟨(R Z2134 u106 106),(R (R Z5414 u22 22) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3030 63),(R Z6190 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4042 u72 72),(R Z7050 u82 82),(R u26 Z462 26)⟩,⟨Z1363,(R Z4954 u76 76),Z7766,Z1363⟩,⟨Z2351,(R (R Z5689 u106 106) u112 112),Z2351,Z2351⟩,⟨Z3212,(R Z6354 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z692,(R (R Z4287 u22 22) u106 106),(R Z7177 u82 82),Z692⟩,⟨Z1528,(R Z5095 u106 106),Z1528,Z1528⟩,⟨(R u49 Z2551 49),(R Z5864 u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z6500,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,Z6727,(R u1 Z37 1)⟩,⟨Z963,(R (R Z4745 u72 72) u76 76),Z7424,Z963⟩,⟨Z1897,(R (R (R Z5294 u20 20) u106 106) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z6099,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3810,Z6898,(R Z269 u38 38)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z4890 u72 72) u112 112),Z7596,(R (R Z1203 u20 20) u22 22)⟩,⟨(R u44 Z2151 44),Z5452,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3087 44),(R Z6222 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4078 u76 76),(R Z7091 u88 88),(R u15 Z513 15)⟩,⟨(R u26 Z1395 26),(R (R Z4999 u76 76) u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2384,(R Z5736 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3233 63),(R Z6387 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,(R Z4355 u112 112),(R Z7216 u82 82),Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5141 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z5960,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,Z6548,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z6751 u82 82),Z88⟩,⟨Z1037,(R (R (R Z4768 u20 20) u22 22) u72 72),(R Z7503 u88 88),Z1037⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5320 u22 22) u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2927 49),Z6127,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R Z6955 u88 88),(R u15 Z314 15)⟩,⟨(R u26 Z1289 26),(R (R Z4913 u76 76) u103 103),Z7642,(R u26 Z1289 26)⟩,⟨(R Z2240 u108 108),Z5498,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),Z6250,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u44 Z580 44),Z4142,Z7114,(R u44 Z580 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),Z6411,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4525 u106 106),(R Z7239 u82 82),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),(R Z5184 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6000,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3463,Z6580,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,Z6806,(R u65 Z130 65)⟩,⟨Z1075,(R (R (R Z4796 u22 22) u72 72) u120 120),(R Z7527 u88 88),Z1075⟩,⟨Z2089,(R (R (R Z5393 u22 22) u103 103) u112 112),Z2089,Z2089⟩,⟨Z2977,Z6160,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z408 1),(R Z3907 u20 20),Z7000,(R u1 Z408 1)⟩,⟨(R u26 Z1305 26),(R (R (R Z4933 u20 20) u76 76) u112 112),Z7695,(R u26 Z1305 26)⟩,⟨Z2300,(R (R Z5634 u106 106) u112 112),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z6296 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4225 u20 20) u106 106),Z7136,(R u79 Z647 79)⟩,⟨Z1494,(R (R Z5055 u76 76) u120 120),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z5845 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),Z6454,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4657 u106 106) u112 112),(R Z7288 u82 82),(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),(R Z5209 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2718 49),(R Z6035 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3519,Z6623,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,Z6704,(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4718 u112 112),Z7360,(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5260 u20 20) u103 103),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u102 Z2787 102),Z6072,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,Z6847,(R u65 Z225 65)⟩,⟨Z1168,(R Z4853 u72 72),Z7576,Z1168⟩,⟨(R u44 Z2139 44),Z5431,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3049 127),(R Z6196 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4053 u20 20) u76 76),Z7057,(R u26 Z473 26)⟩,⟨Z1370,(R (R Z4962 u76 76) u112 112),Z7796,Z1370⟩,⟨Z2358,(R Z5699 u120 120),Z2358,Z2358⟩,⟨Z3218,(R Z6359 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z697,(R Z4306 u22 22),(R (R Z7202 u82 82) u88 88),Z697⟩,⟨Z1535,Z5101,Z1535,Z1535⟩,⟨(R u113 Z2572 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,Z6520,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z6735,(R u1 Z41 1)⟩,⟨Z967,(R (R Z4749 u72 72) u76 76),Z7485,Z967⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5299 u20 20) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2870,Z6106,Z2870,Z2870⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3817,(R Z6904 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1241 26),(R Z4897 u72 72),Z7609,(R u26 Z1241 26)⟩,⟨Z2155,(R Z5460 u112 112),Z2155,Z2155⟩,⟨Z3099,(R Z6227 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4096 u76 76) u106 106),Z7095,(R u15 Z524 15)⟩,⟨Z1404,(R Z5006 u76 76),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5741,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6392 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,Z4422,(R Z7224 u82 82),Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5145 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z5968,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z6559,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R Z6755 u82 82),(R u1 Z101 1)⟩,⟨(R Z1048 u22 22),(R (R Z4773 u20 20) u72 72),(R Z7509 u88 88),(R Z1048 u22 22)⟩,⟨(R u102 Z1967 102),(R Z5350 u22 22),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2943 113),Z6132,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3873,Z6967,(R u79 Z340 79)⟩,⟨(R u26 Z1293 26),(R (R Z4918 u76 76) u120 120),Z7648,(R u26 Z1293 26)⟩,⟨(R u44 Z2246 44),(R Z5505 u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3128 63),Z6262,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,(R Z4163 u106 106),Z7118,Z586⟩,⟨Z1465,(R Z5042 u76 76),Z1465,Z1465⟩,⟨(R u49 Z2518 49),(R (R Z5828 u103 103) u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z6418,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4534,(R Z7247 u82 82),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2687 100),Z6016,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3488,Z6592,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3729,Z6815,(R Z162 u20 20)⟩,⟨Z1122,(R Z4801 u72 72),(R Z7531 u88 88),Z1122⟩,⟨Z2104,(R (R (R Z5400 u22 22) u106 106) u120 120),Z2104,Z2104⟩,⟨(R u26 Z2984 26),Z6166,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3978 u72 72),Z7036,(R u1 Z424 1)⟩,⟨(R u26 Z1309 26),(R (R Z4937 u22 22) u76 76),Z7728,(R u26 Z1309 26)⟩,⟨Z2313,(R Z5648 u112 112),Z2313,Z2313⟩,⟨Z3186,Z6310,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4238 u20 20) u112 112),Z7151,(R u79 Z658 79)⟩,⟨Z1499,(R Z5067 u20 20),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z6464,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4662 u106 106) u120 120),(R Z7292 u82 82),(R u15 Z763 15)⟩,⟨Z1765,(R (R Z5218 u20 20) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6040,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,Z6659,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z6712,(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R (R Z4733 u72 72) u76 76),(R Z7401 u88 88),(R Z941 u20 20)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5265 u20 20) u120 120),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u102 Z2798 102),Z6087,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z6879,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z4876 u72 72) u103 103) u106 106),Z7584,(R Z1177 u88 88)⟩,⟨Z2143,(R Z5440 u120 120),Z2143,Z2143⟩,⟨(R u127 Z3057 127),(R Z6202 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z481,(R (R Z4059 u22 22) u76 76),Z7072,Z481⟩,⟨Z1381,(R Z4980 u76 76),Z7850,Z1381⟩,⟨Z2367,(R Z5705 u120 120),Z2367,Z2367⟩,⟨Z3223,(R Z6366 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z705,Z4326,(R (R Z7206 u82 82) u88 88),Z705⟩,⟨Z1542,Z5125,Z1542,Z1542⟩,⟨Z2594,Z5918,Z2594,Z2594⟩,⟨Z3359,Z6534,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z6739,(R u1 Z45 1)⟩,⟨Z1006,(R Z4755 u72 72),(R Z7492 u88 88),Z1006⟩,⟨(R u102 Z1955 102),(R (R Z5308 u20 20) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2883 u40 40),(R Z6116 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z290,Z3830,(R Z6913 u82 82),Z290⟩,⟨Z1274,(R (R Z4902 u72 72) u120 120),Z7628,Z1274⟩,⟨(R u44 Z2192 44),(R Z5489 u106 106),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3110,(R Z6232 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4110 u76 76) u120 120),Z7101,(R u79 Z555 79)⟩,⟨Z1413,(R Z5010 u76 76),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5748 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6398 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,(R Z4458 u120 120),(R Z7228 u82 82),Z723⟩,⟨Z1627,(R Z5170 u103 103),Z1627,Z1627⟩,⟨(R u113 Z2636 113),Z5988,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z6564,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R Z6763 u82 82),(R u65 Z115 65)⟩,⟨Z1057,(R (R Z4782 u20 20) u72 72),(R Z7513 u88 88),Z1057⟩,⟨(R u102 Z1975 102),(R (R Z5366 u22 22) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2953 113),Z6140,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z356,Z3879,Z6972,Z356⟩,⟨(R u26 Z1297 26),(R (R Z4922 u20 20) u76 76),Z7674,(R u26 Z1297 26)⟩,⟨(R u44 Z2254 44),(R Z5595 u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3151 127),Z6282,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4182,Z7125,(R u15 Z621 15)⟩,⟨Z1471,(R Z5046 u76 76),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z5837 u103 103),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),Z6436,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4550,(R Z7255 u82 82),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5193 u20 20) u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u120 120),Z6022,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3495,Z6608,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3742,Z6821,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1126 u88 88),(R Z4812 u72 72),(R Z7540 u88 88),(R Z1126 u88 88)⟩,⟨Z2109,(R (R Z5404 u22 22) u112 112),Z2109,Z2109⟩,⟨(R Z3013 u90 90),(R Z6174 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3998 u72 72),(R Z7040 u82 82),(R u65 Z440 65)⟩,⟨Z1341,(R (R (R Z4945 u22 22) u76 76) u106 106),Z7740,Z1341⟩,⟨Z2338,(R Z5656 u106 106),Z2338,Z2338⟩,⟨Z3197,Z6334,Z3197,Z3197⟩⟩,⟨⟨Z671,(R Z4250 u20 20),Z7162,Z671⟩,⟨Z1504,(R Z5076 u22 22),Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R Z5853 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z6483,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R Z4669 u106 106),(R Z7310 u88 88),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),(R (R Z5239 u20 20) u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6052,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,Z6668,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z6694,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4686,Z7321,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5250 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2755,Z6060,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z6831,(R u1 Z195 1)⟩,⟨Z1135,(R Z4836 u72 72),(R Z7563 u88 88),Z1135⟩,⟨(R Z2130 u106 106),(R Z5411 u22 22),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R Z6184 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4030 u72 72),(R Z7045 u82 82),(R u65 Z452 65)⟩,⟨Z1357,(R (R Z4950 u22 22) u76 76),Z7763,Z1357⟩,⟨Z2347,(R (R Z5683 u103 103) u112 112),Z2347,Z2347⟩,⟨Z3208,(R Z6350 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z689,(R Z4270 u22 22),Z7171,Z689⟩,⟨(R u26 Z1513 26),Z5089,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2548 49),(R Z5859 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3322,Z6494,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z6719,(R u65 Z34 65)⟩,⟨Z952,(R (R Z4739 u72 72) u76 76),Z7413,Z952⟩,⟨(R Z1893 u38 38),(R (R Z5291 u20 20) u103 103),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),Z6094,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3797,(R Z6887 u88 88),Z247⟩,⟨Z1191,(R (R (R Z4886 u72 72) u106 106) u120 120),Z7593,Z1191⟩,⟨(R u44 Z2148 44),Z5448,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3073,(R Z6218 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4074 u76 76),(R Z7086 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1392,(R Z4991 u76 76),Z1392,Z1392⟩,⟨(R Z2374 u38 38),(R Z5733 u106 106),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3228,(R Z6378 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z711,Z4350,(R (R Z7213 u82 82) u88 88),Z711⟩,⟨(R Z1551 u90 90),(R Z5135 u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2608 49),Z5955,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3380,Z6540,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z6746,(R u65 Z68 65)⟩,⟨(R Z1021 u88 88),(R (R Z4765 u72 72) u120 120),(R Z7500 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1960 102),(R Z5314 u22 22),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2920 49),Z6123,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z3854,(R Z6948 u88 88),Z300⟩,⟨(R Z1285 u90 90),(R Z4908 u76 76),Z7633,(R Z1285 u90 90)⟩,⟨(R Z2236 u108 108),(R Z5495 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),Z6244,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4126 u22 22),Z7108,(R u44 Z569 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5035 u76 76) u103 103),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6406,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4506,(R Z7236 u82 82),(R u15 Z734 15)⟩,⟨Z1644,(R Z5176 u106 106),Z1644,Z1644⟩,⟨(R (R Z2670 u20 20) u36 36),Z5995,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3458,Z6571,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,(R Z6802 u88 88),(R u65 Z127 65)⟩,⟨Z1071,(R (R Z4788 u22 22) u72 72),(R Z7522 u88 88),Z1071⟩,⟨Z2083,(R Z5371 u22 22),Z2083,Z2083⟩,⟨Z2965,Z6155,Z2965,Z2965⟩⟩,⟨⟨(R Z377 u40 40),Z3884,Z6997,(R Z377 u40 40)⟩,⟨(R u26 Z1302 26),(R (R (R Z4930 u20 20) u76 76) u106 106),Z7691,(R u26 Z1302 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5628 u103 103) u112 112),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3163 127),Z6292,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4205 u20 20),Z7133,(R u15 Z634 15)⟩,⟨Z1482,(R (R Z5052 u76 76) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z5842 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z6446,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4649 u106 106),(R Z7279 u82 82),(R u79 Z755 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5205 u20 20) u22 22) u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),Z6031,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,Z6619,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z6700,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4710 u112 112) u120 120),Z7343,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5255 u20 20) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6067,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3762,Z6837,(R u1 Z211 1)⟩,⟨Z1154,(R (R Z4846 u72 72) u120 120),Z7567,Z1154⟩,⟨Z2135,(R (R Z5415 u22 22) u120 120),Z2135,Z2135⟩,⟨(R u63 Z3031 63),(R Z6192 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4046 u72 72),(R Z7051 u82 82),(R u26 Z465 26)⟩,⟨Z1364,(R Z4955 u76 76),Z7767,Z1364⟩,⟨Z2352,(R (R Z5690 u106 106) u120 120),Z2352,Z2352⟩,⟨Z3214,(R Z6355 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z694,(R Z4294 u22 22),(R (R Z7188 u82 82) u88 88),Z694⟩,⟨Z1529,(R Z5098 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2568 113),(R Z5865 u112 112),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,Z6504,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z6730,(R u1 Z38 1)⟩,⟨Z964,(R (R Z4746 u72 72) u76 76),Z7443,Z964⟩,⟨(R u102 Z1905 102),(R (R (R Z5295 u20 20) u106 106) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),Z6100,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3811,Z6899,(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z4891 u72 72) u120 120),Z7602,(R (R Z1204 u20 20) u22 22)⟩,⟨(R u44 Z2152 44),Z5453,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3088 44),(R Z6223 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4079 u76 76),(R Z7092 u88 88),(R u15 Z517 15)⟩,⟨(R u26 Z1397 26),(R Z5000 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2394 102),(R Z5737 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3234 63),(R Z6388 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z716,(R Z4358 u120 120),(R Z7217 u82 82),Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5142,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z5962 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,Z6555,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R Z6752 u82 82),(R u1 Z90 1)⟩,⟨Z1038,(R (R Z4769 u20 20) u72 72),(R Z7504 u88 88),Z1038⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5323 u22 22) u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2929 49),Z6128,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R Z6958 u88 88),(R u15 Z315 15)⟩,⟨(R u26 Z1290 26),(R (R Z4914 u76 76) u106 106),Z7643,(R u26 Z1290 26)⟩,⟨Z2241,(R Z5499 u112 112),Z2241,Z2241⟩,⟨Z3124,Z6252,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z581 44),Z4146,Z7115,(R u44 Z581 44)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5039 u76 76) u106 106) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),(R (R Z5821 u103 103) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z6412,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4526 u106 106),(R Z7244 u82 82),(R u79 Z742 79)⟩,⟨Z1655,Z5186,Z1655,Z1655⟩,⟨(R u100 Z2681 100),Z6007,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3464,Z6587,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z6808,Z141⟩,⟨Z1110,(R (R Z4797 u22 22) u72 72),(R Z7528 u88 88),Z1110⟩,⟨Z2095,(R (R Z5397 u22 22) u106 106),Z2095,Z2095⟩,⟨(R u26 Z2978 26),Z6162,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3943 u103 103),Z7031,(R u1 Z414 1)⟩,⟨(R u26 Z1306 26),(R (R (R Z4934 u20 20) u76 76) u120 120),Z7696,(R u26 Z1306 26)⟩,⟨Z2302,(R (R Z5635 u106 106) u120 120),Z2302,Z2302⟩,⟨Z3175,Z6300,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4227 u20 20) u106 106),Z7143,(R u79 Z648 79)⟩,⟨Z1495,(R Z5056 u76 76),Z1495,Z1495⟩,⟨(R u113 Z2535 113),(R Z5846 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6456,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4659 u106 106) u112 112),(R Z7289 u82 82),(R u15 Z760 15)⟩,⟨(R Z1737 u38 38),(R Z5210 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6036 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,Z6624,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z6707,(R u65 Z20 65)⟩,⟨Z917,(R Z4722 u120 120),Z7361,Z917⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5261 u20 20) u106 106),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2788,Z6079,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z226 65),Z3767,Z6855,(R u65 Z226 65)⟩,⟨Z1171,(R (R Z4855 u72 72) u112 112),Z7577,Z1171⟩,⟨(R u44 Z2140 44),Z5432,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3050 127),(R Z6198 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4055 u20 20) u76 76),Z7058,(R u26 Z475 26)⟩,⟨Z1371,(R (R Z4963 u76 76) u120 120),Z7839,Z1371⟩,⟨Z2360,(R (R Z5702 u112 112) u120 120),Z2360,Z2360⟩,⟨Z3220,(R Z6362 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z702,(R Z4310 u22 22),(R (R Z7203 u82 82) u88 88),Z702⟩,⟨Z1536,Z5116,Z1536,Z1536⟩,⟨(R u113 Z2573 113),(R Z5871 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,Z6524,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z6736,(R u1 Z42 1)⟩,⟨Z969,(R (R Z4750 u72 72) u76 76),(R Z7489 u88 88),Z969⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5302 u20 20),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2872,Z6107,Z2872,Z2872⟩⟩,⟨⟨Z281,Z3823,(R Z6905 u82 82),Z281⟩,⟨Z1254,(R (R (R Z4898 u72 72) u112 112) u120 120),Z7611,Z1254⟩,⟨Z2156,Z5463,Z2156,Z2156⟩,⟨Z3101,(R Z6228 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z4098 u76 76),Z7096,(R u15 Z531 15)⟩,⟨(R u26 Z1406 26),(R Z5007 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5743 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6394 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,Z4426,(R Z7225 u82 82),Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5147,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z5974 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z6560,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R Z6760 u82 82),(R u1 Z102 1)⟩,⟨Z1051,(R (R (R Z4777 u20 20) u72 72) u106 106),(R Z7510 u88 88),Z1051⟩,⟨(R u102 Z1968 102),(R Z5352 u22 22),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2946 113),Z6135,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,Z6968,(R u79 Z343 79)⟩,⟨(R u26 Z1294 26),(R Z4919 u76 76),Z7649,(R u26 Z1294 26)⟩,⟨(R u44 Z2248 44),(R Z5507 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3136 63),Z6264,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,Z4170,Z7120,Z618⟩,⟨Z1468,(R (R Z5043 u76 76) u112 112),Z1468,Z1468⟩,⟨(R u49 Z2522 49),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3260 127),Z6420,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4538 u112 112),(R Z7251 u82 82),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5190 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2688,Z6018,Z2688,Z2688⟩,⟨Z3489,Z6595,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3733,Z6816,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4806 u72 72) u106 106),(R Z7535 u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2105,(R (R Z5401 u22 22) u106 106),Z2105,Z2105⟩,⟨Z2986,Z6168,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z3982 u20 20) u72 72),(R Z7037 u82 82),(R u1 Z426 1)⟩,⟨(R u26 Z1310 26),(R (R Z4939 u22 22) u76 76),Z7729,(R u26 Z1310 26)⟩,⟨Z2318,(R Z5650 u120 120),Z2318,Z2318⟩,⟨Z3194,Z6312,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4239 u20 20) u112 112),Z7159,(R u79 Z659 79)⟩,⟨Z1500,(R (R Z5069 u20 20) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R (R Z5850 u106 106) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),Z6472,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4663 u106 106) u120 120),(R Z7307 u88 88),(R u15 Z764 15)⟩,⟨Z1783,(R (R Z5219 u20 20) u120 120),Z1783,Z1783⟩,⟨(R u113 Z2733 113),(R Z6046 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3538,Z6660,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,Z6713,(R u65 Z25 65)⟩,⟨Z948,(R (R (R Z4734 u20 20) u72 72) u76 76),(R Z7403 u88 88),Z948⟩,⟨Z1871,(R Z5266 u20 20),Z1871,Z1871⟩,⟨(R u102 Z2799 102),Z6088,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z6880,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z4879 u72 72) u103 103) u112 112),Z7585,(R Z1179 u88 88)⟩,⟨Z2144,Z5441,Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R Z6204 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4060 u22 22) u76 76),(R Z7082 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R (R Z4984 u76 76) u106 106),Z7852,Z1382⟩,⟨(R Z2369 u38 38),Z5707,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3224,(R Z6368 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z707,(R Z4341 u106 106),(R (R Z7207 u82 82) u88 88),Z707⟩,⟨Z1546,Z5127,Z1546,Z1546⟩,⟨(R u49 Z2595 49),Z5922,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3372,Z6535,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z6740,(R u65 Z62 65)⟩,⟨Z1016,(R Z4756 u72 72),(R Z7493 u88 88),Z1016⟩,⟨(R u102 Z1956 102),(R (R Z5309 u20 20) u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2884 u40 40),Z6118,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u102 Z291 102),Z3831,(R Z6915 u82 82),(R u102 Z291 102)⟩,⟨Z1277,(R Z4903 u72 72),Z7629,Z1277⟩,⟨(R u44 Z2193 44),(R (R Z5490 u106 106) u112 112),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3112,Z6234,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),(R Z4114 u76 76),Z7104,(R u79 Z556 79)⟩,⟨Z1425,(R Z5011 u76 76),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5749 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6399 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4470,(R Z7229 u82 82),(R u15 Z726 15)⟩,⟨Z1628,(R Z5172 u106 106),Z1628,Z1628⟩,⟨Z2645,Z5990,Z2645,Z2645⟩,⟨Z3452,Z6566,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z6793 u88 88),(R u65 Z116 65)⟩,⟨Z1058,(R (R Z4783 u20 20) u72 72),(R Z7516 u88 88),Z1058⟩,⟨(R Z1998 u40 40),(R Z5367 u22 22),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2955 113),Z6146,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z359,Z3880,Z6981,Z359⟩,⟨(R u26 Z1298 26),(R (R Z4924 u20 20) u76 76),Z7677,(R u26 Z1298 26)⟩,⟨(R u44 Z2255 44),(R Z5601 u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3152 127),Z6283,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4186,Z7126,(R u15 Z622 15)⟩,⟨Z1478,(R (R Z5047 u76 76) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z5838 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,Z6438,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4622 u103 103) u106 106),(R Z7256 u82 82),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5197 u20 20) u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6023,Z2700,Z2700⟩,⟨Z3496,Z6614,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3745,Z6825,(R u100 Z177 100)⟩,⟨(R Z1127 u82 82),(R Z4827 u72 72),(R Z7545 u88 88),(R Z1127 u82 82)⟩,⟨Z2121,(R (R Z5405 u22 22) u120 120),Z2121,Z2121⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6176 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4002 u72 72),(R Z7041 u82 82),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z4946 u22 22) u76 76),Z7747,Z1343⟩,⟨Z2342,Z5657,Z2342,Z2342⟩,⟨Z3199,Z6336,Z3199,Z3199⟩⟩,⟨⟨Z676,(R Z4251 u20 20),Z7167,Z676⟩,⟨(R u26 Z1506 26),(R Z5077 u22 22),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2544 49),Z5855,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6484,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z768 15),(R Z4670 u106 106),(R Z7311 u88 88),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),(R (R Z5240 u20 20) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6054,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3546,Z6670,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z6695,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4694 u112 112),Z7322,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5251 u20 20) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2764,Z6062,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z199 1),Z3759,Z6833,(R u1 Z199 1)⟩,⟨Z1141,(R Z4838 u72 72),(R Z7564 u88 88),Z1141⟩,⟨(R Z2131 u106 106),(R (R (R Z5412 u22 22) u112 112) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3019 63),(R Z6186 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,(R (R Z4034 u72 72) u112 112),(R Z7047 u82 82),Z455⟩,⟨Z1361,(R (R Z4951 u22 22) u76 76),Z7764,Z1361⟩,⟨Z2348,(R Z5687 u106 106),Z2348,Z2348⟩,⟨Z3209,(R Z6352 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z690,(R (R Z4282 u22 22) u103 103),Z7172,Z690⟩,⟨Z1516,Z5090,Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z5860 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z6495,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z6720,Z35⟩,⟨Z960,(R (R Z4740 u72 72) u76 76),Z7422,Z960⟩,⟨(R Z1894 u38 38),(R (R Z5292 u20 20) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),Z6095,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3799,Z6890,Z249⟩,⟨Z1192,(R (R Z4887 u72 72) u106 106),Z7594,Z1192⟩,⟨(R u44 Z2149 44),(R Z5450 u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3079 44),(R Z6219 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4075 u76 76),(R Z7087 u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1393,(R (R Z4995 u76 76) u106 106),Z1393,Z1393⟩,⟨(R u102 Z2382 102),(R (R Z5734 u106 106) u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3229,(R Z6380 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z713,(R Z4353 u112 112),(R (R Z7214 u82 82) u88 88),Z713⟩,⟨(R Z1552 u90 90),Z5136,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2609 49),Z5956,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,Z6546,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,Z6747,(R u65 Z70 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4766 u72 72),(R Z7501 u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5315 u22 22),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2921 49),Z6124,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R Z6949 u88 88),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R Z4909 u76 76),Z7639,(R Z1286 u90 90)⟩,⟨(R Z2237 u108 108),(R Z5496 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),Z6246,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u44 Z574 44),Z4130,Z7109,(R u44 Z574 44)⟩,⟨(R Z1442 u90 90),(R (R Z5036 u76 76) u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2510 49),(R (R Z5818 u103 103) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z6408,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4510,(R Z7237 u82 82),(R u15 Z737 15)⟩,⟨Z1645,(R Z5177 u106 106),Z1645,Z1645⟩,⟨(R (R Z2671 u20 20) u36 36),Z5996,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3460,Z6572,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R Z6804 u88 88),(R u65 Z128 65)⟩,⟨Z1072,(R (R (R Z4792 u22 22) u72 72) u106 106),(R Z7523 u88 88),Z1072⟩,⟨Z2084,(R Z5372 u22 22),Z2084,Z2084⟩,⟨Z2971,Z6156,Z2971,Z2971⟩⟩,⟨⟨(R Z378 u40 40),Z3885,Z6998,(R Z378 u40 40)⟩,⟨(R u26 Z1303 26),(R (R Z4931 u20 20) u76 76),Z7693,(R u26 Z1303 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5632 u106 106),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3164 127),(R Z6294 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4206 u20 20),Z7134,(R u79 Z645 79)⟩,⟨Z1490,(R (R Z5053 u76 76) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z6448,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4652 u106 106),(R Z7282 u82 82),(R u79 Z757 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5206 u20 20) u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),Z6032,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3506,Z6620,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z6702,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4714 u112 112),Z7352,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5256 u20 20),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6068,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,Z6842,(R u1 Z213 1)⟩,⟨Z1155,(R Z4847 u72 72),Z7568,Z1155⟩,⟨(R u44 Z2137 44),(R (R Z5416 u22 22) u120 120),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3037 63),(R Z6194 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4049 u76 76),(R Z7052 u82 82),(R u26 Z471 26)⟩,⟨Z1366,(R (R Z4959 u76 76) u106 106),Z7768,Z1366⟩,⟨Z2354,(R Z5692 u106 106),Z2354,Z2354⟩,⟨Z3215,(R Z6356 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z695,(R (R Z4298 u22 22) u112 112),(R Z7190 u82 82),Z695⟩,⟨Z1530,(R Z5099 u120 120),Z1530,Z1530⟩,⟨(R u113 Z2569 113),(R Z5867 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,Z6512,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z6731 u82 82),(R u1 Z39 1)⟩,⟨Z965,(R (R (R Z4747 u72 72) u76 76) u112 112),Z7445,Z965⟩,⟨(R u102 Z1906 102),(R (R Z5296 u20 20) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6102 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3813,Z6900,(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R Z4892 u72 72),Z7603,Z1235⟩,⟨Z2153,(R Z5457 u106 106),Z2153,Z2153⟩,⟨(R u44 Z3091 44),(R Z6224 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4093 u76 76) u106 106),(R Z7093 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1398 26),(R Z5001 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5739 u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3235 63),(R Z6390 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,Z4362,(R Z7218 u82 82),Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5143,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z5963 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,Z6556,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R Z6753 u82 82),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),(R (R Z4771 u20 20) u72 72),(R Z7506 u88 88),(R Z1045 u22 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5324 u22 22) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2932 49),Z6130,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3866,Z6959,(R u15 Z318 15)⟩,⟨(R u26 Z1291 26),(R Z4915 u76 76),Z7644,(R u26 Z1291 26)⟩,⟨(R u44 Z2243 44),(R (R Z5503 u112 112) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3125 63),Z6256,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4158 u103 103),Z7116,(R u44 Z583 44)⟩,⟨Z1447,(R (R Z5040 u76 76) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2516 49),(R (R Z5822 u103 103) u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),Z6415,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4527 u106 106),(R Z7245 u82 82),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),(R (R Z5187 u112 112) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2682,Z6008,Z2682,Z2682⟩,⟨Z3465,Z6588,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3725,Z6809,Z146⟩,⟨Z1111,(R (R Z4798 u22 22) u72 72),(R Z7529 u88 88),Z1111⟩,⟨Z2096,(R (R Z5398 u22 22) u106 106),Z2096,Z2096⟩,⟨(R u26 Z2981 26),Z6163,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3959 u112 112),Z7032,(R u1 Z415 1)⟩,⟨(R u26 Z1307 26),(R (R Z4935 u20 20) u76 76),Z7709,(R u26 Z1307 26)⟩,⟨Z2303,(R Z5636 u106 106),Z2303,Z2303⟩,⟨Z3177,Z6302,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R Z4234 u20 20),Z7144,(R u79 Z656 79)⟩,⟨Z1496,(R Z5062 u20 20),Z1496,Z1496⟩,⟨(R u113 Z2536 113),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),Z6458,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4660 u106 106) u112 112),(R Z7290 u82 82),(R u15 Z761 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5211 u20 20),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2727 113),Z6038,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,Z6627,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z6708,(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z4726 u120 120),(R Z7399 u88 88),(R Z938 u20 20)⟩,⟨(R u100 Z1860 100),(R Z5263 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2789 102),Z6080,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,Z6862,(R u65 Z227 65)⟩,⟨Z1174,(R Z4857 u72 72),Z7578,Z1174⟩,⟨Z2141,(R Z5436 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3051 127),(R Z6199 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4057 u22 22) u76 76),(R Z7068 u88 88),(R u26 Z476 26)⟩,⟨Z1375,(R Z4964 u76 76),Z7841,Z1375⟩,⟨Z2361,(R Z5703 u112 112),Z2361,Z2361⟩,⟨Z3221,(R Z6363 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z703,Z4318,(R (R Z7204 u82 82) u88 88),Z703⟩,⟨Z1540,(R Z5120 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2575 113),(R Z5872 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3355,Z6527,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z6737,(R u1 Z43 1)⟩,⟨Z1004,(R (R Z4751 u20 20) u72 72),(R Z7490 u88 88),Z1004⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5303 u20 20) u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2881,Z6108,Z2881,Z2881⟩⟩,⟨⟨(R u102 Z282 102),Z3826,(R Z6906 u82 82),(R u102 Z282 102)⟩,⟨Z1261,(R (R Z4899 u72 72) u112 112),Z7622,Z1261⟩,⟨Z2189,(R (R Z5481 u103 103) u106 106),Z2189,Z2189⟩,⟨Z3106,(R Z6230 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),(R Z4100 u76 76),Z7097,(R u79 Z550 79)⟩,⟨(R u26 Z1407 26),(R (R Z5008 u76 76) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5746,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6395 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z4446,(R Z7226 u82 82),Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5165 u103 103) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z5980,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z6562,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R Z6761 u82 82),(R u1 Z103 1)⟩,⟨Z1052,(R (R (R Z4780 u20 20) u72 72) u112 112),(R Z7511 u88 88),Z1052⟩,⟨(R u102 Z1969 102),(R (R Z5356 u22 22) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2947 113),Z6136,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3875,Z6969,(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1295 26),(R Z4920 u76 76),Z7650,(R u26 Z1295 26)⟩,⟨(R u44 Z2249 44),Z5508,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3137 63),Z6272,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4174 u112 112),Z7122,(R u15 Z619 15)⟩,⟨Z1469,(R (R Z5044 u76 76) u120 120),Z1469,Z1469⟩,⟨(R u49 Z2524 49),(R (R Z5833 u103 103) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z6428,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4542 u120 120),(R Z7253 u82 82),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2689 100),Z6019,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3491,Z6596,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3735,Z6817,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4807 u72 72),(R Z7537 u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2107,(R (R Z5402 u22 22) u106 106),Z2107,Z2107⟩,⟨Z2992,(R Z6170 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3986 u22 22) u72 72),(R Z7038 u82 82),(R u65 Z434 65)⟩,⟨(R u26 Z1311 26),(R (R Z4940 u22 22) u76 76),Z7730,(R u26 Z1311 26)⟩,⟨Z2319,(R Z5651 u120 120),Z2319,Z2319⟩,⟨Z3195,Z6314,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4242 u20 20) u120 120),Z7160,(R u79 Z660 79)⟩,⟨(R u26 Z1501 26),(R Z5071 u20 20),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2541,(R (R Z5851 u106 106) u120 120),Z2541,Z2541⟩,⟨(R u127 Z3297 127),Z6479,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4665 u106 106),(R Z7308 u88 88),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),(R Z5220 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6050,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,Z6663,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R Z6714 u82 82),(R u65 Z28 65)⟩,⟨Z949,(R (R (R Z4735 u22 22) u72 72) u76 76),(R Z7405 u88 88),Z949⟩,⟨Z1885,(R Z5267 u20 20),Z1885,Z1885⟩,⟨(R Z2801 u120 120),Z6090,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3793,Z6882,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R (R Z4883 u72 72) u106 106),Z7586,(R Z1180 u88 88)⟩,⟨Z2145,Z5442,Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R Z6210 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4062 u76 76),(R Z7083 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨Z1388,(R (R Z4987 u76 76) u112 112),Z1388,Z1388⟩,⟨(R Z2370 u38 38),(R (R Z5725 u103 103) u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3225,(R Z6370 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z708,(R Z4342 u106 106),(R (R Z7209 u82 82) u88 88),Z708⟩,⟨(R Z1547 u90 90),(R Z5131 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2596 49),Z5942,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3373,Z6536,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,Z6742,(R u65 Z63 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4757 u72 72),(R Z7495 u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1957 102),(R (R Z5310 u20 20) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2885 u40 40),Z6119,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u102 Z292 102),Z3832,(R Z6916 u82 82),(R u102 Z292 102)⟩,⟨Z1280,(R (R Z4904 u20 20) u76 76),Z7630,Z1280⟩,⟨(R u44 Z2197 44),(R (R Z5491 u106 106) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3115,Z6236,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),(R Z4116 u76 76),Z7105,(R u79 Z557 79)⟩,⟨Z1427,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1427,Z1427⟩,⟨(R u44 Z2466 44),(R Z5750 u120 120),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3249 127),(R Z6400 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4482 u103 103),(R Z7232 u82 82),(R u15 Z730 15)⟩,⟨Z1629,(R Z5173 u106 106),Z1629,Z1629⟩,⟨Z2647,Z5991,Z2647,Z2647⟩,⟨Z3454,Z6567,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R Z6794 u88 88),(R u65 Z117 65)⟩,⟨Z1063,(R (R Z4784 u22 22) u72 72),(R Z7518 u88 88),Z1063⟩,⟨(R Z1999 u40 40),(R Z5368 u22 22),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2956 113),Z6147,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z3881,Z6982,Z364⟩,⟨(R u26 Z1299 26),(R (R Z4925 u20 20) u76 76),Z7684,(R u26 Z1299 26)⟩,⟨(R u44 Z2258 44),(R Z5604 u112 112),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3153 127),Z6284,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4190 u20 20) u22 22),Z7127,(R u15 Z630 15)⟩,⟨Z1479,(R Z5049 u76 76),Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),Z6440,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4634 u103 103) u112 112),(R Z7262 u82 82),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5200 u20 20) u22 22) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),Z6027,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3498,Z6615,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3746,Z6827,(R u100 Z183 100)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z4831 u72 72) u106 106),(R Z7553 u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2122,(R Z5406 u22 22),Z2122,Z2122⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6178 u82 82) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4006 u72 72),(R Z7042 u82 82),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z4947 u22 22) u76 76),Z7755,Z1344⟩,⟨Z2343,(R Z5659 u112 112),Z2343,Z2343⟩,⟨Z3200,Z6338,Z3200,Z3200⟩⟩,⟨⟨Z679,(R Z4254 u22 22),Z7168,Z679⟩,⟨(R u26 Z1507 26),(R (R Z5081 u22 22) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2545 49),Z5856,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,Z6488,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z787 79),(R Z4680 u112 112),(R Z7312 u88 88),(R u79 Z787 79)⟩,⟨Z1791,(R (R Z5243 u20 20) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2745 113),Z6056,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3547,Z6672,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35934 ok35934)
