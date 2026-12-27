import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s38915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056383) (lf 8560054943508725055508) (lf 57349)) (node (lf 188431) (lf 1116971880478507024) (lf 8560199085085080240196) (lf 188431)) (node (lf 1630279) (lf 138546787287084) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 1004410480989077554) (lf 2007269) (lf 2007269))) (node (node (lf 13490004101) (lf 3522847) (lf 8117333095634495160358) (lf 13490004101)) (node (lf 129204361715851) (lf 1080949679992438812) (lf 1098999263142969436) (lf 129204361715851)) (node (lf 8634058123378647646346) (lf 9150512901047276126260) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 59930564993069) (lf 5460866824533992112136) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1224988445433233416) (lf 3408207) (lf 9002893906963499352106) (lf 1224988445433233416)) (node (lf 11363716799950966136882) (lf 102258474057768) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327135158293) (lf 981890277923520576) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 74774038937608) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416376969) (lf 3219847) (lf 108863999754296) (lf 12416376969)) (node (lf 1126004372998078618) (lf 1135024762163740712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675162) (lf 860278797419986952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 7305739392490930634764) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 873778601320824964) (lf 8657969217) (lf 9002839851673342902292) (lf 873778601320824964)) (node (lf 2214830097) (lf 9297978747454954586128) (lf 972885278900027460) (lf 2214830097)) (node (lf 1646665) (lf 7527172397661583638574) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 122607895412792) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 11140562982) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 9297969746852769595420) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 6567707497755597504520) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 3359067) (lf 828760191998033970) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 864790088797028392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788998) (lf 963880277192114248) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1135043461982863588) (lf 9002920909869565952008) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 972878685320429704) (lf 918820090991370268) (lf 972878681830260792) (lf 972878685320429704)) (node (lf 35738221912093) (lf 98961684070444) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389369885) (lf 1004410478438940684) (lf 8389369885) (lf 8389369885)) (node (lf 8255266907) (lf 107761535320076) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 882786898073387028) (lf 13221666949)) (node (lf 1474692) (lf 1080943082922999824) (lf 13556875338) (lf 1474692)) (node (lf 128107668906183) (lf 9297978767246163886132) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205487820872) (lf 1004421477313478724) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112709673787531) (lf 3178809) (lf 120957419880486) (lf 112709673787531)) (node (lf 131954281660560) (lf 7896071240443822080028) (lf 131954281660560) (lf 131954281660560)) (node (lf 999912930287337614) (lf 9298276005921082507318) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 747672312182259720) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 3342691) (lf 882803390747803698) (lf 46732801187861)) (node (lf 35737953558581) (lf 900822184887795752) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1080976068271833164) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 666609714691473420) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 1135006070465912884) (lf 13288128572) (lf 14698373275)) (node (lf 1564847) (lf 981886979388424236) (lf 1564847) (lf 1564847)) (node (lf 193522637176920) (lf 1099000914557960212) (lf 193522637176920) (lf 193522637176920)) (node (lf 70926889558077) (lf 9002920912068589207564) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13356032135) (lf 3522833) (lf 8560235087493820203028) (lf 13356032135)) (node (lf 126456052433063) (lf 927827290380107804) (lf 15570141288) (lf 126456052433063)) (node (lf 58829979639883) (lf 900818887158333492) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976939) (lf 14966997074) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301739535) (lf 3195205) (lf 101166478721066) (lf 5301739535)) (node (lf 133603213631667) (lf 9150503880653881835548) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 1080966172667183162) (lf 120410953375891) (lf 120410953375891)) (node (lf 111830139851395719213236274) (lf 801715507710803976) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691175955) (lf 3539313) (lf 882806686598266936) (lf 3691175955)) (node (lf 12953526453) (lf 1135017065582231592) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 1117010363385823316) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 8560036924712169029644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230805) (lf 819734300642836496) (lf 1044956066809086012) (lf 121506572230805)) (node (lf 1630403) (lf 963880277192015916) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 105014501408806) (lf 1925351) (lf 1925351)) (node (lf 140754468896988) (lf 9003056020057410568204) (lf 140754468896988) (lf 140754468896988))))) (node (node (node (node (lf 548869) (lf 1958079) (lf 7231925398996240449556) (lf 548869)) (node (lf 1319055) (lf 6862999522521609830416) (lf 118760409858116) (lf 1319055)) (node (lf 118211393167559) (lf 1080983764853276716) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 1004423675128807474) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885787659) (lf 3309863) (lf 97867675353126) (lf 2885787659)) (node (lf 128655344099466) (lf 7527055294175667142684) (lf 128655344099466) (lf 128655344099466)) (node (lf 59928551710789) (lf 1080962874132299828) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 6789032397843495747592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956877) (lf 3539279) (lf 115460130095146) (lf 9731956877)) (node (lf 12148170901) (lf 113254932512808) (lf 12148170901) (lf 12148170901)) (node (lf 64327403610181) (lf 9298140903429819285568) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187077582389332) (lf 107761266884616) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14563942549) (lf 3506557) (lf 8117477220718175928376) (lf 14563942549)) (node (lf 35738222026797) (lf 1117024657037197352) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869909) (lf 122604673794056) (lf 6241869909) (lf 6241869909)) (node (lf 136904835801273) (lf 9002839847275296391180) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630585349) (lf 17249050817) (lf 972858889278554132) (lf 4630585349)) (node (lf 270353) (lf 9297996761853464100880) (lf 9003002007648207601732) (lf 270353)) (node (lf 57730333745223) (lf 927837186387722286) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 122609103093820) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3506479) (lf 91266713354278) (lf 15944059559941)) (node (lf 11745419407) (lf 819740899725983772) (lf 11745419407) (lf 11745419407)) (node (lf 990904631520952460) (lf 9298023804341949300790) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927727) (lf 81372987424776) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 3375457) (lf 891810587452342322) (lf 10403094675)) (node (lf 135802102669491) (lf 98961684070440) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419007622332438) (lf 1135017065582329928) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1135041812513980596) (lf 9127690248) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3959660571) (lf 131948912074792) (lf 1044936275868319800) (lf 3959660571)) (node (lf 68723570810925) (lf 1135006070465789996) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733389981) (lf 1004423672578670604) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599019) (lf 8560172032700990390284) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1543577607) (lf 3260681) (lf 111060607123476) (lf 1543577607)) (node (lf 15302295684) (lf 9298140877041540218896) (lf 9003056054142271029322) (lf 15302295684)) (node (lf 119310502109321) (lf 837768492375031860) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 1004413780866187334) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479126669) (lf 3178813) (lf 9002956955159259398182) (lf 112710479126669)) (node (lf 32439284441139) (lf 7527172387765978988572) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 8043645209526441345082) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 7231889363602151653384) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981059645083369476) (lf 3309929) (lf 115460666966066) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 1135009369000722472) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901719) (lf 9298140910026889052236) (lf 8120901719) (lf 8120901719)) (node (lf 16577650871) (lf 81373255860236) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 702640709660016656) (lf 1098987168514752572) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 900825483422728236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 193522637144096) (lf 1004403883113906214) (lf 193522637144096) (lf 193522637144096)) (node (lf 68726792364093) (lf 127552744914956) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 22541129293829) (lf 3227925) (lf 9002983966861419020308) (lf 22541129293829)) (node (lf 57728185999399) (lf 1134992876326158364) (lf 9002984000946279481426) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 9150485879449511854132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 15571083368) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745239183) (lf 3342661) (lf 11408998442) (lf 11745239183)) (node (lf 1089973376486105234) (lf 963856087936303132) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1089988771729391762) (lf 9298239979323086733370) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 101164197019656) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237139) (lf 3228021) (lf 990893079265771576) (lf 1237139)) (node (lf 1116998273120780468) (lf 1135019264605519912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12765696388745191374874) (lf 1135026961187029076) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 113643749955257345633878072) (lf 7305676342096147333132) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506840682637) (lf 79170474672144) (lf 1099005860212703292) (lf 121506840682637)) (node (lf 46734412161093) (lf 1135017065582231596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1089999768121016514) (lf 1004403883382341674) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1007735) (lf 747678906030800916) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 8560090972305744085012) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 7896017190651223769104) (lf 134153572876356) (lf 1269903)) (node (lf 118210990497927) (lf 1135039055815114796) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1099000916571226162) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3522857) (lf 7231952430489609371686) (lf 10403029131)) (node (lf 59926403964941) (lf 7084360458003596869660) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 9150548929844295155764) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630956) (lf 7453115184498247565320) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805715081) (lf 3391829) (lf 134151828045866) (lf 10805715081)) (node (lf 16443187381) (lf 131948911886376) (lf 16443187381) (lf 16443187381)) (node (lf 51132995510293) (lf 7600977402648716738632) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187076642734132) (lf 8560172030501967134728) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416458889) (lf 3408255) (lf 120958627840056) (lf 12416458889)) (node (lf 33539064504349) (lf 864786790262095916) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605909) (lf 1004418174752014344) (lf 68725718605909) (lf 68725718605909)) (node (lf 9187586568371679461560) (lf 945832893065166860) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9463472261) (lf 1157563659344281792) (lf 1098959680723976212) (lf 9463472261)) (node (lf 12953329821) (lf 8855337954478412857360) (lf 118760544075846) (lf 12953329821)) (node (lf 48933166948361) (lf 1116988373153251374) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 122610311200828) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740957888517) (lf 3277107) (lf 7748515307749944885286) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 7527109337371195686940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960037978252) (lf 9150485880549023481910) (lf 120960037978252) (lf 120960037978252)) (node (lf 16175194319) (lf 666607518889443336) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 3490145) (lf 1044932977064640562) (lf 14161207443)) (node (lf 135801968418983) (lf 864791188308672552) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 9298140907827865796680) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 972852293551194120) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 131948912074796) (lf 909834881834975292) (lf 10537361555)) (node (lf 95509714830349899516968988) (lf 100061195714604) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 121510666272924) (lf 1004393986301149204) (lf 121510666272924) (lf 121510666272924)) (node (lf 16846315707) (lf 108861046964236) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 115458653700116) (lf 9597689991)) (node (lf 56628540153895) (lf 85764860084252) (lf 14093746258) (lf 56628540153895)) (node (lf 972888033719779464) (lf 9297996781644673400884) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835899593) (lf 1004423676470984774) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3375425) (lf 1044926380263669798) (lf 918813498284261508)) (node (lf 92487031301390908245950482) (lf 8855337961075482624028) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026200147) (lf 7527172404258653405242) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194345) (lf 8560054936911655288840) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147925139) (lf 3309933) (lf 11946262578) (lf 12147925139)) (node (lf 66524279119913) (lf 1080969471201902632) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 1080977167783460942) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440295513) (lf 9002677717688710758412) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 51129237020685) (lf 7379400270195359711248) (lf 15570108476) (lf 51129237020685)) (node (lf 17248559289) (lf 963875879145439276) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 1004410480183771174) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 8117540246923703418892) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9740205138888510980100) (lf 3375389) (lf 1044916484659019796) (lf 9740205138888510980100)) (node (lf 1333122668064743432) (lf 837755296490553372) (lf 1098993765584830546) (lf 1333122668064743432)) (node (lf 129207314784459) (lf 8043699249423435006004) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 1004423677276291154) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3424585) (lf 7305793452179133595690) (lf 11745222791)) (node (lf 64325255864371) (lf 1134992876326518812) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369477) (lf 8855337980866691924032) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 828737105475076104) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 3252619) (lf 7453367412465659838520) (lf 12282159251)) (node (lf 33539064422427) (lf 1135020364117164072) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439131) (lf 9298140915524447191126) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456473) (lf 9002776796880513089548) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990879889489084564) (lf 810727101253910544) (lf 7748524331441874059332) (lf 990879889489084564)) (node (lf 97926681115941660810297348) (lf 1135019264605519916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 14966669354) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 7969741118750436147220) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1597573) (lf 8658034801) (lf 7231952420594004721684) (lf 1597573)) (node (lf 1564823) (lf 9297969740255699828752) (lf 945863681135755332) (lf 1564823)) (node (lf 7896134315035445444742) (lf 9297969756748374245422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 1004413779926663224) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3309867) (lf 8560118003799113007142) (lf 13624270987)) (node (lf 1351139265865949196) (lf 810733700471226396) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 59929625468941) (lf 9298140896832749518900) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623227781164) (lf 8117197971152999383048) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1812111379) (lf 3424599) (lf 9002983978956046925866) (lf 1812111379)) (node (lf 1499191) (lf 95663149137960) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 9298077857433082495048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028069) (lf 7969885227341442498568) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 828750302433935496) (lf 1134986279256350736) (lf 8117513249515194957880) (lf 828750302433935496)) (node (lf 68723570860061) (lf 819754091852234796) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369941) (lf 860278797688422412) (lf 8389369941) (lf 8389369941)) (node (lf 8389615723) (lf 76973062193164) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7748515297854340235284) (lf 10000375941)) (node (lf 319523) (lf 8855355968876922372112) (lf 8560262136579375169606) (lf 319523)) (node (lf 12101532535098123517960) (lf 7527091336166825705524) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642313) (lf 909834881834975295) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 9002893904764476096550) (lf 81000834017446539126980612)) (node (lf 16174817425) (lf 9297996768450533867548) (lf 16174817425) (lf 16174817425)) (node (lf 1504262753983447054) (lf 1080963973643927606) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16040911055) (lf 7231871349203642138632) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 107764085456946) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1080963973643681832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 927853679062138956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 1098953083654602760) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 95663149137955) (lf 990899676335603772) (lf 12550627475)) (node (lf 516143) (lf 864793387331960876) (lf 516143) (lf 516143)) (node (lf 138553297830044) (lf 1004410478975811604) (lf 138553297830044) (lf 138553297830044)) (node (lf 2072701) (lf 111060070252556) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 9932996628) (lf 11208351879)) (node (lf 100617059360903) (lf 837755296490520604) (lf 134154915053656) (lf 100617059360903)) (node (lf 1044953874296242312) (lf 7896071253637961613364) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1117020816129425608) (lf 1004418179181199434) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1171471) (lf 3506497) (lf 97867943788586) (lf 1171471)) (node (lf 133602945179827) (lf 918820091528314908) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438002440724053245970) (lf 918836584202731578) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 801715504489578504) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147925125) (lf 3441009) (lf 9002956961756329164850) (lf 12147925125)) (node (lf 12416639157) (lf 927851479636181032) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9298140911126400680014) (lf 14564384969) (lf 14564384969)) (node (lf 66528306077753) (lf 7231871351402665394188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127537679366701088780) (lf 9150287701274697891856) (lf 1098993765584617532) (lf 85837127537679366701088780)) (node (lf 581699) (lf 1135012667535654956) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1004418176765280294) (lf 1892581) (lf 1892581)) (node (lf 140754468946164) (lf 8560280119092047478796) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 9740205152083120300036) (lf 3522845) (lf 765703200144965670) (lf 9740205152083120300036)) (node (lf 90068884532266470469812234) (lf 927827290380140572) (lf 9003056061838852423768) (lf 90068884532266470469812234)) (node (lf 120410416439435) (lf 927840484922605620) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 1099000919121363032) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 3293515) (lf 7969876238833885413418) (lf 1187857)) (node (lf 33538930286613) (lf 9298275991627431346204) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045651) (lf 9150503900445091135552) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867123) (lf 9127297032) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905047) (lf 3449251) (lf 8117450199120411656248) (lf 14429905047)) (node (lf 138001260109995) (lf 136347495596072) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855771) (lf 122606687084582) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283609) (lf 97865930522636) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 270359) (lf 918813493921415184) (lf 891820485607211076) (lf 270359)) (node (lf 1026932878649893058) (lf 117653516222508) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 1099000916034355242) (lf 16443580645) (lf 16443580645)) (node (lf 2105535) (lf 6567806583544469602324) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 90117) (lf 2023663) (lf 765693307761541140) (lf 90117)) (node (lf 10551816850932691550222) (lf 1134986279256424464) (lf 909834884116725828) (lf 10551816850932691550222)) (node (lf 47834058006599) (lf 1080981565829988396) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876165) (lf 1004411580500721714) (lf 1876165) (lf 1876165))) (node (node (lf 13490069641) (lf 3162407) (lf 8560054953404329705510) (lf 13490069641)) (node (lf 102266259726474) (lf 1116978477548273692) (lf 1099005860212736104) (lf 102266259726474)) (node (lf 8634058124478159274122) (lf 9298086853637220974644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 6124949611188743929864) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971784716) (lf 3440975) (lf 108863060230186) (lf 1224996691971784716)) (node (lf 12416622771) (lf 105557411594280) (lf 12416622771) (lf 12416622771)) (node (lf 51133264076869) (lf 1080969471202066496) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306044981) (lf 1098953083654209544) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14563860617) (lf 3309947) (lf 8560181064089500958776) (lf 14563860617)) (node (lf 1126004372998013082) (lf 1080983764853276712) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029609626) (lf 1004393985495842824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185305) (lf 101164465455116) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1089541) (lf 1056833) (lf 882786895388966932) (lf 1089541)) (node (lf 4362346525) (lf 837748701165731856) (lf 9002983993249698086980) (lf 4362346525)) (node (lf 48933166964805) (lf 900815588623450158) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 1099000916973879352) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3506477) (lf 972868784883204134) (lf 1155085)) (node (lf 11745452199) (lf 7084369465202851627036) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849485) (lf 7527136373262611120182) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 666607515668217864) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 3391835) (lf 8117396152626348228658) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 900818886352863272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617969311018801217558) (lf 981894675970031688) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9298276040563618513076) (lf 115457848393736) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 972878685320413320) (lf 2953117731) (lf 8560280143281303289912) (lf 972878685320413320)) (node (lf 68723839311917) (lf 963869282075574316) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718556701) (lf 1004411577950584844) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 7748515293456293724172) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1613957) (lf 3350935) (lf 9002893894868871446548) (lf 1613957)) (node (lf 1867956) (lf 1116971880478834704) (lf 134153975529546) (lf 1867956)) (node (lf 119310502125705) (lf 7084387492795500675124) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807456308923179341512744) (lf 1004423676336767044) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112710479093899) (lf 3326265) (lf 127554489745446) (lf 112710479093899)) (node (lf 131954281660560) (lf 8855301932278463594524) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998050958) (lf 7379562422871689527354) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 9002758780282980319240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836931262867980292) (lf 3178857) (lf 108863597101106) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 102260219002920) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 1117004865827668044) (lf 5973401685) (lf 5973401685)) (node (lf 16577880247) (lf 7231790286609372577804) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 1135019264605519907) (lf 972886377069330492) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1080966172666970156) (lf 1581121) (lf 1581121)) (node (lf 193520221224992) (lf 860285396503117862) (lf 193520221224992) (lf 193520221224992)) (node (lf 68727329366109) (lf 115458116829196) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 7305658333200028598407) (lf 3522835) (lf 9002956945263654748180) (lf 7305658333200028598407)) (node (lf 126455515504774) (lf 85767544438812) (lf 134155988795496) (lf 126455515504774)) (node (lf 58829174300683) (lf 7896107282434980642868) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255283307) (lf 14967046232) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301985295) (lf 3227973) (lf 7969822195638356869162) (lf 5301985295)) (node (lf 837769598330101906) (lf 9298077833243826683932) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 133605092909203) (lf 1135009369000935482) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 9002812823478508863496) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 3424627) (lf 891813885987225656) (lf 5838659603)) (node (lf 136902151184565) (lf 112155823800360) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398278219) (lf 1135024762163740756) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950812216) (lf 747674511205515276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230797) (lf 864770297587630096) (lf 120953527566396) (lf 121506572230797)) (node (lf 1663171) (lf 981894675969933356) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 122606687453222) (lf 1990887) (lf 1990887)) (node (lf 1056891) (lf 1098955282677858316) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 155655) (lf 1827007) (lf 7453286327881157722132) (lf 155655)) (node (lf 1564833) (lf 7379508356586416799760) (lf 120959433146436) (lf 1564833)) (node (lf 127007486189767) (lf 1117012562409111596) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274567) (lf 97863783145522) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033271307) (lf 3326247) (lf 8560090982201348735014) (lf 5033271307)) (node (lf 1053944579064422538) (lf 783712102706954268) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 42336231399437) (lf 1116991671688134708) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 630578718649188360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 3162451) (lf 120957688315946) (lf 9731956873)) (node (lf 16443154611) (lf 5637505064) (lf 16443154611) (lf 16443154611)) (node (lf 48933972254741) (lf 9150666030031676768320) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389300) (lf 7748515291257270468616) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12416360585) (lf 3539325) (lf 909828287046959160) (lf 12416360585)) (node (lf 35738222026781) (lf 1135039055815114792) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869901) (lf 1004411577682149384) (lf 6241869901) (lf 6241869901)) (node (lf 9445854497302812360920) (lf 882782497342455820) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1409392645) (lf 17249018097) (lf 990873288056471572) (lf 1409392645)) (node (lf 532513) (lf 7379562399781945344016) (lf 1044942872938086468) (lf 532513)) (node (lf 48933166964745) (lf 963865983540953134) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 516156) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3522863) (lf 1098969576328626214) (lf 24740957921293)) (node (lf 16040452263) (lf 9150404801462079504412) (lf 16040452263) (lf 16040452263)) (node (lf 112713499443340) (lf 7527172402059630149686) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449731119) (lf 7748299118475156291592) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 3408225) (lf 11945869362) (lf 12013707411)) (node (lf 101717107859607) (lf 1080962874132037672) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 9150548940839411433544) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982748852) (lf 134149546344456) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6107144219) (lf 136347495235619) (lf 9003056044246666379320) (lf 6107144219)) (node (lf 68723570810909) (lf 864791188308672556) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 122604942622732) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 882782500026875916) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 8117477200926966628372) (lf 2617319431)) (node (lf 1368103) (lf 9150666003643397701648) (lf 1098989367538319434) (lf 1368103)) (node (lf 128106595131529) (lf 8043618184630142189620) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 14966898758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479093893) (lf 3244349) (lf 8560262118987189125158) (lf 112710479093893)) (node (lf 30240126951443) (lf 900805693018800156) (lf 30240126951443) (lf 30240126951443)) (node (lf 50033618231379) (lf 8855301948771138011194) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723052) (lf 7305676339897124077576) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 118759201898546) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 900825483422728232) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 9150666036628746534988) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150697582724241866934) (lf 7748299120674179547148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537319477269) (lf 6641530507245635469328) (lf 14093533244) (lf 33537319477269)) (node (lf 11806492703664705601568) (lf 918839882200645676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 105014501015590) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 9396125708) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 40133315338245) (lf 3277077) (lf 8560280123490093989908) (lf 40133315338245)) (node (lf 57727112241161) (lf 783712100156801052) (lf 9003002015344788996178) (lf 57727112241161)) (node (lf 120410416455883) (lf 9298059832039456702516) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 1826924) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3162439) (lf 972870983906459690) (lf 13892722831)) (node (lf 1089973376620322962) (lf 981870486714220572) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1089990970752647314) (lf 9298276008120105762874) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 7748461248061741924360) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237127) (lf 3277173) (lf 1044936275599523896) (lf 1237127)) (node (lf 1531963) (lf 113255335444520) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 1117024657037197396) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905775554793) (lf 93467883945996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506572181645) (lf 1080943082922639376) (lf 134148204101692) (lf 121506572181645)) (node (lf 97926681115943860034904130) (lf 112155823800364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 122606955495466) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 7231871355800711905300) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1106053) (lf 8658067569) (lf 801722104780570644) (lf 1106053)) (node (lf 1564827) (lf 8043591143241168617488) (lf 7969939303522319876164) (lf 1564827)) (node (lf 127007083520135) (lf 1135043453861691436) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 122607895019576) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3162411) (lf 7305739406784581795878) (lf 11476770955)) (node (lf 59927477723149) (lf 7379508363183486566428) (lf 59927477723149) (lf 59927477723149)) (node (lf 59929625468997) (lf 9298122882434240004148) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016382146554406048989228) (lf 76974940848136) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 720655664502898824) (lf 3424597) (lf 9002956957358282653738) (lf 720655664502898824)) (node (lf 134702591025301) (lf 136347495268392) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045589) (lf 918844280784126024) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 882780301003620360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14563942537) (lf 3441023) (lf 127555697705016) (lf 14563942537)) (node (lf 68723570860085) (lf 900815587817930796) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294557) (lf 1004423672310235144) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302006923448) (lf 972854491232043020) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 1319057) (lf 9150485859658302554128) (lf 127556637229126) (lf 1319057)) (node (lf 57729259970569) (lf 1135002771931168814) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 14966161468) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42334217805837) (lf 3309875) (lf 7969876236634862157862) (lf 42334217805837)) (node (lf 12953444497) (lf 837755298235498524) (lf 12953444497) (lf 12953444497)) (node (lf 1695823) (lf 9298059833138968330294) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 3514795) (lf 97863783120946) (lf 12013756563)) (node (lf 135801968418967) (lf 900819985864507432) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 9150666034429723279432) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 9003001974662858768392) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361547) (lf 136347495268387) (lf 13153894460) (lf 10537361547)) (node (lf 532543) (lf 1080963973643681836) (lf 532543) (lf 532543)) (node (lf 138553297944732) (lf 1004400583371014164) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250203) (lf 8560181039900245147660) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10134560903) (lf 3260685) (lf 118757188632596) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 783712100156768284) (lf 134154512400466) (lf 88858040197222780681601030)) (node (lf 1044945627757707400) (lf 7379562419573154644020) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 122608834936902) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918820095555379338) (lf 3408193) (lf 1098969576329019430) (lf 918820095555379338)) (node (lf 92487031319405306755432466) (lf 9150485866255372320796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033483997203) (lf 900822185693216826) (lf 50033483997203) (lf 50033483997203)) (node (lf 17248952553) (lf 765686710691774472) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516339626131) (lf 3342701) (lf 134152364916786) (lf 99516339626131)) (node (lf 66524816023593) (lf 1116998268757737512) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901705) (lf 1117005965339295822) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295481) (lf 6272640659568023879692) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51131384569877) (lf 7526974222785304559632) (lf 884796) (lf 51131384569877)) (node (lf 17248559265) (lf 981890277923356716) (lf 17248559265) (lf 17248559265)) (node (lf 843843) (lf 1004411579695415334) (lf 843843) (lf 843843)) (node (lf 139105067245789) (lf 8560262104693537964044) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 79791760605864921497911300) (lf 3391773) (lf 9003056024455457079316) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 864776894657429532) (lf 8560280160873489334360) (lf 1400875)) (node (lf 120410282221707) (lf 8855355988668131672116) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 122609640243282) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3457353) (lf 7453367404769078444074) (lf 13892706439)) (node (lf 33538661834773) (lf 9298140883638609985564) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610195) (lf 9150485886046581620800) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 9002839845076273135624) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 3277175) (lf 107764488110136) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 117653516222504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 9150666042126304673878) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 801717703512834060) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990879889489084556) (lf 819734300642869264) (lf 7969885260326791331908) (lf 990879889489084556)) (node (lf 97926681115943859833552900) (lf 113255335444524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1004418177033715754) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 8117315071340380995604) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138823) (lf 1056889) (lf 101165002326036) (lf 1138823)) (node (lf 1826967) (lf 7084369458605781860368) (lf 9002956971651933814852) (lf 1826967)) (node (lf 8486430125394151096454) (lf 819750795330633774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 14966784056) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3326251) (lf 828753598149492774) (lf 11476885643)) (node (lf 1433647) (lf 8043591149838238384156) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 9150666023434607001652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3490135) (lf 1044928579286925354) (lf 3422724115)) (node (lf 31339772796967) (lf 1116988373152940072) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 927851480038883400) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 891787500258377736) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972865490509791368) (lf 85764860043292) (lf 8560235107285029503032) (lf 972865490509791368)) (node (lf 35738221977645) (lf 837768490630152236) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241820701) (lf 1004393985764278284) (lf 6241820701) (lf 6241820701)) (node (lf 8389615707) (lf 1098955282677465100) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1155205) (lf 3285391) (lf 7969876226739257507860) (lf 1155205)) (node (lf 352291) (lf 9150503874056812068880) (lf 1044943972449714246) (lf 352291)) (node (lf 119310502125765) (lf 819754093865517108) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 1004413780731969604) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136196747268) (lf 3424567) (lf 108862791794726) (lf 81000834017453136196747268)) (node (lf 12886327440) (lf 7379562406379015110684) (lf 12886327440) (lf 12886327440)) (node (lf 131405532717255) (lf 1116992771199762486) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 91268592222216) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 3228003) (lf 7748515314347014651954) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1116992771199516712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 8043708269816829296716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 95663149309998) (lf 1044942872669356092) (lf 14698111123)) (node (lf 1581247) (lf 900822184887795756) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 7969903243938975268876) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 134150351650836) (lf 13355835527)) (node (lf 127005875364007) (lf 864776894657396764) (lf 127558113624156) (lf 127005875364007)) (node (lf 1663051) (lf 9150449850652492824628) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 1004421477716131914) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1140973579) (lf 3522881) (lf 8560090984400371990570) (lf 1140973579)) (node (lf 102816485367955) (lf 7896125283639350624284) (lf 102816485367955) (lf 102816485367955)) (node (lf 102158438020455122562727954) (lf 9298077849736501100602) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 7231925392399170682888) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626117) (lf 3457393) (lf 972875383295377458) (lf 99516339626117)) (node (lf 136901614297269) (lf 109956800512040) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885015) (lf 9298276019115222040654) (lf 16711885015) (lf 16711885015)) (node (lf 66528305946681) (lf 7305658327697637818380) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280084) (lf 9297861653864642740240) (lf 1044953867785797692) (lf 85837127663781805736280084)) (node (lf 614467) (lf 918844280247222316) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1004421475300212774) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975708) (lf 990868891083964428) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9731907719) (lf 3440927) (lf 7231889380094826070054) (lf 9731907719)) (node (lf 90068884532267569981440010) (lf 85767544471580) (lf 1098997064119713880) (lf 90068884532267569981440010)) (node (lf 8634058124478226456770) (lf 7896134304032744914996) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722712141) (lf 122610311331932) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9346855575561) (lf 3342667) (lf 8117450191423830261802) (lf 9346855575561)) (node (lf 64325524332597) (lf 95660598984744) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995624981) (lf 9298077853035035983936) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306159669) (lf 972852292208787464) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10134659209) (lf 3506553) (lf 8560172056890246201400) (lf 10134659209)) (node (lf 138001260044443) (lf 138546787287080) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 122608834625599) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 8560090967907697573900) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270351) (lf 79170474704912) (lf 111063828348996) (lf 270351)) (node (lf 918844288368394372) (lf 119852807913516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241477) (lf 1004403883919212594) (lf 15638241477) (lf 15638241477)) (node (lf 2056439) (lf 7231889370199221420052) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 155653) (lf 2023647) (lf 6789203541226405904404) (lf 155653)) (node (lf 1319067) (lf 783705505637187600) (lf 9002920942854914785348) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1117010363385823276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 14966734898) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3211559) (lf 9002776811174164250662) (lf 900799099506311300)) (node (lf 128655344124075) (lf 1134992876326191132) (lf 128655344124075) (lf 128655344124075)) (node (lf 1679437) (lf 963869282075836468) (lf 1679437) (lf 1679437)) (node (lf 62129722662957) (lf 6272523563778688778248) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1224996691971784712) (lf 3457359) (lf 8560181056392919564330) (lf 1224996691971784712)) (node (lf 101716973740181) (lf 109955994976296) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672078421) (lf 1116998268757901376) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305913909) (lf 7305793433487435923464) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14564139159) (lf 3391869) (lf 891813888537444408) (lf 14564139159)) (node (lf 9224227823600260169882) (lf 1117012562409111592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1004396184519131144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 7969822179145682452492) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 872488965) (lf 17249050873) (lf 891794094777925652) (lf 872488965)) (node (lf 270365) (lf 8855274904083629555728) (lf 8560280149878373056580) (lf 270365)) (node (lf 57729259987013) (lf 9298059828740921819182) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 122608700391484) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559947) (lf 3359023) (lf 990883183661121574) (lf 15944059559947)) (node (lf 11745452175) (lf 7379517370382741323804) (lf 11745452175) (lf 11745452175)) (node (lf 121509793800333) (lf 864791189650931766) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 7231790284410349322248) (lf 7449960527) (lf 7449960527))) (node (node (lf 82814444134824463330082835) (lf 3490139) (lf 9002839868166017318962) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 918833285130780712) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788950) (lf 1080973869248577608) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135043461982863540) (lf 118756383326216) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1269787) (lf 4496654376) (lf 990893080339775544) (lf 1269787)) (node (lf 68723839311901) (lf 1080962874132037676) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718491165) (lf 14966423564) (lf 68725718491165) (lf 68725718491165)) (node (lf 114248065300118170422165562) (lf 7969876222341210996748) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 1105927) (lf 3178761) (lf 108861583835156) (lf 1105927)) (node (lf 1867908) (lf 1134986279256752144) (lf 972888577434910794) (lf 1867908)) (node (lf 128106595147913) (lf 7379535397975390371892) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 122608700719172) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 86321394720901) (lf 3359035) (lf 11140956198) (lf 86321394720901)) (node (lf 16107700368) (lf 9150449837458353291292) (lf 16107700368) (lf 16107700368)) (node (lf 1071978770998018190) (lf 7527136375461634375738) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186217) (lf 6789167505832317108232) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182981046450943836164) (lf 3211625) (lf 891810590002561074) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 1080966172666970152) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 1135019264605585484) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 7305577262904345001996) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 136347495596067) (lf 1044943972181000252) (lf 1286173)) (node (lf 11806208975238779568160) (lf 1116994970222805036) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585337443753328672) (lf 1004400584578973734) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 68727329366077) (lf 118756651761676) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1122313) (lf 3178773) (lf 8560262109091584475156) (lf 1122313)) (node (lf 126456052375686) (lf 1080949679992406044) (lf 16375513196) (lf 126456052375686)) (node (lf 99740291179273090748661770) (lf 8043681235024925491252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 14765514844) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3260741) (lf 882798990016872490) (lf 9731956875)) (node (lf 1089973376620331187) (lf 927827290783072284) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1089990970954113218) (lf 9150566947541339553850) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 828737102253850632) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838659591) (lf 3178869) (lf 12348522552) (lf 5838659591)) (node (lf 16711622837) (lf 1080976068271767592) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978123) (lf 1080983764853276756) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643491687329514818043960) (lf 6567806579146423091212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521223348365) (lf 900799095143464976) (lf 1098999263142838332) (lf 88521223348365)) (node (lf 1728707) (lf 1080973869248479276) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1098983323579875366) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 6272640663966070390804) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 155659) (lf 9445859000902036996286) (lf 97866467393556) (lf 155659)) (node (lf 1826977) (lf 7527082309176361648144) (lf 127556503011396) (lf 1826977)) (node (lf 113812943986823) (lf 1135026961187029036) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274535) (lf 105015306715186) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3424553) (lf 801732000385220646) (lf 5033517067)) (node (lf 33538124898317) (lf 9297942725255005323292) (lf 33538124898317) (lf 33538124898317)) (node (lf 59929625469003) (lf 1135006070466052148) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792233005) (lf 7231754255613330292744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731940489) (lf 3293523) (lf 127554758180906) (lf 9731940489)) (node (lf 134702322573461) (lf 117653515894824) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 9298239982621621616704) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434528969722038816768052) (lf 7969876220142187741192) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14563844233) (lf 3359103) (lf 115461069619256) (lf 14563844233)) (node (lf 68723839311931) (lf 1135043453861691432) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369947) (lf 1004413776705437704) (lf 8389369947) (lf 8389369947)) (node (lf 9445854497302812360888) (lf 891789696731414540) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630618117) (lf 17249018049) (lf 1044916484390223892) (lf 4630618117)) (node (lf 1319069) (lf 9150449830861283524624) (lf 9003056050843736145988) (lf 1319069)) (node (lf 57729259986953) (lf 981880382318870574) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 1826876) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143965709) (lf 3162419) (lf 7453367402570055188518) (lf 42333143965709)) (node (lf 16040452239) (lf 7084387479601361141788) (lf 16040452239) (lf 16040452239)) (node (lf 120960038027404) (lf 900819986669961270) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194347) (lf 8117233999950018412552) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 3440993) (lf 945853783786094642) (lf 14161191059)) (node (lf 135802102669479) (lf 1116991671687872552) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 9298122893429356281928) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 9002956938666584981512) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 109955994976291) (lf 1098979471933669432) (lf 3959644179)) (node (lf 68723570745373) (lf 900819985864507436) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053652125) (lf 1099000914021089292) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980598971) (lf 9002893890470824935436) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 8560199058696801173524) (lf 4764803079)) (node (lf 30239724216359) (lf 9298239956233342550032) (lf 120960372670546) (lf 30239724216359)) (node (lf 128107668906121) (lf 8855274923874838855732) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 1004418178912763974) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 702640716170477700) (lf 3277117) (lf 972868786225610790) (lf 702640716170477700)) (node (lf 63225878437907) (lf 7896107269240841109532) (lf 63225878437907) (lf 63225878437907)) (node (lf 63227757764691) (lf 9150449853951027707962) (lf 63227757764691) (lf 63227757764691)) (node (lf 1657395039200723048) (lf 93467615510536) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10182981059645553156100) (lf 3244397) (lf 120958225186866) (lf 10182981059645553156100)) (node (lf 35737953542185) (lf 918839882200645672) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 9298276018015710412876) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 8559955859918876213260) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 6862891436130552741904) (lf 14496235580) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 927847081589604396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 122606687060006) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 134149814779916) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926016521) (lf 3293461) (lf 990873289130475540) (lf 40134926016521)) (node (lf 57728185999369) (lf 810733698323677212) (lf 1044950569519480914) (lf 57728185999369)) (node (lf 129206509478091) (lf 918833285667848244) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 16376389748) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3211591) (lf 1044928579018129450) (lf 11745222795)) (node (lf 1482805) (lf 1080949679992766492) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 7527172407557188288576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 7969822176946659196936) (lf 16577880243) (lf 16577880243))) (node (node (lf 1499287) (lf 3309941) (lf 1098979471933276216) (lf 1499287)) (node (lf 33539064487979) (lf 1080977167783411752) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 1135039055815114836) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554777) (lf 7969759128750899150860) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 720662262378037388) (lf 1116971880478474256) (lf 7453376426261984362564) (lf 720662262378037388)) (node (lf 97926090784102505085681668) (lf 1080976068271767596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 1004410480452206634) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 91269397528596) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1138821) (lf 1056893) (lf 9002812830075578630164) (lf 1138821)) (node (lf 1826971) (lf 8855247882485865283600) (lf 8117513256112264724548) (lf 1826971)) (node (lf 118211393151111) (lf 810743596075876398) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 1004410481391730744) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3244331) (lf 101166210285606) (lf 13624254603)) (node (lf 1351112876580225036) (lf 7527082315773431414812) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51132458639373) (lf 8855419039062914973748) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630434348) (lf 7748263089678137262088) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1204243) (lf 3359063) (lf 8560262121186212380714) (lf 1204243)) (node (lf 16443154581) (lf 138546786959400) (lf 16443154581) (lf 16443154581)) (node (lf 64327135043605) (lf 8855355999663247949896) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 9002893888271801679880) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14564139169) (lf 3506559) (lf 12348915768) (lf 14564139169)) (node (lf 33539064438813) (lf 95663149137964) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605853) (lf 122604674187272) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854496202495295672) (lf 990868890009960460) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1122437) (lf 3187075) (lf 7453367392674450538516) (lf 1122437)) (node (lf 1581217) (lf 9298059812248247402512) (lf 13288439878) (lf 1581217)) (node (lf 57730333745161) (lf 7084369478396991160372) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227497) (lf 134155384815676) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 80999653353768227677749252) (lf 3326259) (lf 8560172046994641551398) (lf 80999653353768227677749252)) (node (lf 16174817455) (lf 8855274910680699322396) (lf 16174817455) (lf 16174817455)) (node (lf 1504245711217672206) (lf 918834385179476022) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16040943823) (lf 6272640657369000624136) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 3539297) (lf 1098976173398392882) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 918834384642424872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 9298239987019668127816) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 1044909887589253128) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 138546786959395) (lf 945863679390810172) (lf 12550643867)) (node (lf 516155) (lf 1116992771199516716) (lf 516155) (lf 516155)) (node (lf 1135028616763637916) (lf 1004403881905946644) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16846250171) (lf 891789699281633292) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3293453) (lf 120956211920916) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 810733698323644444) (lf 127557845188696) (lf 88859811084653856798556166)) (node (lf 8560262138234951729288) (lf 7527136372163099492404) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465828) (lf 1099000917913403462) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918820095354028164) (lf 3440961) (lf 801734196187250730) (lf 918820095354028164)) (node (lf 102816619602099) (lf 9298059818845317169180) (lf 102816619602099) (lf 102816619602099)) (node (lf 63227623530515) (lf 8855337977568157040698) (lf 63227623530515) (lf 63227623530515)) (node (lf 140753663541480) (lf 9002776794681489833992) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537312389) (lf 3285391) (lf 8560235103986494619698) (lf 10537312389)) (node (lf 11511308765289750364200) (lf 1135012667535654952) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900403601495457864) (lf 1135020364117213262) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 70926621122665) (lf 6789149493632830849036) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51131384569869) (lf 702640712344371216) (lf 16375513148) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 1080969471201902636) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 1004413778718703654) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 972854492574449676) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9740205152082650513412) (lf 3473693) (lf 1098959680724369428) (lf 9740205152082650513412)) (node (lf 32438747504683) (lf 900805692213264412) (lf 9003002018643323879512) (lf 32438747504683)) (node (lf 129206375243915) (lf 9150503893848021368884) (lf 129206375243915) (lf 129206375243915)) (node (lf 15772246187) (lf 1099000918718709842) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3162443) (lf 107763548586026) (lf 13892968591)) (node (lf 64325524299827) (lf 9150666010240467468316) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972369429) (lf 9298059838636526469184) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 882780298319200264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 3375481) (lf 7748515317645549535288) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 119852807913512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 9298276025712291807322) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775325369) (lf 7231925394598193938444) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990878240020267148) (lf 837748699420786704) (lf 8117459212916736180292) (lf 990878240020267148)) (node (lf 125907840344261) (lf 1080977167783411756) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1004421475568648234) (lf 7315693637) (lf 7315693637)) (node (lf 2105583) (lf 8560036929110215540756) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204359) (lf 8658034753) (lf 7748461254658811691028) (lf 1204359)) (node (lf 1564815) (lf 7896026197850478526480) (lf 8117540277710028996676) (lf 1564815)) (node (lf 8486466154191170060422) (lf 9297996778346138517550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1004418177973239864) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3391789) (lf 9002839861568947552294) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 8855247889082935050268) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601103884) (lf 9298239976024551850036) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211051) (lf 630578721870413832) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 3211609) (lf 9003056036550084984874) (lf 5570207763)) (node (lf 65424633258007) (lf 819754091852234792) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 9150512912042392404040) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205941) (lf 111059801817096) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 972878685320429716) (lf 85766403620892) (lf 9002956965054864048184) (lf 972878685320429716)) (node (lf 35738221977629) (lf 864790088797028396) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389369933) (lf 1004400582834143244) (lf 8389369933) (lf 8389369933)) (node (lf 8389615675) (lf 7305793435686459179020) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 8117450179329202356244) (lf 13221601413)) (node (lf 417827) (lf 9298077826646756917264) (lf 120959835799626) (lf 417827)) (node (lf 128106595147973) (lf 8855256909476329340980) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 14966882372) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81000834017453136398098436) (lf 3473719) (lf 115459861659686) (lf 81000834017453136398098436)) (node (lf 16107700398) (lf 7527136358968959959068) (lf 16107700398) (lf 16107700398)) (node (lf 113813078204559) (lf 8855401025763917086774) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 7969741112153366380552) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004465171) (lf 3260771) (lf 7969876243231931924530) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 1135007169977434152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 963882476215369804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 6272559594774731063308) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 1116999922052169780) (lf 107759387836476) (lf 12550627467)) (node (lf 1564859) (lf 918836583665713196) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 14966489108) (lf 1827031) (lf 1827031)) (node (lf 68727732084797) (lf 8117477196528920117260) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 7969939277134040809492) (lf 11208417415)) (node (lf 127005338427527) (lf 900805692213231644) (lf 14764834908) (lf 127005338427527)) (node (lf 50033081294923) (lf 9298023803242437673012) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449416) (lf 122609103372362) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1140973575) (lf 3547567) (lf 801734199408476202) (lf 1140973575)) (node (lf 133603213615283) (lf 8043699236229295472668) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438020456222074355730) (lf 9298086856935755857978) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 97865662087176) (lf 7986896947) (lf 7986896947))) (node (node (lf 810733704834072708) (lf 3482023) (lf 990889781804892210) (lf 810733704834072708)) (node (lf 12953526455) (lf 1080973869248479272) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 981902372551442516) (lf 16711885001) (lf 16711885001)) (node (lf 66527500640313) (lf 91268860657676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736280076) (lf 79167790317584) (lf 118754504278076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 927851479636181036) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1004423674323501094) (lf 1990885) (lf 1990885)) (node (lf 140754468946140) (lf 9003001976861882023948) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 13490004103) (lf 3473695) (lf 7305676356389798494246) (lf 13490004103)) (node (lf 102816082649227) (lf 963856087935975452) (lf 1044956067077619804) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 8043708256622689763380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722712109) (lf 1099000919389798492) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 18143082815497) (lf 3391821) (lf 8560172049193664806954) (lf 18143082815497)) (node (lf 64325255864341) (lf 98959536521256) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 9298086860234290741312) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415253) (lf 990866690986704904) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416376981) (lf 3539321) (lf 882806689282687032) (lf 12416376981)) (node (lf 855786745484361882) (lf 1080981565829988392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956933029675210) (lf 122609103093823) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 801717706734059532) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 221207) (lf 963849490866208784) (lf 7969903274725300846660) (lf 221207)) (node (lf 1026930679425286276) (lf 131948912214060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908965) (lf 105015306321970) (lf 1908965) (lf 1908965)) (node (lf 2056431) (lf 7453250299084138692628) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 286725) (lf 2023615) (lf 801722101559345172) (lf 286725)) (node (lf 1319063) (lf 6715425569931664982032) (lf 115461874925636) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 1135024762163740716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1004418177570586674) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3260711) (lf 801731997163995174) (lf 1138699)) (node (lf 128654538793098) (lf 6641611578635998052380) (lf 128654538793098) (lf 128654538793098)) (node (lf 51132458688581) (lf 981883680853753908) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 6567671468958578475016) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224996691971768328) (lf 3490127) (lf 891806191956049962) (lf 1224996691971768328)) (node (lf 134702591025331) (lf 112155286667304) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133264076821) (lf 1135012667535818816) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329169461) (lf 7453367386077380771848) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10805747849) (lf 3416479) (lf 111063023042616) (lf 10805747849)) (node (lf 35738222026805) (lf 1135026961187029032) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 1004400582565707784) (lf 1810525) (lf 1810525)) (node (lf 141303956054201) (lf 8560117989505461846028) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1409359877) (lf 17249050865) (lf 9932603412) (lf 1409359877)) (node (lf 4362346513) (lf 9150422809263519252496) (lf 990899677409542212) (lf 4362346513)) (node (lf 40136939708425) (lf 918829987132964910) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 122608834625596) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 3440943) (lf 1044926379994873894) (lf 24740957888523)) (node (lf 16040452267) (lf 7527091322972686172188) (lf 16040452267) (lf 16040452267)) (node (lf 120960038027460) (lf 9150449851752004452406) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449960495) (lf 7305577260705321746440) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 3318163) (lf 882803388063383602) (lf 10134659219)) (node (lf 101717107957911) (lf 927840484519739432) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713690646) (lf 1117002666804412488) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1117027414004498612) (lf 127552476479496) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1946378259) (lf 131948911853603) (lf 9003002001051137835064) (lf 1946378259)) (node (lf 33538661785629) (lf 1116991671687872556) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053766861) (lf 1004418175020449804) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599027) (lf 8117450174931155845132) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 8560181044298291658772) (lf 1006706695)) (node (lf 15302295684) (lf 9298122862643030704144) (lf 990902975944425546) (lf 15302295684)) (node (lf 128107668906181) (lf 7527109350565335220276) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 1099000917779185732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112709673787525) (lf 3506491) (lf 134151559610406) (lf 112709673787525)) (node (lf 1466419) (lf 9298023790048298139676) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 864793388674187322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 765686707470549000) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182981059645553156114) (lf 3260777) (lf 111062620389426) (lf 10182981059645553156114)) (node (lf 35737953558569) (lf 1116994970222805032) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 9150548943038434689100) (lf 5973401673) (lf 5973401673)) (node (lf 16577781943) (lf 7453151215494289850380) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 702640709391581200) (lf 108858899480636) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 1135009369000722476) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 193522637176864) (lf 860288695038050342) (lf 193522637176864) (lf 193522637176864)) (node (lf 68727329235005) (lf 120955675049996) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 22541129293831) (lf 3195157) (lf 972858890620960788) (lf 22541129293831)) (node (lf 31338833174537) (lf 1116978477548240924) (lf 8117540285406610391122) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 8855337974269622157364) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 14967079004) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3293509) (lf 891806189405831210) (lf 9731956871)) (node (lf 1089971177462849682) (lf 9298086840443081441308) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 981902380672499858) (lf 9298140900131284402234) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 7231952413996934955016) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 3195253) (lf 972878680487854136) (lf 5838921751)) (node (lf 16711688377) (lf 1117004865827602472) (lf 16711688377) (lf 16711688377)) (node (lf 12765561280206010400794) (lf 1117012562409111636) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 113643749955258445145505848) (lf 7231889365801174908940) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506840682645) (lf 918813493921382416) (lf 127550597431356) (lf 121506840682645)) (node (lf 1613893) (lf 1117002666804314156) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1099000915765919782) (lf 1990851) (lf 1990851)) (node (lf 1056879) (lf 6567788569145960087572) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 548875) (lf 2105473) (lf 7748434233061047418900) (lf 548875)) (node (lf 1269911) (lf 810727103401459728) (lf 13154222148) (lf 1269911)) (node (lf 127008023060679) (lf 1117024657037197356) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 122607492759602) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3457321) (lf 828753594928267302) (lf 9597722763)) (node (lf 59927477723179) (lf 6862999529118679597084) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132458688525) (lf 8855401024664405458996) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 7305541231908302716936) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10805715085) (lf 3342675) (lf 11409391658) (lf 10805715085)) (node (lf 12416622741) (lf 119852807585832) (lf 12416622741) (lf 12416622741)) (node (lf 64327672045637) (lf 9298276011418640646208) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676543674628493180980) (lf 8117450172732132589576) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14564139157) (lf 3383707) (lf 118759604551736) (lf 14564139157)) (node (lf 33539064504365) (lf 810743593928343596) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869853) (lf 14966390792) (lf 6241869853) (lf 6241869853)) (node (lf 9445854497302812229816) (lf 9395732492) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630683653) (lf 17248952513) (lf 81371108704276) (lf 4630683653)) (node (lf 10805813393) (lf 7527172381168909221904) (lf 1098986069003436100) (lf 10805813393)) (node (lf 57730333745221) (lf 1080959575597416494) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243881) (lf 122609640030268) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42334217707533) (lf 3227955) (lf 107763280150566) (lf 42334217707533)) (node (lf 131403384971407) (lf 7379535384781250838556) (lf 131403384971407) (lf 131403384971407)) (node (lf 990904631520952460) (lf 8855337975369133785142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 8559955857719852957704) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 3473761) (lf 990889780730888242) (lf 12013723795)) (node (lf 100617327796375) (lf 1135006070465789992) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 8855419050058031251528) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 8560262102494514708488) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 131948911886371) (lf 891820483057057852) (lf 6107389979)) (node (lf 95509714816837451367415836) (lf 918834384642424876) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 138553297944780) (lf 860278798225293332) (lf 138553297944780) (lf 138553297944780)) (node (lf 16846315739) (lf 7453376395475658784780) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 909808495837659156) (lf 4765048839)) (node (lf 30239321546759) (lf 9298275985030361579536) (lf 127557442535506) (lf 30239321546759)) (node (lf 1044953874296258756) (lf 9150422829054728552500) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789388489) (lf 1004421477447696454) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7526974222789667537028) (lf 3350935) (lf 9002983976757023670310) (lf 7526974222789667537028)) (node (lf 92484965266054652776169490) (lf 8043681221830785957916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 47834460741651) (lf 9298023806540972556346) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200706664) (lf 7969759126551875895304) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537312403) (lf 3260781) (lf 127555295051826) (lf 10537312403)) (node (lf 66524816023605) (lf 105558753935400) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 963883575726997582) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 666609717912698892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537050976269) (lf 7084252365015470014480) (lf 14764703804) (lf 33537050976269)) (node (lf 12953526433) (lf 105558753935404) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 882810541465698342) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 9002956940865608237068) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740061023700435124228) (lf 3326229) (lf 9003001981259928535060) (lf 9740061023700435124228)) (node (lf 1333096278779019272) (lf 819740897712635932) (lf 9003056058540317540434) (lf 1333096278779019272)) (node (lf 113813212455051) (lf 7896125296833490157620) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 1004421478253002834) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3293511) (lf 1098971775351881770) (lf 13892706443)) (node (lf 31339638579221) (lf 1116978477548601372) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076883) (lf 900825484228100160) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 8560117987306438590472) (lf 16846315731) (lf 16846315731))) (node (node (lf 1761431) (lf 3342709) (lf 7305793459875714990136) (lf 1761431)) (node (lf 67624059232307) (lf 1117005965339246632) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003542139091) (lf 1135043453861691476) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554745) (lf 8560054939110678544396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117288054694580748428) (lf 1134986279256391696) (lf 108864805060676) (lf 8117288054694580748428)) (node (lf 97926681079912863791333380) (lf 1117004865827602476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1004411579963850794) (lf 7852597349) (lf 7852597349)) (node (lf 14093889000144529899582) (lf 7748380189865518874644) (lf 14093889000144529899582) (lf 14093889000144529899582))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 828743699323617300) (lf 1204357)) (node (lf 1237135) (lf 9150395787665754980368) (lf 8560235113882099269700) (lf 1237135)) (node (lf 8486466157489772093634) (lf 9150395804158429397038) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 1004411580903374904) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3260715) (lf 7969822193439333613606) (lf 11476787339)) (node (lf 1351139264859291660) (lf 7600869292068403839004) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 59928551661581) (lf 9150566944242804670516) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 7969624018563054534664) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1543675923) (lf 3408215) (lf 972870985248866346) (lf 1543675923)) (node (lf 1098979476296319124) (lf 810743593928343592) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762974726248130400632852) (lf 9150503904843137646664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 108860778528776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14564139145) (lf 3539327) (lf 134152767569976) (lf 14564139145)) (node (lf 68723570860077) (lf 1116988373152940076) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820749) (lf 1099000913752653832) (lf 6241820749) (lf 6241820749)) (node (lf 8389615731) (lf 1044912086343712780) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 107762072190996) (lf 13221568645)) (node (lf 12953329809) (lf 918813494458548240) (lf 134153707094086) (lf 12953329809)) (node (lf 12101532535098123534344) (lf 7379517383576880857140) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66527500738601) (lf 1004411581708681284) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000833945388945089052676) (lf 3375413) (lf 882796793678037030) (lf 81000833945388945089052676)) (node (lf 16174669969) (lf 9150422815860589019164) (lf 16174669969) (lf 16174669969)) (node (lf 1504262753983479822) (lf 9150503894947532996662) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16040943791) (lf 747672308961034248) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 3162467) (lf 7453367409167124955186) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 100061195714600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 9298276015816687157320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113038991888536552793096246) (lf 9003056017858387312648) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14698127515) (lf 138546787147820) (lf 972885277557686332) (lf 14698127515)) (node (lf 516151) (lf 1135007169977434156) (lf 516151) (lf 516151)) (node (lf 1135028616763637916) (lf 122605479100436) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16846119099) (lf 9002902897670079692812) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13355786375) (lf 3326221) (lf 127553281785876) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 819740897712603164) (lf 14496399448) (lf 88859811120682653817520134)) (node (lf 1044953874296258696) (lf 864790090139303988) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110461640) (lf 14966931530) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918820095555379332) (lf 3473729) (lf 7231925411090868355114) (lf 918820095555379332)) (node (lf 100617462112403) (lf 7600977378459460927516) (lf 100617462112403) (lf 100617462112403)) (node (lf 63228026183699) (lf 9298059835337991585850) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 6789203534629336137736) (lf 1990771) (lf 1990771))) (node (node (lf 12147990677) (lf 3375473) (lf 945853785531105330) (lf 12147990677)) (node (lf 106115288719541) (lf 918844280247222312) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762043081) (lf 9150548944137946316878) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306077785) (lf 747674507984289804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85835946946058649289785356) (lf 8855139796094808195088) (lf 1044950569250865212) (lf 85835946946058649289785356)) (node (lf 565315) (lf 1116998268757737516) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 14966636582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975708) (lf 9002983962463372509196) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9740205152083120300038) (lf 3490077) (lf 6567806593440074252326) (lf 9740205152083120300038)) (node (lf 90068884478223274941366282) (lf 918820090991181852) (lf 1044953868054364248) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 9298077846437966217268) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764498567338) (lf 1004423677678944344) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7600842263877932630150) (lf 3260747) (lf 7748515309948968140842) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 9298239962830412316700) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995625029) (lf 918839882737614912) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 891787497708158984) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 3424633) (lf 7969876246530466807864) (lf 14429642887)) (node (lf 102816351084699) (lf 131948912214056) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 9298276037806919712880) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 7305712370893166362636) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990879889489035404) (lf 900799095143497744) (lf 8560181070686570725444) (lf 990879889489035404)) (node (lf 112713432342661) (lf 1117005965339246636) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1004423674591936554) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 9002758786880050085908) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204363) (lf 1056881) (lf 8560117993903508357140) (lf 1204363)) (node (lf 8191210140627507527822) (lf 9150404794865009737744) (lf 8560262135479863541828) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 864786791604420654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1004423675531460664) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3440941) (lf 882796790993616934) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 9150395794262824747036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793849541) (lf 9298276004821570879540) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 9002641686692668473352) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570224147) (lf 3277145) (lf 1098971775352274986) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 837768490630152232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 9298086864632337252424) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 909801898767892488) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972878684649324680) (lf 918820090991108124) (lf 8560262128882793775160) (lf 972878684649324680)) (node (lf 68723839311925) (lf 900818886352863276) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241755165) (lf 122604942229516) (lf 6241755165) (lf 6241755165)) (node (lf 8255332411) (lf 7453367388276404027404) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1220741) (lf 3318163) (lf 8560172037099036901396) (lf 1220741)) (node (lf 15369412741) (lf 981863889644453904) (lf 127556905664586) (lf 15369412741)) (node (lf 110514274869385) (lf 9150404814656219037748) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1004418178778546244) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 86321394720907) (lf 3506487) (lf 118758396592166) (lf 86321394720907)) (node (lf 16107552912) (lf 864776895999770652) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998051014) (lf 9150666024534118629430) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 8560036922513145774088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190509587) (lf 3309923) (lf 8560172053591711318066) (lf 46731190509587)) (node (lf 1515577) (lf 864793387331960872) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 981896874993287244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 6567707499954620760076) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 1135006070465789987) (lf 1098986069003108412) (lf 14698111115)) (node (lf 1564855) (lf 102260219002924) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 1004418175557320724) (lf 1827023) (lf 1827023)) (node (lf 70926889558125) (lf 909804097791148044) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355901063) (lf 3490065) (lf 8117513229723985657876) (lf 13355901063)) (node (lf 100067236438150) (lf 918820090991149084) (lf 134155183489116) (lf 100067236438150)) (node (lf 50032947060747) (lf 7527172400960118521908) (lf 50032947060747) (lf 50032947060747)) (node (lf 1925227) (lf 1099000918181838922) (lf 1925227) (lf 1925227))) (node (node (lf 3154255887) (lf 3178821) (lf 7231952432688632627242) (lf 3154255887)) (node (lf 102816619585683) (lf 8855355975473992138780) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361377491) (lf 981886979388637242) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 7748434226463977652232) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 3506545) (lf 1044932977333436466) (lf 1237015)) (node (lf 16711622839) (lf 1117002666804314152) (lf 16711622839) (lf 16711622839)) (node (lf 136354006221000) (lf 1080981565829988436) (lf 136354006221000) (lf 136354006221000)) (node (lf 113643749955258445950943320) (lf 7969741114352389636108) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86322065875085) (lf 810727101253877776) (lf 1098997064119550012) (lf 86322065875085)) (node (lf 1614019) (lf 109956800512044) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1044940128051331110) (lf 1876163) (lf 1876163)) (node (lf 139105000128732) (lf 1044912086612508684) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 9731907717) (lf 3490079) (lf 93469628776486) (lf 9731907717)) (node (lf 129205167055019) (lf 981870486713892892) (lf 9003056064037875679324) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 8855364995867386429492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792478797) (lf 134155384815724) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035172900632860393480) (lf 3359055) (lf 882798992701292586) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 100059182366760) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 963875879145603136) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 1044909887320457224) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563860629) (lf 3187075) (lf 9002893914660080746552) (lf 14563860629)) (node (lf 1126004372998078634) (lf 1117010363385823272) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8191345281055680184474) (lf 1004379691844468744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238713) (lf 7231952416195958210572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221199) (lf 1080943082922672144) (lf 8117477227315245695044) (lf 221199)) (node (lf 1026932878448541828) (lf 136347495596076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 122607492366386) (lf 16443547845) (lf 16443547845)) (node (lf 2056415) (lf 93468420816916) (lf 2056415) (lf 2056415)))))))
set_option maxRecDepth 524288 in
private def p38915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c94e538b8282076a12ec8010ffa097415853898a9e17129c3c8290fb94e1635183b901be0a7a1e5c815076608ac1d183caa7071a8c34486ca8793205c1e45381903e171a9bfc31526d54df62f987c50d2d4dee4568864a6f34d0c412880ca6ef0f842df85bd083d4dd63b9878510194dce2868148a6e30ac404c80f508fd4dbe36d850d02361c3c12982d2915b25fc456536d861e4dae01f8246a6d308cc9b3c0eb0225068e0d1920f0bee49920d1c5f30bea48420cfc19f040e068a9b2c13709d90c861db8320a6c700a41f7807126c3211c470532187664c829afc02907dd4d761f0805b01ea107a9adc23b047a43629acc09508f94d5e4689355931e22929a9c20b043a044a9a8c5c703b24d3e495934d930e21ca9a5c235269305bc0d05347903e1a8425c86cd268b4b0447f53438f521e9c2f440d78cda1afa069c0d3002a035a9a0c09508fd4ce69a0920f267247ea9a0d341091612247e55341a482125c7dc4f1d9e52122478e533f83fe040a99ec7ab0b561f7299dc1ab0ad54ce624884891f414cde35186cca66b1a8c12682a0898716fc07a84c2a66702542405331a662483c24a8fcaa663124c24c8fa0a65f3f1c92e849724154cb611593212657171c994c8d9126324cc49853278bfa4c9601d8244a6470edc1a3932184560f3298fc039024e008298ec16d046a0d740d0531b8f4606bc1b95319877a1ed498bc6ad10194c56379813705cd07de37185e90e761c9a0fac1f5040a07da983c5d7260e1a5a989c2f70a2a046c0a553118466044a423c981108d4c3e0268074a61b07142b087b90b6d4bb607c82bea1c73e1497690e28f2b1eb440647918f2a1fcc3c8530b8f86126434b53098bae4c1e4a5897f126d4c163328692a60700c408680d0a603199c1488692a5ff1f142e652fd845a067297dc2ed04814be606681df03ca087a97bc3ef0d2e4bd6471894d92e22532979c6c1057d4bc62ed8286a5d71f143874893a5d6224a41dc83b12d61c3a977c74902f20ce2976c291234123d647a92eb92fe237a974c01b002a0212973c18702f6087a972c5f7005e14541f952e3894a0ffa96bc501023a052a969c74902f214ea435c3dd0db2047426d477792aa21aa3b5c76b0eee203205ec1d1093202f2967c7ab0b014b2e2fe824291f3024c066488b8ee21e0c406469987c6222a195c32b0d2b017413245cd8d32173434a488b8cea027c23f48838f6a0dfa1aac007000a222a094c09305460a1a093c129024e087a034c06900464b2c014920e84a722b44bf896480d723e4441406981be01ac03480e101f20d5412944c38d7a130a3f0c5bf0d7a131a1fdc3df07f51f7e3ef87f10fc14a66186929886ab4b3c9698029004e0d5481b488b8db60b4241ac16d06b206621aac023048a1804014921100464b24014883511160d5241ac5ed0c1a4b5c4418835128619143ac9172a5c316fc261488b82ae0902421c84311154b7644488ef924e23ba129c0df25a6094a961d2c311254b463f786cd131a4b064c78956a55b25fc47a425380d601a40148025004e008c00380051e864b742f992ad2592094c7bf8f590eb2091412085d905da4b0436d8f8b0f8a1c2c4b28835115a4b441688f6706320a8c13052df87be0ffa96ec029004a009c0118f431f5a4b6e18a92d98c02091a475c83511d54b5e00380010c1a0952968c007000a0bd496852bb87be180c1ff48f992fe250a461c3df257523064bf8892907f007c0ae446582de087a1aac029004e008c06b80cd0036024c04a90370046091401192c9090a002400185d90c0220fc85b90ff240648bc8be82650cd611943ac8241063223ec17683551086230a41fc6010bd6121496a88c121ea00240038003051e09dc4498899106a20fc4a588f90d2e11943e292049183180446091bea5ab199c33290f29183176401192c9090a0024001824105da46c484f916108ca09943ac88f5063220d44608354a5a7008c96549458c8a20e641c8944a5a30db436d82d2a59f008c9658023048a00a42fe920c916320ec45852cd804a00a47d048ed907223b2965c6030489094e00080070c1a09544418835128600a4012802700463d0c9648f7f259a092417692c1062a4b2c12952cd8bd6180432292cb8eb23eb2964c30f04814b1e2fe8244a58b0f7c1fe52c392fe252a960cf4306123dd295fc8130d9922164c08884a57b17f4301922aa57717fc1ff52b98256057295ac83f11f1094e003800106360d5495a8252a56f25fc44152ad8052009401192aca56b220c4bf88c0a55b4ab412252b3915e22564b88894a563183432252af825a0572956c5fd0c063ea2955c107255324bc42ec95d10b94a9e0b9817700414a960ba817100414a8e0b5816900414a8606f8104a53f1a34057849aa53b0184132529b8b7611ac2614cc987660f2a653c3050e5704ac17347258e5617743924b3196620d3c1a0834d16752cc65988ca706862d4a598c34506a22cc25e0ccc907360e1c5e08589177d332694d8cc9071e16245e94cc98b12332294dcbcf071e331a94cc12b252f1ba41735295845a05b40d05293836606dc2405291892e46c2947c1e103ce087a946c209042207ca945c50f09ee46728f1d28b1f3212548f1528b892e124c7ca4f19884a10cc2178f18a5131fe43f881b507014a1e02c805d043d4a1601e84a107fd) (ReplayFast.packedGroup 6 0x22764c3889c9277263c49d4921931e248248ac98f122923fe4c788fe918b263c46248b9931e22e239bc9550e6d258e4aa896a923f255448f48cd92aa2332465c971119521464b88850923b260448e488192fe2202419c97f1065242e4bf890a8fdf265c3f7494193221fba49fc9950fdd24f64c987ee927726343f747a593061e9239bc9730e6d1b864b186e08baf24f42eb49399276175a49bc9390bad220649b85d690ff25042eb487d927e175a101c87f040521ee43e820290c72204101484190f6080a092c863024900464208010907b20f40084837906e0042419c833002121ce11285c71256261c43981a903b626143ce87cd1252263c46282f706e55176258848086e70ed41b94375876a0dd2233c3db08cd136e1ee84daa86b08aca1a5415877a50521fec3df07f94b3e2dd92cea7ab0eec9ea53e58ffa4f92971c3df25c50ffe1ef83fea75f16f49d753d7877a4f5a9e1c0c927854fa61f293e8a8b70d849e3545984524e02990c82326414e9633593a484bb03c412e535987c64d629b2c6f326c94cce1f19332a5cb0f5c972531b876a4c6a9a0c3e32681220e1de8882a59300fc96442b187820ac2263c5bf098d4a161f192848afb16ec2be43f987be0fe2241c3e3090511f61f1847c88f70f8c23d44c18b7e130225fc5bf097d13162df84c4866f0efc19b433b877e0cea19ec3bf067913961f284e4870b0ef41c2437f877a0dfa1bec3bd06f913b61f284ec89cf0f94273441d87c2107229fc5bd0a7d14f62de853c8a7716f429d4335877e0cd219cc3bf0671107e1f0841e88370f8420d441787c2105a20cc3e1083111fe1f1847e89030f8c24044eb87ca13aa29bc5bd0a6d14e62de853887ab0eec1ea529b8d624a6a2c2c5bb0b0916062dd85808aff16ec2bf45838b76160a949c3e3252550e61f09438a86f0d7ca1b542d8ab250b29f0c3e527c14dfe300937ea5a716f496952ef877e4bbaa2bc0411185515608d82d126f6052aa29c59919153fde7f88ff7219e142c85c5451805e0fc2a27c14b289b4e441f8544b823a4ff2436c92710da0522446c9791119246e499891a917725e445d5449836a07b2123c25f04c2004c2ec8246a88f1c34a22c3f12887239c4b650c982364ff27f7cfef21915106152943f812e0a1aa1ed39912d950ee312861d0f1950e60308627083d177e07880ed00410fc61eb83f0803300642ef8244a86f0efc39f816d067150d641185c4a867503436a505da0ba13cc2868509207142ce1c5942ea0bb417428084fd2075417682e8515242513a61f284e89fe350cc85985151fe150ce28685091fd53fbea198fef0a2a42c2a19c50109fa3faaa18c3a1285f166c9fa542d82de4feaa15c03527c6176412254298c3a4b1c0098264a84f06a40ed54258a024852a11c5150a02485aa10c1bf01ca087a48bc81b2836132c4908923131e261c4948917271207e4292541f9036153c2cd8ead283b089449a887903b5076640d854f1d5a089449a81d910f3237443c41d983b60a4c0ec53f584564fd2a0dc1af0f4650662658568a82f08cc0cc54158f5a0dfaa09c0ab267e07621fec03707f950462de855ea81f187432c540d8d5e1ab42f4540b877e05b419a5409844a166ca03c81b27121d7c77ec92d12ef25e44bb4ead844a166c2e24e999dfa3a640e981d51d013a6675681cf1d31501630e86549dfb3a8c74581d11df9500e15586d105793f0624484971f814e36301938ca803410c91184f524354ffe837922909fe49aa9fec3d7005e05249c883f089d31bcc2744bc5978a2b1455b838915054fee2de8745081e14f29fcc5bd253a4f8c3a2853ca1933fdc86484ff21714fde6e08e7509fe391a7c8d03123b213fc8df44e9826e13a27a0cf911e8213fc7c553f5904617149948cc88acf06ac2658566a7b70f8c33a85e8978b4f6c5eb838b17894fce01c88f8a5c700f49714381877a0e029f8c205041e066244dc8cf11354fbe106821b03310ffe02183fea7db4f749f5c22d041e07c29f4c12d09d54f9e9ef93e2a7cb1fd43ee53e380aa09929f0c5bb0b7a13929efc6250c422032168c23d05a14f761168198a7b70e541d08ccc981730142658c0aa7b30f9409684e8a7af1eb41c05317904e4c5a9eac82907a94f4e1f284e8a7a32524425c92710954a3e4038805251d4f3e11981a0a79b05b419d53cb87c2110430d841aa793187413053c7877608d41ea52c181be0edc351881f266a1b34452d2c111494f1606f82a0a78708bc2d693be87070ef41c153c1877a1eb41c153bf836a07ca9dec675013e0a229ddc8110e021f329dcc601061609229dbc5f10c891aee35d86b70bd10fb61eb83eca3e708ec0448278945f28bc56480ab17b53efe7df921f085a47ca449c29111253efe219842724713ef67de8fbf1f4e12247ed4fbf9f7a3efc2438faaa76b10cc2f883f09f7f12347decfbf1f7a124c7cf53b38ff61fc43c953b190261f329d7c16f0a754eb6247848b244d4eae01693a2a7530814107819aa74f0ef437286e906fd4e9611d808d04f14e8e2fa83f29127125c2fa866707ae08ec044802d04f2224c1f948e7924e239a9d0c205041e06829cfc603273b010c123539b8c021c8a9ccc92710d94e5e36986d110194e5601d8240a72700ec124539191d221be467886ea71f1ff43f885fd0da94e360218244a53b)) (q (ReplayFast.packedGroup 6 0x2e9c50b8a9f015608842d28c5b2a8a326c15a8c1701be551e081885d125e5412aa2cba72a870eb434491d2aa83248c495553d9992077443b88d8a9c3285c11094e1265603842c7953d190154fe07081028b4b285c11094c311b221dc42f83a52a12040c99f8c1701c216942ca8c8118ea54f6a588c96aa7701942295539922a24a42e45537845e01fc01081b1029e07b2a9ac16f0a7d4cd62fe8658914b1a8c99a88a50d9554ce0d881b300414ed62c3858b276954c610f832f05611176350845d2a6121ee42e887aaa631b2c9a284b69203248c480552f8c7a01b4a36552d8452037c081885910ba4d5449785c70fce205414f8c9f04e609d4627952b836a4f02a94c5ff0e4d545e20084b8a8a7207c114938528a651629c2c6a301be24a4497935510ba256c9c295170205549e3f987fb0fb9549642b8952aa47209c3ee85870b5a4cac1d18c9eaa431d04406551f88ba1aac25b46ed8dda2032a8ec6ab053d546ea2c892b113a0a5aa8cc231277d545e14886caa9670e8ca59551591b224c42e455138b0e16349dad3b503e5544606f86a32711530e1d294c2aa1f08841dd82b5182e2cb45d380df0206216442e9355125e54142e38c9f0fce0a7c4ae827304ea09346278c3f0f5a4f041bf8205042a4f54194880caa1b0d7461f550b925a23c421b46a987321aa2a84c0df0205541e01f8198aa0b168440a85c6a66f24bc4ad885d12524d5406f86a3266e25741358104aa07161c2c787dd0f56325aa80c5ff258911962de846491e723cc49754d782aa535aa7fc27506e953f648c8526a9f708ac99554f9a9021b2aa7bc81f28c25162a7ac03d07f553ce95485c8a9e3085c0cc54ef8f4611742b554eda54a0ceaa75c0e3097153a62d0949aa9cf1edc2c241a7834e076aa4dc22501565164a4d892f03fe217408153238e6a059c29346a98f3a06a41da85a1102a0894494892b118a4d344aa837506e6076c0ee87cf0f9a4c8c04486670db6046c056869312962304456888104ee0b4439986a9127553960b68338a92f1a84a4b54e38bba0b9aa70ccc92946040a4b0c9610d95537e0e0858293171f3c43c898aa9bb06bc3d18374a8cf0774a338102a9b706bc2b554d98a9a020c63454d7829e0082a6ac209042e066aa69c0d901d60a7c3558c80a9a31874a67c05504c5533610b819ca99751842e3533fa67e0772a64c6b30da9531e30e8262a98b528c66454c3902e3322a60c1b70b0552fe0368104a97b189c20e54bb8422044aa5cc1ab0b2a1e6c2b5547f98b608ac64d8821174e313ca5285c9297251fc63454b9845e03240418112a96f523c99554b581064da2a4dc225293552cea29932aa96311ac26154a9902652a4a2c547d8f3a2614351827512ae4d54462947d053d52be0e087b70b051b3e401853c8d931b3c3f386c8a95b08942e354ab844652aaa54c92b125e25544ad94a8a957208466454a98f9e1fac36554a78dc61c9aa52c0d901d2305c3518275053d528e42f88d8a943332414c88a111ad527e4118cc8a93b00d4124549ba8b252669a781dca657208c9958cc8a92f038425b54958bf21962a49c95b0d9952460d481dca91f166c645548d812a0352a45c1dd269e171aa44c2b91935521e35084030971258646d8960a90b20cc46f5483806a4f32a40d4750b9151fe2a68c8aa8fb07fc1ba547ba75a0212a0cc1ab0f365062a3cc6a10d9951de2e394759262257aa39c8ff10b151c635582a0a8df18749f1546d820a51ae43086cca8d3041ca33c85d10e951963cd8568a8c7085c0d054618f9e517e4aa892aa8435164a09d2a902095026473887ca80f226c43f5401807e4f362fe8248a78b12c4255846b0b654ed60db8c96a55708a405792ab0b8d4eb60288053043d4eae41e887ca7474aaca2c538982061b2c430c86112c14e0e35884c4a6e717dca2353718d621b529b7c4090a794d8e0708104a6bf00d41205351902a16842e25331805e511a997c1370de60ba2996c013003a0572991c7cd0be61f3a98bc22128254be601c92f8a5ef0f5c97b49178e5e245a0ecc59b03b14c4e2a79406a6170efc9e64997847a4dba4cac22526a1264e1eb936287c70f8c9b849918a9e50224c7d05d280126360139372930f206c9c4498590264e0a05ec02b0179260e2f9930a87670ecc9964981a6624cba4bfc5bb284125e624893ac92e7125c9d5497180524ed24b5c7a9262d25761dc93c487930ecc1e4493387ae4e8a493c3d726bd2496411932291bb00bc98942cf847a0b3a1e6c3b307990a7e1dc829e84f308ec13c427b847609ea13bc23b04ed11a61ed8468880f0f642034323876e0c8a12bc23904ad095611c825485430ee4150429d87720a7218fc3b7063d0b4e11e82d2878f0ecc1e343c587660f121f7c3d707dd0fae1eb83ea87e70f5c1f944d987ba1362202c3d9080913761ee84dc90c72374431412591ba049246dc8dd11b522ae46e88aa91232374448486191ba2182101c933040521de4998876920f24cc48348cf9266249242fc93310bd0046467801090af233c42b484d919e213245ac8cf116920f6493883c90ab249c42a490d924e24324adc95d12b524164ae890491e7257447948a192ba2282447c95d111d1b864bc86e0922725e4489491992f22462478c97911e125564c389849247261c4914911930e244247ec98711f9) (q (ReplayFast.packedGroup 6 0x73c832557f82de066aabec099011e12aaa6fc22901c2537c2e4557b819208bc0f95579809600a403a9577a6c20fb2abac1c10f6e1602a52c815294955ce07280e7004155c60d981b12adf01fc03d8020a947528c1e6556d83521e741b9556b902a16342e3553f845254faab4c2290b91559e39a8167064555962d081dcaac716845bd498b8732262a363c92d125e25dc4ad87670fda1b1aab0d2a500420b5c19c531f81264c7aa4cd4990b891976112865caabf557c8d4875b2505557e3ab875d23595576aad8c0d0b1e2a12aadc58d0b4229faa3cc63b28f155660bc853ea8ff1e6ca3f55578e5e1d8a923c1b103d947fe7de897923fe125c9235555826a04c410f5245a48a3f542459220aaa718f421b55518b3a167c2c58af2aa9f16742cf859715e155361b08198aa970ef40da821e8a5303cc3588528aa9306d41c154fd82ce1cd4a7e88d488bb0a1c35a845caa8b1af407a84c4a76b059c9da536b86124daaa4fc22b293d0dd63d181af118a0dd2a6dc7a329b554de0da93d6a9131ba4393533f99ca0704a44838299030844a2083828cbb06a43d1858f06ea32040ee465b8cb6176432e48778442217c43b933eaa4702b4a91552d81c2548e1109546aa274aa4081550f82ce1cd410188bf064121ee43d8102aa1b00c40665469a8d2075aa81c04b04ad53de0fe8374a9bf12dc482c905125d5366164931aa9a704ac17154cb82f214f2a59c16f0a7952a62cc8c74a94b1714a2fd45f0f9951fe40a94caa8a706d40f853b58e6a0c82672c473037e160a64fd4fd1205218e4318908993706ec10f4c978b0608449704c8b8f3a1e6c6724c8190ee231a4c5c1a90f3a262c0ee4c758d1252a262dc04b0c1a4eaa627c039019921ce2d08872987f05bc9b74c178422160a0d6c1ad06e52e9e05c81a790ae23a209ec13d034d2cb641c88e0953f03ac3588409098926f601993ad0041255e8ef90290a2a46da452d45f0b8900de01b83fa8b4b0e84a9e445d8cea4b821dcd34d03b90a769ca83b918b62e9c14e8a9f045e117464d82b7182e16949df81f3189e06cc1c48275050643a22d2c29d08ba326c59682b7182e0ee462d8a9f0b4a208c5d3822f0b0e16b42d594fb076631d464b8c8b07120d1c6278c3f077a06d43d6816d03da514c0c6810b29b2398c10f445d8772316c54f822b174e0a7411786c108ba4efc627838929f6527c9da88d911a231d4498935528fd11762d2845d0772316c54f882304562e9c14e89bd0b0e16b4a7d85c718ea0e24497868b189e256c0da93c10d961a8c60b807b04fa54da2d2cc9f0772316c5d3822b29650ee69ca829d0572326c1598c170d460ee45968ba7153e08bc4ab93d5103e169463a93b50d161b2c4af89310b8e07ec452950c8b4b2a7c2d685a488bb2a7c40f8ba7053a08bc089936701b24a3464085ad0b5631d464b868b08b9255e14e8a9f045e327c4ab935f022526160b6819c92af0a7415c8c9b0566305c5d3898512ae4d54344881307722cb454f822f137a036410880e501ce5294a6988a503da313c1398c3f06fa0b7c01f8020a96f07041c05453853a044c9b380d9042232041c1951f04e6242445594d2a5e7176c2f28726953f2e9c54f94530742316c9798395189e1eb441487d9291f18041215453953e0894a2994b718b5522614382830cea537aa29d395053a2e9c1598f8f23a60a44874932b8482090c00a92f0a5e7327c54f8225153e541414e892f126a256c46d94c318b60acc60b8ba7130a5222648c22d03e131a648c892c8a531034262440b8f520a2214ed395174e14a462d840b1f1e0e24627829d0f5a31a41628a17904e1f72205c529142e2e9c0578c75058a102c2948c5b18d2285c14e8229174e209ca9187fd0f4e1f7c25886d50bf61c9a634c40b053a208c50b8229174e161c2d685ab2656171c63a8389125e02bc627885d2a5a06d43d683830206305c13f827d01c212042618c808a5314a414e840b04624f542d2d2c903e914a650b840b053a2e9c2c385ad18ea02bca968c17056a326c3458fca853b2e9c64f829d18b6285c11394b2853b4e5464f840b04622e9c50b8229102a544c2e3892912564d544aa8529193620bc15a83d5182e2cb406f952d06ba30fc126895d053a1fac148828d0f9d14a640a8a170452102c11895130b8e24bc4ad892b11fa24b448c83bb174e1a24a2986cb0d92305c3f687eb0d361a84a7b8c81165a0e5c2df84c301ea131431e8c4f08b6100463481b5253e102410f8c751922057c2358529192e132c645440b974e285c54f82210b4a327c2058c9b104e4bcc62d83a1291d53862fc8726a91f540c99552f38b4a327c2058c9b25e6034c50b8a9f04422e9c05582b5182e037c081885d125e216447f8827291e540c34d87fd0da21ac42e193871902150425284b9191610042a6844f18d14bce50b8a9f04422e9c055840b19360ad460b80df020621649aa8f8f25e6523e2d28c9f0816326c4138ba7142e2a7c05595032a1d4bce34d829f051e3f2a205cba7142e2a7c05586c10816316c16083a110423e3ca7080d288174e545d38a9f142e02ac205948f1f8d102e50b8a9f25e62cb42d28c9f174e02ac7c78395189e1eb46d28829077608842c39459274624bc036885d18d2040c11a80d901c20f54640835d0d7a1314406840908161f64371874a8b4b) (ReplayFast.packedGroup 6 0x16ba21fc5bd0b7e10fa41dc83b11c910fe02b843f08315aa624583f2abf70a44afd56a78b762bc42c78d68ad4b16ec2df96a3813e19d424156a18dd20ba2b4fc49f25bd5a76015811d07ba13fcb0d8972ad371ee42d956998036033296fc5bb0b7e11f423d80150bb64b7a9c9c60127255a5e2de85bb1b455a562de85bb0b7e105c20c85e12d27006c2415691a6fe1f5aa1ed43d0e1d5476071951cad1f110cb3c568d844a5a142e3568b8b7a16ec2c685991ab935c62de85bb1ac616246b85689923a2382a49d49307995a1e40f94592d0b51d43665493a926235ab41c12d09d936762de85bb022a047408d8da71b3a1bcc27656818b7a16ecb3d567f8a2a13fc6d68da72cfb1b9c9f0567b825a139ab19c6db02360fc446f88e911ca22b443796329b470f949b24d9b9b4650e46cd567980ae10623e8c8150fa159de04182c4aceb2bc4b39c58d15d559c63db81c1070558162fa9604a97b0184a5e566f8b321bfc4c3966d9dfa1d8ab35c82b0f251e564138794a6f7046c36d82f702924dec1694b2d965a190ab34c42f0be21d741348644a9770814a5d55c78bde571ab33c36b051159960278254abf31e2432c448f8116123cafc566385a64acc8f956618c36106ab2fc5e50511597648688b2acb720ac3c5965990061b52b2bc2ff039e4b5ab2ac7ab0af9594e2f18264aca319d4240564f802a0a1ab26c195030a087ab25c5af036e16e2b24c1b70b09591e305842d009a1012b22c2ff2c02073c4b6939925ad47ce333829123e5590e1928264ac831eb43ec55038c1a540ab08c885106d243eb08890eac7f05bc29c563d892e0fbab1dc7fb0fe658e638f87d8ac6f027404f8382aab31d24aac5635882e107c02b8458a9130c34a44563392c6094616988dd07321c3a127c239049e09449d5553d844654f2b18c1230dbe136ab17c4890cca1a5ab16c11b028558ae00682d2ac530e345ce56278f021c9ab12c8db12f9339e673858f1571572e25195caac470b4c45a887eac4322b4464561f903a0f32b0ec3a5178d586e474886f028921b6387886d12d958662ed85e50e41568e08d802f2b45585e42188e8ac2b0e64663561391d258464378148ac1f20cc432560d802e007c068560b8cce1a4ab04c01b01a1581e2f185dd0cb1033e00b801f019d58161f992f50d25580e333869707324e92b00c5010db24baaaffc7590e1957f61e083bb058557ee3338982abf3158c23355a5885a4c3a6c0c8090ff23604ad255f780e657d69e886429b9f0db46e755f38c064c92aedc60b0c8521564a888552bb557c637393d2abdf04740a455ed8dce17a2af5d36107e157a601483f126c201caaf3c8ef10f9501e33594072749579613680292bc723a44268074abc3004c1224cbb868e32eaaefc56d09c9577628a90c8abb7022405c55d98cea027c14555d18eae345a6c0d5d11b01575e08d82f7131b574ca1e898caba717bc17b95d2abab23b441b55d38db6571aae8c3bf07824f22ae7c6530f15573600d80ceab9715b499955c980ae1072671c38b074a338aae3c7570a1a1c32ae2c5ff25c5570e1cc8bb8ab4b0f041dd95a4ab8308641058198ab7f1b9c39055bd888e17ec1fc4ddf826e1bcc1754dcf8006001413c92b305a53606ade8d809b9718041224dc78f8a304a6e1c3bd078256c26d7c285050636662ed8015048936066cc8dc31b8e36041de820b04260efc1dd8dcb1b9e377c18a8daf03da073c5378a7114e60d241c68bc50e362a126efcd991b96373c6e18dc70416084c1df83bb1bbe36bc0f681cf14de29cc6f2c34714a1377e6f28dc31b8e36043fc8807007e4b1c6ef878d0eb20ef41dd8de182ae2f126e7c2931bc1370e6c0831106060c3c6e58de51b8636bcade8d992b7e4e346e755bf839e0f5c28a88dd0eee23944b98de0ab7b20243fc83c107764c9cad255bb829250f438655b98dd20b92adbc089017556d61b6866723e556ce3ab829cab63024c14155af885a182cad6c04d080d56ae2ff83fcab5314ac9ec559d8a561104acdc61b0839566636f812309b1534e2ff844907f93606a4795991b864e7c6e78d811bca534c6d7959d005e1454acd86db2b470b44ad0c86d1165566eacc82f71b85534e6f283bd077e0eeca69803f2b46370c12482f10bfa371cad083688897112cacd55a78db61c32ad2c6d5057956761de83bf022a046c1718dc298af2ca41a38c56ab3717ec1fe4d81ab4a08641058d8126fe1804124803503320864105959a9b034e7c6e795a52b3a1fe44038de52b4636bc28a95a72b52377c3c581970aba36042198c60ab53086410587890bfa52740cd55a7ab3a568cad282190ff2082c403878d0bfa092401a8198ab4b56741df83bb053a0da46e3834906962c82ad1cde5077e0eec01f82490bfa377cad0829d06d21d646e355a18ff2201cacfd59f0f1956763fc83bf100e0eecacc8dc32b3a379417b82f11b5e371c9b683690bfa567e0c7878aab3b56646e1821904160efc1dd937f0c0236bc12482ef006a371c1b4959b8f02066a96cc03525b156661de83bf2b2f0b9417195958bba564e00b8248ab230efc1e0958f80aa097aac6c39f0791562e1da879d12753116ac58c53071a3112ac5c393073e330aac4c8db0fdd561e271853e8ddb1bc437655858e620b241a2831e8f9f1e743e755838e5e152c3af55819fa6)))) (q (q (ReplayFast.packedGroup 6 0x13f44b988e512c61c243e28dea8f43339c73485ed2d4a363c3d08df71bda0f5cb408df309ee25cc47289631bc61b644494de3ad4a364e9bf8df891271f0c38447a199ce39a4b408d930f4239a467396811b2638542f68de31be21b5c9bf8e7509ee1b7c4498e1106d604ac18482e89c2b39a4306860b26fe5b426f8c497005a0f5c3338291047624e4440930710a2237cadb85a312e5378e9bf8e7c9b27199c11d85ed1b260f5c6f896c91ce213f436c940912e5364e3338291047617b471f96d71bc6390a6c7cce71cd217b4b528d8f2d024dfc6c98ded1c7e5b5c7218e4704760a443338de387ba12643e186d9260d364eb528e191b2637e43ac92c91bd1364e24b802d052238546f18d929c33108421284332d2a06346c54de38cce0a4424b802d0bda4bdc1f788e910ae1684adb4d939cfa364c18a8de29c2b0a4424b802d2d0237c47388d930db236ea6c7d6a51cd2363c3ab8df51c8239dc6f8c3d70a1e57ec97a89729b1f5a947348d8f1bea390473c8291005a125c18a8de308421094b4a8e4e9bc7199c3a685ed25ee36ec3dc86d72735363e734875d1b1e39f470f860126d9363e73496a526fe363a6ddc667047617b41eb83ef11be238c440894d0c5a1a4a6c7c4990bda391c6fc802d085e0fbc148866711d24bdc42b95b7038a36ea673d37f2d025a940518e690ffe1fdc10682150b765a7c96f87d7090a4e7c1768309070607cc6c78df104760a443338de31c5e39c470387c506da339a6f1c5ed07ba1b64716937d0f8a253c98389632d9213e43874d8f9bf239d471a8e110dbe048c6c74de18e0a35b26e3c03f048136ee2dd955a9b63048c16948f58b7636ea386d6c311c1123e3178880816f10cc49340079b7a23d40038e691cd617b4b40803f271a36c49bf848f016e239472c8e5f12c64b2436c84fd1c321d6438640b7816e36f447a8e6b0cca022cb40938d1b62125c0038e690bda16ec2478dbb91d2238c42b894d01761a5c0e2969a9b6339a43ff87f7100a4dfc72392c91c2a1e343ac87d91b8e38926c7c36d2cc535f60e285b29abb1834025826b04a92dd618a87d8800f00b4003938d1c75001e0168e6b0922199400480071cd217b4b40938d2dae38fc9bf8e470db24c1c3e28e249387394ca1c8de291eb36f473487ff0fee083410a880511ea38cc01f92db259239fc710878d07aa0bec3ac829d06120e046f0493b8866579247ac2931c591c3697d870c90c72bbc0558a428f434dfc72346a59cea1d6470e456387de135e2198425085e392c6c78d3b1cc5123e26b848f1cb213f472f448f9cd21fdc402959f091d135eb548e56891f122c26b83ef091e1084a0844d7891610bc1f744a98456208c1e693292869123e7208e5b1cf239bc27e96a8839b20cc26b8880816f02dc6de41218b7a16fc306860b1b6250e46dd411f9ace163c57740b7ad023984b638e67016e13e473640b7ad8e399c72b8563016e5b2cb4087f7100a16ec3c5811f1cc2158c2778d66823f16ec73c8e6f09f25b3a05bce672d8e02dc72b9681023e16f42dd81211cf239d42778d5c824339a43ab8e6f09f22dd208fce69031e39b43ac8e1a816f399cb6380a31cd21ffc3fb96832d025b341eb85f1005a125405b811f1cb2397c27b86d907e6237c09088810fae12bc72e87c3138504862de85bf0c1a182c6ea94391c91047e73485f1023e125401684f7091e23d41f9411fad02398205bd681016e39643328e72816f175473396c72d065b3424a802d1cd217c405184f707e6237c474890b10ae5b646be8e5f2d1e363421987a109b60034005811f024212a435280b7039a03ecaf4826d259238620e6c863096d02de24a802d039a03f405b44a98b7616fc25447a18866125401685f109ee0fcc46f88eb0b7a16fc3d096471c9250e46ea826b2af11e866be85410d4a1e8424a802d0be213dc1f988e512c617542c687090e9e1d5449d893f12525b740fd85c8adbb241c25b568f831a5a0a69dc5bd0b7e5a3a254c4a91a755b66b6386652db239fab6dc0e1045253cea798104adb35a0c0c696c71cce5a0cb6684f71cd2158c33285bb2db236542198d22adb35b1c73396832d9a13dc2b185bb2db215746b356d98cca39a43ac818f1c415b367348e3b1c8e5b343ac818f1c295b5e2de85bf0c1a182cb6acdd1287238dab66ce472d0238fc27c85632d971fdc40296cb2d995a0e73396c71cd21fdc402878b2d0638ec7238e410eae1414b6685632da75a0471f56cd8b76359ab41c8052d8e1fdc3c58e671cd25a0cb6687571cc5376e2de85bf1bb650e472756839cd239e4b698e5f100a1fdc3c596cd0eba388cb6a96830bba4db2b6ace790b7a16ec73a8d5d8ac615246ae56d38a1e140c73c56d18b7a16fc6f394391ca95b36b668e5f1cf2140cb4085bb1cea5b3e2b18d66ad0716f42dd9682ad9b1ffc3fb85bb0a1e359c2c687db1add364e219818d1b255b2e0c7878cad9316f42df860d0c163774a1c8e50ad8f4dfc6de4b758ac616ec2de8d5d1cd216fc731851d1c9650e421f8dd71b1e09ac5ba56c58aba1c92b61c8390c815b06374812b061a0ba20d3d5b7034e24cab5fc97712795af61888242ad77013c30a8404ad7316f42dd84e727c20074b5bc5e326ed5ad62e296b39dfa1d9ab58c91910815abe2ed8288ad5b015c9bb56ab8ffe1fdc2dd84a50fb2) (q (ReplayFast.packedGroup 6 0x13fc6ed86c51c11011eb5c8da90c561e8428083e11bea5ae46d485bf0b7a50e46cd8d830c561e84013804704da330438493770bb21182384c3dd1b36360c31587a1004e04842dd85bf0026006c4e184610bb6180c2418e091baa25c433288df110208f46dd8303048111864e19325191659146e6404787c237d431587a11bee366c6c1802719ce16f41ee84610e9a1d5c3a78ddb0abe108421d8e0912e2237c474890b10de213426c84db028a06ac023446187c237d437b85bf0b7a50e46cd8d8302421fdc402862b08c21e343c587090c8a252447389711c12271630186c580861b12384cd9b1b0610cc7048365273d11866cd8d83024211843228421086a50446ed44618b7e354c2dd8d67138a366c6c18121128625244a3888111ce258c23089710e123754704858d2d3e37724e1c5bd0b7e270a704c5bd0b7e5b526fbc11d023637dc6d486f31b753806210855e9b9b16f42df8dcc887f143427a843e9bf34e640a14df78b7a16ec08a811d09da36a26fac5bd0b761b6436d8da926ca36ea6cdcd9b1bb317646e4c0350489366e31596ad1b3636ecb4b8dd91b5233043d08dc92da20bf43ac8df5271a38da6fac6d9023a17c401784ff2b7537ce27f96a89b375ab46e98055043620141638d9b067209926f1c8ad047a2204169865f2ccd366eb568dd327c6366c6f696d105ee0b1c6f14ded86224b626f1c19706b250dc6ed92d9053a1d5cb684d8f8062043404241218c0a18343058d8f1b065ab40908d9a9bb35ab46fa41218c1a182c6c78d8302420bb4302949d25b21774b6882fd05ee33046dd8dd31b8b0c94173801d2c85363e31587a10c1618346e296d11b1e0484176860505ee36ec6ec8013048137669bb96431ba536ee2de85bf1b7537160908d9385da523a023c07900ea088402480472d62149a6c7c62b0f4201946c24d7ba73e16f42dd84e7003a34ee1ac82648243364c305860d1b3604842e5c51509fe10fe6f696d08243366c305860d0b9616f42df84d7024250e48648dc52d2e512c6d441219b3600bc2e581210c16183421f96d109ae0fc446f88ad0ba218146e98d3b2192380c374830705ce35e600e82649a770c641928e0302360b4221fc60b0c1a10fc6ed81211a7610cc0cb8d829a77366c017860b0c1a10fc6ed81210c12181c2e585d10c0a511c1f887550c6623a44268d791ba64ddc69d804500ea360a6bcc02f07e223944b1870f067e339c2de85bf287235e449e88bb2192380c18f8303064a2c726bcc5bf0b7a50e43de8e2699cf16f42df8d7b287235e221fc60b0c1a18ac6ec8de32da210fcb6b8df30f4110fe31587a10c1618346f196d10a82339c09086050276086c106819b06b210fc6c74df59ba60154b214df38eae172c2e8842f2661378e305860d1bc637b6b3e8da89bc737b46f185ff273937c642388669bdb0c440904dcd9c4e50e46e64de3adae10bc6ec85cb0c56378a6f4c8e3129a1a3a6f1d44b0f413766305860d1bc65b44b3e8dd91b5213c4b6b4de38c5614343d04dd98c161834315967d1b5213d427780072d92571464541218c5604843d04dbb9c0650e46e2412184360834090813b033936a62de85bf1bb250e47264d9b8c561e82090c62b0f4204846c2c13b27dd04866c296970c1634ec726818d024236a46cd811d0c1a33040a4939912da36ecb688dc98c020c2ca4e4dbb8b961744aff4da98c16183427f85012dae534cb684d9b8c561e840178d93a71a5b5a6c2cd850436201419c860b0c1a18149f78d3b1b1f4f8c6e94d858c5604a609d81289b0716f42df8d8b2872360a673c6f70c1618343fb88050c561e2cad98dda998316f42df8e1728723722645c5bd0b7e366a5c3d2b71089224e049828690f300f496247a19b7a04a69bf87a1025207ac3f7c7ff0fee16ec3ec85b28f43001c6d246c588764b122b1c229274504a63ff87f71b7a5a446de8129007e4b6c2b18e7f1cfa1f2471a45638ac61f0c3e38e328ac739ec3e28e30825336f401f80071cd21fdc40292db25921e342b18da91cf639f470f875918261b1499285db025237dc1478e308d8b387c10d880506763774660831b1c121a96095830929c64daa2b1c7f7100a00fc96d92c90f1a39a42b196811c361b1435285891add1b167348e6d0eb213e46b74563841a4b243fb83d5007e4b6c2dd8d751a125a0435285631c4613e46b445638b760d4c5c341db8076372a05cc03f0489001e6de8e6b000e339c71e8e69000e39ac67387a11126158cb4096a50172076c2788df283b75a949bf8df90bda00b4217803f0eae4beca2340b99cd239ac2f6802d092e001c67387a10ac610bc1f788e3129a23a442b88df11820f5c44985410b0e1fdc40285bb04760224148866726fe36ec8f980b925ee56dc34988810f160ed41b58c8b03520e6411086c30d8a18240ed88790fdd224e2b196810bda5a9436b8d85005a125c21783ef11be230473086d90dbe4dfc7088df902560c248f9836b05d1158eb4096a5112636146c785631be5363eb5286d926fe158c6fc4d85ad021ffc10a8e3f0db21b7c7238e0107065b02449ce3d0bda5a9401684970ac637d4449874d1c3206340c783ef1b0a37a4474875904da21346fc930f00ea180418a87271bde0114b5b4563892e00b42f6856311eb199c1488089092e00b447a48938bda364cb408df307ae) (ReplayFast.packedGroup 6 0x206c5c44d9ba69e366ab8ecfc90eb23f32b8dce931f9210cc7d05719902a16642e24c9f993e12e2b8bc5a1074a5acab8ac17309d538867109210ae270b549eb54918166167ca48407380e620de4238836a92308941ca9490ae23207c2e4570f903e1702b86c8bb06455ac653783a5176d3efe10084b89e333efc78c55db8aa65ac29e8c04d27a2576ab7ed6fd1e515c2e1ce96b2ae1312244995707838206e4275570582f20ceab81cf2924c210b491a570189fa4422b7fcf352456109c91d56fda41e109c91a56658c2a5992881d0f52206109c76656fb91720c8ab7ccb871ab90f2611183a507915bde49188d2adeb1e2432d56398ffa1fd4b1c56f38282507ab78c8bb1c9d21ce40a8872addf22e4ab356ed8a2a0c6c36d95a2add746a4778843322f95ba61b3865aadcf12941fd56e5a65e0cf2b71cd410d123512b70c81b2d355b7e344868b1a315b762d387d6adb307041c256d780c2098a5b4c6890d162da2035c60d1aba01ac32156d5ac4a1d9ab68c7012cda17226f0c7011bc15b3e3988e509e333cbc78c8f0cad9b017c299841cad9740fc70e9072ad33004cb4c56c9832e060429e56b184565ac2b61cb092d862c12479c8f30b915b1e46f88eb080d4dee28a937aad87100c58656bf8806149ab5ec7310ec55ade216843323f15acea1a9329250d5ac64119515250d4f469e88072ad571d6493d56a9974230043808bfead3f007c066569b8aa65a56b5985c8ad231cc43b3536180524d82b30c44500ae59829b0c07326c2249ab47cefd0b915a2e0da8380ad07128c9a0566fad7e1d9ab34c8e7016d599eb33839f070e2f1ab33cbb907262f62b2bcb03162a0e34580565381260342b22cbf1177a0e345e5560fac1e052ab17c7070e0a304ab13d22f2496122c7f15601825e0b9aaffc3832a9206f406a55fb805210cc0258d5d170e01caaf2c03101a156d611781ecab672c445b2868d1715567e5aa8397167d561e01785150db64dcaab6c29b1ab9559602b841aaab71b6c08d82d2965b2cb41f7554d96aa0eb452d551f8236359aa82cb1514a20e94581550380360a1aa77c09b050d53a62ee85d9064a590c00e82eaa80f0f6ca0352f78bea4bda2f3c7410bcd538e2f795fe9b7716246dd4df3805e37caa69c2ff2c0139464088e50a99717ccb22547f8b1a51faa61c2252ac94cfe3db933ea8fb0e5ca3e49178a92245a439c39310e54f9eac893e6932f0bdc4cb43e387820f8a73bc5091ced39262fa8e489bef08946fb4de78452379a6e6c58f1b99354e2f88d528f2b0ef43ca54ab8c1a59a2a2dc02b2cad35c6b458d70a88f17d4b175419851e56d29f7c2352a994e8e071951ea73b06bca775377875a53a22c9c5932831159e2c985669cf30a4473c536b874252aa9b2c26b2a054cc63a09586a61f0e64ab652fb8446530a96dc2252a0925ce1eb897292e30f5c4b8528790460f1a782c035258d39fe07593829cfb20a4a2d40b78be202da73dc03d0942523273cc0890cce09da73bc5f708620fc2738c56d0901179e2f392a70042104429e415d824e057272dc7492995396630b86191019394e37483070e4d39462a7966e9c9f1cc41904e4d8b8e241425c4e4989120faa721c05f08313906107820703dd38fe33684829c7716a42754e378c3e106a718c05b043d12d607084b49c4f08bc073821e9c3b143c28a906a9c33389c70c8e1d085a483270cce191e11389e7138e191e09389e70e91ee9c4348dc21292629c3f183412a4e1d8866109c9194e199e4e109478b4e15a7be4a1c1324e098dda0ba26fbc58f0b8936162a48d849beb19d404f85ad0b5612026f7c6b50bd1379e06f951328b1169611288230b490ece41183b29bbb1a2440986ca9bb7038435084b89bab02742ba84809ba7024c1444c9b904a1e2a4bfc23312fe55bc2dd8c9a9ba308c41ea4c8b8d425a1a27ac4f50a1a142c6458e469b9b06ac6cd4dbb8a86506caa085c29b5308a4ab54d9b844a07726c2c81b2aad360e49a88db264135ee30183fe9acf1b6c1684d53884a514269dc30705cd339e08e811b1c0d33061ae819c96e715245b94c8bacfa38fa391c6e90e451b1636287a098af0bb41214c3b922a25d23a7c6010e9d270e62b8c3a92935714b554709a71a1c24362813b0b7a16ec4a48c8b0a2a4fdc4e18de6991716f42dd8dd11c7e270e27393e1002e00742f185dd1a7609224a4c21b0b7a20142dd89491ba238fc1f2936509ce4f8419c801d2ca5252609d821b0b7a20142dd851527ee379c1f2936527c24fbc19c85e327c523d630096bc8e134e3427f85011c8e1b16300843f2d7a36122e5c6010622589a21fc6011b910516013930e808f011c2f689c2808f18ac3d08d9b008e051421f85cb1c1110fe3d08dd302764fbc9cf83112da214046d493e10bc635ea0a2d38d1c120f5c6cd8d8312e223a44378433008e374c31587a11bee009c09d93ef27fa0514176843f2da20bdc6dd9395064a270c645824703a2394415188f51bdd10fe31587a10c02092401d8c8b039e3732023c62b0f4204ec6cd8d832d7236a41ee80472da2180421f89490026010c9bb8e090bc625c447088390d8a1c24393831127dd252631587a1008e5b443008d9b02764fbc3a7c31104911c266cd8d83086604843a68781276e09b466046c58276118610d820d033510feb5c8da9087e))) (q (ReplayFast.packedGroup 6 0x48cac22c4232381610e02b8e36b083060410f583f8812396abeec98f20ba142c2789062ac730154c0c4fa38a023e8aa22d26f09fe41ca388c5f7005e1454a22871096eb58e4bee97d116ea505a1fdc04307f560f61a48b368c4318841305477903e51dc365583b96962d7c1a48b32b0730cec175583785aa5052c1ac3b3179160ce1d98b4a9da33b441348eb49d073a6c1348e82a1a32c0c589834915fd2cd65b38b4d06922cd2760d0d11e6a09a476050d184da099c86858319de2426c8be95fb235160be2fe9768b05b125c97b57af9dca423c135916aaf5b5ebcbd6582b9d1210cc7bf58298456089452d58279d1e109474d58258c7e18f46b5582389522f3ac10d7d317a92efe5e78a7b07162efac0fc23727a9512e9519416a03b17dca255019a032408427e901cb03b0d4c1a58baab037047427f93fcb033188413155fb84d657ea8ced8190a2a13fc8ce5819a2fe14048ba4edf8b4e070a759c6d90db63b7a755d8191d4a3aac27e8eb2b033606428a84ff1e59606678a85011e15605e36c870eb02b1c6c32c58138626066a6cdc2251b3554d6a9a855eac7358e499258118ffa1fd43ec96390e2e5032c07c3650f1d5e662a99798b01b58e4122580ba7ea2c0ac04d80904da099c8615809a32609ac84a5807a32642541358ee8b00b45cc77484332325600e84b919f04d63bb2c00cb5b0b362972bffcb5f0a9e2d6a6a5c63f0c7a352ab93d7271d995ff677c91d1086646cabfdc5ed0bea487a06bc4bb01ad5fe695181a0afef00bc28a9372af831bccbe04b758ffa1fd45ba50bb809a012c85d57efafde2aec5e4839519855fd640f9684afe715649a457f18b1e34fabf7d7ef07420e2c5dd57ef94ea0e2455757ed8a9e2b62bf5c199033e05bc2af57e99f96474c146910eafcf0e2c1d08bbcac4b2074b1283ccafcb0e5466257e3aaaa139abe9d7d315020e2455a57e1ae2218e4b4257df8c721b3282fd05f09fa40f2beec31112815f6e41083ccae1f5c3ca3ad4750d915f662138fb2a9f3207ca7c57d78456208c2e49329293d5f5638d878cafa70e841c58bc2ade35054b7893d6afa3081c10b8112af9f1cbc29057cdaf9a0e341d28ab6af9b2be41c58cea93231bdc4c856d190365b42be5c59d0b8d5a3e40d85492d1e3612be4c20f042e0284951548b9c9e07f41b951ff8452522a7dec6ff0a9e1664a5249799f7a47fc4bc8499092a480aa45c0ad0b3e522ab12d6250ec9013e0278256a7f74fec2f457c7a3261d5c8cb5255a31e49643ac9254af8b08ac2e457c392aa1f2ab4ac81b0e5e1524b4a4c3f8ab230fabe0c13709d55efe0ab93dcaf7b16cc253578b85aa5e2c1c057bb902a3932bdcc2292dc1105620a8062943b1cbc50e55cd881a018a6d8c0132b9923ce36d8db0914b1684452443791e610dabdbc38d155d5ed630f841eaf67122c82057b181ce018a918cf25246210b492a4cbd8e5e1cc465e57afaf5e10bc21a8ef4af5f46ec2188efeaf5b476c8db84331df50a2e337828aaf573c94904842724615ea62c7859b1a455e9e792920908664952892c61f082d448617991249a1b343456183991995405e8b6901705ee4482bd2c34f19615e8e336847ea7371ba49cd57a18122023c10f579f80b6106a7dfc72f08063efc293579d8cde0a1a9dac2c927695e6e22984590ab2107abccc54716fd5b26ab296c8af2f026c10f57958ab252cabbbd2a32eee0082b99c54f2e655e4e0ef80d4af230894b67578f8aa65cf2bc6c2d527ae5e2e1078338af1305e41f2833cae4310cc74b54c38b425c84a6157878cde0a12bc2c6890d1631dabc1c03b11f15e0622484a6ad170b74b455635ac6a113abbfc24d2acd5df61c38b00aef3100cbbc85c8aef7185c32b5779920a53aa64fc0e3193d5dde0a88198aeaf0d64bab577589be1bd2b85c34f2e151afe2f185e50d7d5886b1083aea96f0b74a5b5773aee629b41c58b9aaee70e741c38a7082eb0ce419b817504c55dc61bf94efa9de0e02b78c1bd050d2106b788840ae7b2044112973ca71706a41c8938aaedf0b541c0576d8cde224abb5cefd0ec95cf61d585a10e025cf42e249418ffa1fd43ec492392462502bb4c6170ca937be35c8deeaecf2a041d28c10aecb204437f8762aec70eac5395761a34245dc24b8f84aebf16cc25756efadde25d21f2c3e50de617a2b36c7052cd95d760f180d4aeb70d24b48575982da0d7c9e7575785b253923f2c7a3035e15a23b4c6390c7e2c423b2c7690fca1d92baac1b709d55d4e3fa88030e3a0d943c65743902a5d0aba8c16f0ab614f2ba7c1b703dd5d3637f87ccae9703dc10f49cf844a273ab99c81b0e0a165cb9957498b4e160aba3c7070282145aba2c7312d220b24b4d897503f222e472757438b3a1702ba0c7050e022deab9fc5970b322fc2b9ec92d125625dc4aa87630fd24eea6cdcd9b0b855c5629e97150a6d5cee9e98584ae7334dc694870518d535366a6870518ed4e7692a9209084a48c2480d39d12024e8a64fc167193d5cde383829c90e3562c43857358e021bfc59448a5914a1f3a64fc4030e6a327a8c0d193230210948b95733acda170221cc63f08715cc63018601245d5cbe2d594c0ae5b206c2e4572b815a29d2b94c2d525dd5c9e886843321e95c960bc833c8fa322943e8572382ce1492a0ed41d0b8d5c869a785c4ae3f) (q (ReplayFast.packedGroup 6 0x11ac2d386b1192d64e63d69386b26f17c421995e8b26b17642f18728aa07098412f85e12a0564ce1d48c74a8eb51d4a2c5931a3d60a44877430187260c02c97c81b0b8d5e5e14180972f2d53dea7b8322b25b0d4c9905685903e5a14c445927903e4e14c44519d8ade139280cd19d20315cd6b9a8b2e9a9b649c7e646e58dca5cdc6a6592baf825562c94c449006d631609198c4b24f484424b9264b24b483424b926099531bfc6544bbdb24a2fc41c68bbcb24b0e8c1c48cdab24717d42f885f72505352e6a58b670c722d92c90c68b0d1a35b2c8fc5e10bb61952c8ed2d32539646e72d96232dad646639f8338b22f0b5c19a5915aa6607b2b08d61104a96206404821d0ff2082c1e083bb057a1b5499398810575644e9939880adf700ac0e780ba8c87183432154958efa5252b4dc03302ba078497341f98aa6206c31f834b049a5a44b4d897503f25beac07c71b301d64463338696a9c72b642d08d44a9170faca2194e28c8b183418d82690c8a250c95b88ad04ae002c1685159807e4b1a80ac23b011220ca7dfc0431f7d2e9e5d389268fa320543e8500f823a140426dc6d909b522de45b901509fa403a45bc51509fe45620ddc1bb02710c061a282c90f3a1c04a4588b70601522e45c88c52915643e2d0822529496436c4493292fb516462c8941aa9330894a4c58f78ab24eba0dfc1bf31ed634601898d0b21705bcc84c22d0335641e1858380b2070704a7384e9320564160e099038f6e0e02c80c367278d63fe30d95c8a6df1cf42ab936e87f317fc1fc58fd8bf21c82c7dc6e7275d63e62048c3f100612fac7bc1bb004163d61b2819eb01f2094c0758ed88e263b2c79c6b12ef563c610884bd0b0963be1088584b1db169c2534c17897e13043fe8c16a9cf0704a7347af8f5e1ecc2f458eb8d624b82962c041258963a6295856d1ce2179427258e78546588ac72c03b0199638e2e895c6b1c30bf4a7158df8d62637641586d4b1b720ac39e878ab1b31b0416252ff85264bfac6bc09501a163562b698d38a561392c68c0950041633e04892e6b19b12146bd58cb811e025497053fb8c0a195a096c12d00410f7e1ef83f527f5632647595aeb18f00a4af1d5e307dd631636f82d0b18701ec9e7493b809624eac60c6a10b365a32c5fc55b00f162f6b888c690a4d21063e285f30d21046608c811702362102c5dc03500aa0212c5cc7130e3237bac5bc3bf0e7e2032b28c09f2ca162ce03098b2b16b193432385e8ae5702bcb9558b38c4e106ac58c7450a7962be2f085db0cb162b637682e4ae735ce4b9b8c610e02349a836d06d2082121c82757378dfe5cdac55c6ef0dd62032c54c741101a1bbc29f46e59a8a31b43808d428dc71b94371880cb14f08841d680ab03b962963008728b1471b6c0918d672cba1362c50d3330f6a19d41c147cb8f3616443e5589f844e0e8c664589d8ca61b52a5fc227297d626e0a9815b0bbd62661c081390f6e1ec4272545f902a1664383879d28be1702a38c0e328e1625e355824d12b9625639d87390bd1624e2009544b12320b41b18dd0b11f100429346cb8d421b2aa51c227294562361af930ab117194cb3554a3a9460412165c2cb0641621e07a86bd30de130ab8ac64b310d326e3d587a70ff6155c64d87192e2a103c9a15889903e55a2c43c6512685621641287d6b1071024aa2475f903255a4496892f12ee256c3af87ed0d9962067828112b0ff1ac441386d51e0a03ac3588827045e044c06292c70da961f63898c9a80f31cf429e407780f2000403b587b8bee237436d943c834f125c0d3587997920d4c5f35863b0c62d6ac39c62310195d06ba09872b0d73114c355877a75207ba7dfc6032589152e2a58fbeb0eb05540a783c10bbe087c0d994d6b0e70a745bc8707171961c631c8b2ab0df4ef4158586d844e3322c35ccf5070e335abefc8192fbd3efe35088190c721b344ac895f12323efac34c16d0331411682290569f7f241c7df5445a88a48b2b5fc72f0a965afaa62d4c5020d0536350814cb0cf02140288057098958a65cd96291751619602b8084b0c72de431c8b76adab5b541e658618ce211eac2fc7fd0fe21b52c2ec6490c9e4d0ac2dc62b0da95f8640c97e0adcb05e472d92d32c465b92a8ac81d04564c842a9951492c319343239342829b20844b083c6828f05340028146ad1b207cb46513b823a046c89d5859871a2962822d037084a4112c2ac3e130a92cfe52d8b5507322cfac25c38d15ed605631e86c8b01b2cd48c057578466055cab881eca9a717cca6954cb8056532a48bc589122d4e6e185939aa96f1edca5b54eb8d5653aa73bc0291ced5cbe3a19756ad171ec4b4557058f565cbab6bc7492e09588e31396d6a66305cc99841cd87ba0732b01c23d2c4554c614796029a570f04a984d218ffa1fd430b98150fb132de690984b0a8634aa5bacb7500fe6032651c6bd0d620af259acb35196e328c67c4cb7868e0d4c65b4ca38696328ac2bc4ab0b61605638f9814afeb5fd4b88583b8cbe0a22658d83b19620d2c1a98ca0af335e64bff4cb199620d1c67958558c3e17a2c29d1951f06125c8b9585190361712c27c68f25ea0faac26c4951f05612e2a78d219a4e15246905849976209345ca57e78946523253bcbcb2fce29dabc4d78925a5611ec2391ef08524832c23c42f0846) (ReplayFast.packedGroup 6 0x5c62d12c62b3445627e40b989eb447209c36a589d90566272d10c0e12945524e31e9492afb7089cbed5a1f842e0ac2d0ec38d30d90dce0368f2686430dcc1905a158ab66852d0dc6b70561686640e94a2b42f0064119815529ae55cc05f8112b42b1cf4a59816f046a0ae41b3934b033a00ccc3257ab8c765eaad09c3571ba1684600c8961272d66de3fd87f3336e0e02d07c01929760314a995a0d90365a42babc019021a5d5abd1c6bd2f4568161c0837d2fbb19cc44957ab84561a84a495433803220ac3299432ac370a8c15e50698eda1de44064de98b9e37a25b9c54f16e53c5e0178f168c531cec314505d805e047478bd61b07e1263e82e898f2fba41a2215d7ab340a10ac2118f16b417208ca515a09873e2b8a796c26b1fdd3b8e00c87b10f6a62d2759ceb31dc61b7c7965a07a4a61b7c8a95a059e1210ae215843123dd680e01492f6a42b1424279921489df141428184ef243568067c791cf03a2409a075c0f506ce03ac15d59ff8b0a15fc3d585b8b3fb298c5a7971716f5524e4109492b3f767ec77a842d237567ee21384251dfd67e6a5d81ecb3ef17dc1f855e98be257a2a88c2292a2167d61b382c4993f1aac64f59f38b2e0ecaae7c82b2b9d360e4118d82b3bb1cd4cee538b8b364e2a9d1c90727455f5641297d4b3e320b441582c0b3df0e949fa59ed8996145acf5c73f067567a611a835d27a9679e11a93d4b3cb166425459e384d2431acf0c4cb33bf14940fe9464ac4f206c2e04fc1ac4e3f0490284911f5920de41b8074b3b73e84ced8fc2b3bb132cb9159db89fa3f32bdcc63f06965ee26c1cd832f8950262f88d530c165022b46c6a32d19649e1149926a82708a4a095329902a627c9949568aef31aacbbc59d986925452cebc3532e2d67564178dd0a84f0e64a1359d386fa0dfc10299d18fe20f52be1d7c312555dfe1a1977eaa7b0e94a9e59cf845a07b4ce6c20f03395a26b4483ecb397208436659c98f36205c3e659c7856e02129d2c21510194ace1b682d325664e92cd8c1b506f9530ecd89888a387470c21291daa48b004447d84689223491448891fd09223e92488c48912213eee40a94c29223125c7dd433785aa0cdc19a87fb12213d7e7af8293214567162fa82910d264bd449359c38ff61fc43c7404f8c2a013ace0c3c3058941a683484ff24d166fe3fd87d8b37b109c7d849018b16240299dc589130d1f8e99d87e332d55f762a097dcb37708a408159b98452544ea8985c6a213442427f8ffeaa8308a4a3b45938b42089440a85430b2655042e2546d90320384350863b28d966de10283d4b36b08c49ea523d891248f2a7cc6a129f166ce96d88730d5166c6497885d2a7d66be149953eafc3154cbf044cf9066058c2678524b35b05bc2ac8538a4cf499c90e84fd24e966ae3be94e08fc303d43f059a9845a055c0f8591985aa6462cd3c73f066e50ec0ba59a58362054c0f858db8ca6155cc6d59a3846207c2cd0c35f1309667e116954aae9f08b4ba757ffaffe154c2a68b78b33b1c743c846238676188c3a495c8a133093484c41f98e6207e2ccdc35d2dad2d065a0830116c166662cd9498a413482492c851520a55076112858f283965ee82d84ff24a510de2a9863f086d2bae2c5859f0b2e2baac21c09d090557b6311873d2b91103e358984287c30f8420795ed32f55d2ebd0974aaf131d24bc459978a9e2ca2ccacaed1a065c5c6b65993904a1e4ac8ec56d0b65612e261991c9a1b3434c258ab5074a33a2c25c38b30955c96b929991826e4b4acc7d32f037a4b9acc6c8250e51662e37384eab313025c04c8676b30f200c3fa8792b30b1c4c38c85e8ad575aac93b5983845a61d40ce495792ae660c81185092061660e285850d237d66061e080ed013a087a5bfc54f0a862dfab20c8292c8141d682185052079419ecc090670a1241d2cc0c50b0a2a49eacbfc287050619cc1c0597da6fe1e42c92d9251f9165ee39e853ab2f340fc286922ca0e765e4cbd90730622467c285901eb2f7142428a9064a0e741cc2859278b2f30c3c18a997889c700bc1f7417387c2103c0b984e2b2f3467c28491aab2ef1b6c16944e38a76138c2f45975805a65ce2f8860d165927864f1834913c158ae1b6962b04f165c635897b4b2df03acc75596d82de1cf42ad853aa90f03842a39487120a6222cb5c2250b1e171acb4c5ad096130d61a58c34aa17542cb885553ae2224b44789552ae5b08a4b96596782da1a52322c6db05e21912a26d44d028d5c963a49724b2cb15b4be05963846a61a2ba2c6392e8965860259960b23b6474a1c536d8bfa4db2cb0c26700e9657e24b98cd22715caeb9589f6a5bb591c96e8d5cb2bb19c42b98480b2b7027c33a8286b2b362ac27559578dce65562b684eaae830bb4ba05953a3ca14548dc588d8e7e6232ca8c59b0765531611383a101565312ca7c2d5286d6536147869725864e92ca5c1a907320772c80c82d320157160f895c503d965266288c5d07122ea2ca3c11509d565162199360b28700bcb0959418bca13aaa90c5bd2a4164fe37682eaab771b6408e95ba83f70aa4131412d845e07c2083c0330259040608081fb020d5d162a9881f2e8964f610582190335244610783808a33171428c8911125554f640b81ab0b2a54f22b5c5c72a8215aa1b9c7e906e564ee9c68452992f))))) (q (q (q (ReplayFast.packedGroup 6 0x237c2dd85bd04fe69d46a98da32c121e8417f8e2f023a0f7417688330472375c19282a3048d354e6db8dff05fe36ca13fcd5305da09fc7118e1305fe36d4a0087a09017007c144427f8d8a09fc10d820d26b109fe2fc8d531b6e37ec37482ed10161ffc10d87f7042a201494c96c104fe0cea6dbc2ed1b6e0bcc96587a09b6f0bb46db82f71c6a4b2c3624db79b6e692c0948db6b497354c9b68e129aa7354cb04c2ed2595564e00982629aa70bb473487a105fa564c3628709008e4e7c72384251aa623a4426935f2c12365aac9c7a105de0bf40948e6905da16f42dd95931c22368c9cf93f71c8e4d7cd258d96ab271e8417782f905da564ad25c93b12e1564e125833f1bfe1804402821b06761ba4ac982e684ff5224d2585e907061df413f932c834f0a440d35a7785ee5772b04c26d004e01d40a29608b4eb4db40945a73805e5132d38c02f02964e441f65a138aa615246964e0f8b7a16ec7078da31ce5650e38785d526f961ee17b987aaf6f18e431e8a66ad4f5edc56a56738be200bc1f953e1b2864b929c4c26b086655e265dc35319754d666d0819c94934d645244e2d927602da6d3c0071b4d292652493891c5a5a9a9c4c5890b76166c2cc8af29c5b29242dd85a12ce5381e07086a10d124e226d0c21b041a1df4a08844d033135d617681469ae316f42dd8115023a139c73a4ce78b7a16ec08a84e719cd356636b86d90db64f847034d0981c61aac1504d018a9235ba524c5bb26b229246068c010b1a2fea606c5990b123032524c2150b0e08340f981f11b424d646b88e2d014655ec2dd85bf149216642c485431ab228fc11480e11a02342466f85c89a13206c4118d7531223422680c7f7041a16ec64c839b2fe23422524c2150b0e08340f893591c5a1fdc524858d1a0232341cd8d072fe34b241ea4d01842a66a266fc92f10ba66ea524c7ff0fee08542dd8d6907520e8c1cb8c871a02337cd098dd12d16329c1c04a3f947e166452453598b0e1ffc3fb87dc9b43161c10a8da133524d62b04c04b008d4d666d08587041a08549659395025207ba6a4c35114bd34fe69f85990b12352256ed35915c6163456e4d3f9a8a163469f53598b1e16846a44da19b4216ec96fd2df0b365fc296fcadd0b122b6272bc04b009a011a722c0132c1136866d08e6b091a395a6d0c5bb0b7e4d6496f9a711c8a12646d05a71892612546d55a298a9e3ab2996c35f0e7e62343c9861d299e098c0cf929526591f6e27586e70f4e1f6a19ec33b067a0d6417459b78e0e168c3e657b7af6e2aeab91c7352e4561061ab99b72f160ce43f89a28a76320549d889891262170238ec09b0322610238ac71d0e2a17a2bc4d7892c46396ad37c6db0be61f14333870f12ca2304456962ab4db0bf4add5a6b823a13fc26c5a698bee143c24987c3107624ca391c5f90efe1c8ad33c1c10f6e59c41c0995b262a539ad32c29f0fd653faaa3c0ab2a8d698e2ce94faadbb1eacb6e5a618e7a1e3aba2c3452e89697e40f86ccb4bb037ca1043c98b2a0f22d2dc77f29c1629e9a698a6b4b3260c0cd47298bf21ca2718c05f1c61695e328864b0bd152b640f94ac90ef02b443b5a5583821edcaba84e90701694e2ae988ab4a354cc0f7432183fe08041905a4f890219c43ee5a4d845a4fc40f65a4ba7be18743625a4981e600824c2c3591309691e0db85ab335169161d094fa9f7b08a47de5a43818a56d2b7bc22d041e07b4a32c0bf018a260a1e4c1ab28ca5bdc1e45a17ac46130cc59542184525082000c00100160522af3d5e7080924364868950b30b1eac3ec579381225e4acc1d5752d06539aa74c8030fea1e32124c30329d20922c8ac14f342d63462a197d6b0e7187cc3953bb87524eea00cc019330562e600c9984820f006408358b5803263423d7c0190f5d06fe00c81beb1370064c8a5533803254cab8ac0192e29326e00c8c9a92c300644b0589580326252c3ac0193135617600c9874a9db0064a765811803262e2bfcc01930b95f2600c98b4aeef0064bfc544b8032512aab9c019302155c600c97c8aadf0064bbb4def803237ba4bfc01912fd558600c956ea9b30064ab854d7803255caa06c0192ac14de600c94d6a63f006498f46bb80321aea4dec01913794d0e00c940ca54f00649bc41f7803207da952c01926854a8e00c92a493070064951495380324a9a010c019004117a600c85e890a70e4ca6c432191aa234445d88c506411bbe377856f09d902f605e87c310a6215c4b189530e1e17544c15a418922125c8565a3f8882195ac4ec55d330e6272d1ec5871c8168ee358989cb47317d44c945a58b1e1692d1bc11b0db6580ad1acb7534456876d1a84aab2c7194c39e85572cd54e9610993a4914b08944524fbb844a3eeac86c81734394e2e112938aaf570d4cbd552158a0a4852bdcc7312f710b2e115990c82c3058416554bf81c252fa64fc547193d64661ad9918af8b208cbe2519d8dde4672ba4c7ab2e91645e1ae9962b18705acc61417182e2645ac3ec73930f9177e00c85de914b205445257798a8e5de2a03c23b280d543e1db950eab9b03ccae6575b903a5d6ad1ac4b10b52120ad19c5f50d1d68c6caf8f74aa23207ca8842a1a93e4d5c1505a2f8f564e1ad16c16d067968ae01695b6b453081c1ea58bf82de62faa35c81f0d4251aca9f5a278a9e) (ReplayFast.packedGroup 6 0x4ac2704d6d709d138162fb94509c070bdca8f4dff8a2a23749c899f69bf705740ef821e9be71cf42ad878e9bdb0d049434deb9bd637b4831850f207137b627b84f9208537ae82f906e9baf026c10f4dc18f3a0e64c874dbf81c21a84a974dbd846251226dccdb917ca2f6c3438be89b735b7c68a868d1a6936de23f847d0ce216026dac73d0aae1e4a0bcc74902f25b94b92802129ae06f410f4db396622c7414e83491641001e0038e309b5b001cc39471d800e1c726d5c0073421369e00390689b4b001cc564da1800e66026cfc007331d3676003974a9b2f001ccac4d95800e667a00cc0070031222e003888a9b23001cb264d8d800e5e5a6c5c007327d362600398ce9aff001cb4d4d7d800e5f8a6b0c007315135660038e089aaf001cc2e4d4f800e5e82695c00731551b8e00386e299cf001ca3d4c85800e62da0aec00702b931ee00392e698cb001c70a4c63800e389a62cc0071cb12dfe00393968f2b001c3ca46ed800e1bb256ec0072a952926003931e937b001caaa496b800e26f2406c0071a55201600393ac8fef001c97c47a1800e25aa3b5c00727bd1b1600393e68b7f001c9ba45bd800e4a9a2ddc0070ed514760039318824f001c09344f5800e203210fc007043d13ce5bf8b7889af2044ba643ed845a39040ce421b86a6153c254421589861172106c0071c62106a094d55115b904863ad9372808f584c1f64007800e011c26b8d88800f36240948dbd000e08540cb8da11cda14542fb802f1c36011c210812104362014a08874d2b763984b4b8e0506723564ad1946f0636375a003c0071cc5011e0038e631b12011c10a844d1cd217c40c68ce6808f001c2de80470abe398a023c007042a011c0cb8e62808f36241f382150fee2014023878f031a08342648dbd09fe1b12106c215100a1fdc023878f031a1d342de85bb041a139436b8dbd1b120484bfb8e6c841b36240908a491cce16ec73a8dbf0bee1c4401785150f7235f4a264047800e36240238e690be232143d04047acfa04842de85bb0efa39bc1068c6318ca132c6304007800e13d428e8e61000e3624211967d2d025a5c7368e050e1236f2003ce4b000e0854b5685d9264a3692003c5bf1cd2011c6c485f1085e0854051802d000e13cc1f888e511c2258c41c94ab18b25ab42ec8e1b293a37b41818e6d2ba6381262cce69008e362421785f1005a028c27983f111c220e4a558e1711ca258c0038541042a04843fb88051bda1e2c72a87572ba60a741818e028b7f08542df96611c9513d627a8d89084631646de8c850bea39aa62ccc59042a062c70d875b26fe39b262ccd8b0b7a358227acd89084613d42a08215024229242de8805041a318c0418a111afe323c62c988a89eb150409085bd0b7e31ec10685bd0b7e355c2a78d4e89e736241f384f309e213d4b3e8da69b1736241f384f309e259f4730420d9492399c10d820d100a16ecc0783650b66055c0ce4d89a71a38f262cc367067e0ecc62c4d7f842a019452480e1284135c62a38d609aa7185444044d789ae39a2673cdbd190b0484c0d8e612cfa5a5c73687091c0925260d5941c8fff152464247ef8bba1952279c4f509e6391c6e084f12d0239d2279c4f50a1213ccb698db88e1317dcd3b46c5824236f47368e61203a38f2230c5f727f9094e36d831b2a3e094cc704215842a086c106819902534564094427f802e4b1a10ada75042a1fbc6cf86c4842b08545248e67129238f210acd9f0f4239a43ff87f7042a00ec3a787d900761d3c1f39a750242292473385bd0b7616cc2d781c5090a4e5499284d70606177467384e534e214549fb421588c2367c3d08e6934ea08546ca8d7f04fe1c246c6427f805e0484332827f023a13fc6a988e910de052c0e78d8884ff0f5c6c8827f2cfa5a5cb5c823d1b2e35646c58515281108566cf87a1005e0f5c7348e57042a36ac6b88db31cba383c245808b047a046ca4280b69ae31184d3a8708842b1184d3a82150e131fbc2dd85bf0e9e172c00a85e5090508566cf86c51b3e39a472b87a1005e0f5c10a87092cfe145411c84971cbe35c405b808b290908566cf8e690f4269d42de85bb1b5a04546ce84e7042936b64b888e910de00bc1f381211492399c2dd8dac9b6700bc1f381211492399c2dd811d09fe25c4474886f1b5b052c0e29856842b00bc0908a491cce1ffc3fb820d042a16ec0f687d91b5a16d44b8848511d221bc42b8db3039e052c006811d2df60a4c7394db3805e0484af78e2e9b5b36246cb8d911b1a516c9c88d5288c369d42304d9fa64e4b2c1889a750fdf083410a81ed14921fbc7334d878bc61c9a13fc5bd0b76361c6d18d90824336dc090827f2cfa5a5c708427f824236dc13f8e112c121b1213fcd9f02420bb4b048e690f42523c13f4d538be237ca13fcd5305da36b413f935f1b2d09fe0e7827f34ea0bb473a939f1c8e4fdc2f8843320b9367e090827f05da38d43749a5b02421b1471a4121ac121e8417f81211b3e354e1769394824316ec2de827f34ea354c6d196090f420bfc71785010db20f7473485ef02420bb46d98deb047636d444088df273e38944b98e329b6b199c7194db3ac121e8417f82ed1b664e7c7124db38b7616f413f9a751aa6368cb0487a105fe5a94714808b005638bc73485ef05da37cc6d9935f1b1136ceb048e691cae)) (q (ReplayFast.packedGroup 6 0x1c247f14f65a006437487f8709223d3cf6149828f1eca3dc47b387091e796a36149828f1ed56a2e8818f532dfb3e3c14890e8a2074f7cb7e828f22056a268708f8305224652bc4c51b0abd5dbe3a497890a3a5b92182c2b725963c149638daf297600541438673315e5dbc1825a778ce613d2182d4bb26a6193c32486d30da20ae415b823334ee044ca9094410ff61794d2d85592fe655fc1b4830507016a1e6c18b4ab50b334c7238cee9ea76a148f54e8585260a3c7b78e8504d63d4a948c49125216a168de902f0e1244cad41d1bd1e0210cc8f34f6f85260a3c7b755e1882e10642ec95e0b50342a4780826b23cd69fe8c78f191961366623d8d9908f936ce21695d305264fda61acdb3053a0d4c61a5a7d967a2d541a48b8cb4ef0a142f0867334ee13d2d3dcd1915921684d3cd4fb19d969de1428d8d0bca05bc3a55a758026531ad2dc6190e953316119956f282d2ae61c483a315712ef65de8cc5072e33ead2bc3a1075a0e546675a11b42233d41cb8cc2b497209c3ec5a1187460e2466b59fba9ae2b72ccfc39b074e0ea456355f5abea01dacc8c29d0aa63182cc7c3b319ed660eb6994e4b303085c1048e33089a06729f0c51527c1656633b85e8a663026c14445e79b2e14fa0b9c5e702e64cc23dac7b50f62695aca6c039033d64fe40c8766b23b3b848a284272281643e06380c1289541be819906eaadf0564ab7579380725e4ac77d99125dd638630d98b0aa430ef427a851d2a41633e92b8f290862483aaccc8f32cba5662c5bd1730eb24842c56d8950f155b663db96d89b6b20b46da58ab9a9e0352c54c007083d61ce69593d288df11bc9704fd79fa61d647eb55e981562a728aad3250bb205d2424c00708390006013807710921ddc00081490236047489d95e922a92dce37187270bb21d2a279cb7309e5617602e825eb0af5b4c27a582786b61c543c657d98ab2642a216c42d304e10ccbec58478482090c00a96aeb083610422958459e6248842199276b08311642ab97b4b0572094642551f8482090c009951eb0270d64a72476b8ed60992216cf9d1f5210b474657e38a2237aabeacdeb0a2a4ffaa90c7b10bd11d16a9087450bd15ece2d08a94ada31cc41a296d0af4300ecb294a3f947e16242c68a44ae2f2bbcb8b8d6eaf2f62e4a74577b846a0572b56c5e12d595dd6932875924c15aaeaaf96aaa91717bca45575d8f5e5dd2ba6d071208210cc758574b8ada5a8a7e7c4ff0a2a3f3a7a8c9bd27a53d2e7a18f5109fa3d2ab92cf850eae3e1a827d7b3209d5c867a18f4f09123d1ab8ed5452d455bfe2dc991d09555b7e28a8513243940ce285850d0a0e48a2753cea7207e3abc21390469d4f40cc21984251d4d40ce752842d20655b4e3a387430bd15ae614485e505d55ade33884f486eb0dd449456ad8bca1d2ab52c5db1ba51dbe3b7877b09e95a6e28a8513244d522e36d948aad2f369409c56818eea1e1c27a567f912659f62ed9324994332841a28cf2ac9b082410b8e290331584e6c583169997025c07b4ac395860e546655085a10a584c8f4875b23b5584e3ac875d23bd57de11681ec885361148dd8429235d57be8d991d1084a4702a1ed43d0295574eb7f96b71e26109478d55a3805217c49e8554b9df2552c8e85555816602bc4e8555181562aeaaa6c17f0312087a9fbd9fb27ee46baaa5c42d238153c6b8e8f82a4db3f4cb908fa4a2cf60ac7c35085a2da45ac3ab91668c8b1d642f78644a1034af493684fd250514ce229853308b141ee34c9338a0ef52743fd97d49fcb02440664eb5a0f63ad47f2908520ee420401494f0a813145436d9408aa5f209cbfc87d8aa3f176413254f183a637faa55c0912eb9527638d9485904a1f62951c2652a664a8c10f547b842208240f85397a8f64e5c55d547b87460e8456a545183d2078c10f544d8aba1d2aa0ed41d07460e84578541d9a0e0eb455f5411812619d49de998309055006aa683a1074629a29fbd1c508663bda9f3c22d08c94f7e8e08ef9084e46ca9d6c9831b294e7637185e8a72f0eb467a4b2d8be22cb29bac1910302353a9acc191263f060410f531980961834afb53098306064c10f53059a9e034297ed533043d4be609580208fd3043c084821e8a4724b449489191242148429187e903fa15a2973c7af1cd94ac61de82db1a9e0082953c98325f94a1e04e821ea0d306fc2c05063803a13b282fc7c90f8e49922c1c8010b05417640387f90f1d410e32f8936a03b0d647394e758dda0b9a739d30b311a186432c4e6f8da25dea736c671090515e62bc93a49cd7199cca64e69a32245943e491949ccf1ebc2c14e638cca0f6c2f986d926124c125d1cba3173d39861de8ee309e911ce5d48a6d173a675c57e40a1837e11cc0504e5f86ce20b43c74e5d9cae087a72cc1bd00412b3e2d0858d159d395e0de81b9004139563c7873905cd2e8e2a38ba29c97611c9ce4e4787125f5a720d4d7022538f61178e35adee066a719c20929e138c61df816d043d1ade1af873f0aba2094cc9878f0c961944c5c85bd0d6e4cb2717d6712f8110de40d822900da10da714c15102b2177a713c23301d2087a3d9c4770f6663bc2634e2586b25efa711c2d53081386e9ed84aa9c2f604c0d044d78b46135a70ac5df0561384e151995a80bb017402c821e9c231b64d354e0f8bde) (q (ReplayFast.packedGroup 6 0x5db43fe82b90d8203e49c69395264a114c1768b750bd618047948cab25920c0c8174cab900653a477b4621860a308436a82b701c6043c08686ad1cfe0ae436080f9271a4e5470c845316ea32ac3108ced051e4702676d3250bd64e34bb688091d9643c4014931920fa606402e945d21cd18863608305056e0ae473f8c210daa1ab435780e3021a32ac9ca938d1c32200c07c8ced1a223c6c310982706b268f278dc28f2366568c8504d11860a0adc15c8c210daa038c086810f272a2dd49c684531c325db44048d1130320174a2e90e89a2303e418282b718421b54071976d271a043470c86c11cfe1ab46558d1119d93a3e13590789a2343d4ad1907e99db5db4766828f1df132ae9c68e192eda32ac882828f238932aebb68f27264a18049c680f9221a199c1478cab2d064d0424291bb23d23cf48f04cab809a17ac9e840e3860a308436a86af0d5a39fc15c82b70d8232ac0719703271a114c6888fb32e064e342298d11100603e4747862105422dd4c138cec9d1f4e347478f1b1ec63eacad18e9c9e374e3478d8f5b0be243fc14691bc9eb7009498c90c49e373b4c1468f009d1f3f7c88d828d23cd038e655830518421b5435786ad1cfe0ae415b86c1271a6034a5d97d1101203e42298d1101c669b474798190542318c5ba93971e353a3e2f68f691f3a3d6cd3c8e8e9ed317b41488ecb1f0241f2071d80d08a61ff44018f690c420a84c138b7501c53da668880f91ed26a4c7d08e932b463d727b4c0f905223da27c0c02526313da676692cd221a41fc13591069a2309cccad932b09564ce45ba8d1099574e346558305056e308436a86ad057210fcb1c87fd10066a2c7c08f69067e53a278dcfaf1f1932ae18282b718421b543568cab02162024401843f0f1665348014caba71a0c1415b82b91cfe308436a87fd19561abc356935f1e360c0ca7790029e37202440187fd2ee23c6cd4a9a889e3709cccad84ab2672020c688d51d1a2132ae1828c210daa2dd49af4c21860a0ae415b86c1101e1fcc3f88827105632ac0868c212e06409478d938d272a59fc22983032126471a78dd0251e3648ecb8180a3230a09b4c9d9154a04b59fc812938d225145565a58b6104560e8ca505129ae0603e42298ef7272a4c9496482ed06220c0c2f5902f86fe68448de913323d657748174ef788a65c0c9ca93250bb2498477b8cb104c245f4ad1909aa04b4e34b3f970308a640949ca83031e02424e1bf9a10a04b3bc465893951def564c8aa4c21860a32ac086882b104e1fc43f982b9056e1b04c06967f28124e349ca932508a6180477b8c2125920c0c1bf9a11235e472481287092251308699285eb0bb24e34229939501f2424cbc59a1122c605b46105093996209848c1916f212669e601493189def3b2c1478ef6a8134e3418282b705721fcc3f88827105632ac0869a3d2cfe6034229939525920c44181837f34224d6e1ec91b321d2474481391d526b650248955a3da71a6034b3f810f3479568e13595a2b47b114cd1e90e1051e4592d1ed395196245541849868a8bb4e5c0da9a10a7a348fca2e920c99574e34655531984d64c62883c5ed27a13ed6d089549272d32ae18282b7057239fc3f987f10ff2209c41597711956441c676c4531f6a12ac99c8d1719da346411583cb11b224c4d138d12ab270b54d0891d2a20f5dc46e485d90bb6533c7c04fb5b2b65fa27d9cfb5220e0a348e34f81b4f23da69af9195060653bcbf44cab860a0adc15c8e7f0fe61fc43fc882710565dc47b480e298430cfc658833b06720a84184941681c752ecd3d80e28543090c12085d92b25038e22984ab2672345c6108ced1a322d5c68880e30d5654741d18273052209d41508cd1049a0e1465582d52736317c3808fcc9ed30c1415b82b91cfe1fe4413882b0fe61fc4bb89a3d1f02656c7d78f69051e3e327d7c2910526439a7c0cdc90bb2533c2f5935f05da10fcd3c9a971f023ebc7ce8fb31f6e3d6c964830307b619943068f451f1a3ddc0178dff072a68dad4bcdc90bb64d7c148829322c6439c18194efa9de36bad1ec305056e0ae473f87f9104e20ac3f987f12ee268f2a04c66728116a56a679a79867e4c2cd3c5a939ede3e5ad48c5d90bc61c82a8ecc2119da3464a8e9357079568f6d489a3d34f7656c8015a79810632c2d1ec3d9021604442559339087e4d7c6e485d90bb6533cd499a3d1f423ee47e68f5d0cca08e41348f8325920c0c7a494091ef168f625593390526400c143809b043e020cd3c9a7b18f668f2d49c08316ad6a467e4829323a16a3e241857509616a3604e81bf09056a2e91a920f084a4982bb8d771301b4e3470c5771a71a042c6e485d90bb6533cc069770b4db3ecc1489104b01b392c984818312fe610abb8d35f09564ce4c0683032bde5dc45de580da6166032ca6c28701364c22c27d94d2eed5bf60139a6c9e3b3c7478953cb818e4f2aa2ec48913254f2e06089829e7b17d428787c3309d0c169938304957316cca2e4305860a2ae2563c9830042049c0ce4305860a1b4c36882b725963c149639353007e63d432686470ee2222ca90867305090c161828ab9a71a4b2c9638013002a00fc79e4aadb4ae2ae45568397158d440e1478f66a0076a34b7e4f3d9e0a5f449b48233198a066c18183112796440cd458f3d1eca0a347d58f4f1efa) (ReplayFast.packedGroup 6 0x1d2cd2586eb2126161caae84b11b6e399a873c5150a0246d2840d55d212541f640e83c695e718840bc8441264e4b2c9a98af29d975dbc676cced2476150c6024ceda3922ffa579c2332fa252ec089819b000e03940ac8151004118860bc8621327511ce239829c8c430adc0bc95930842588c21d844b272a090c2ec8eca88974b24181831121022bcc83e826b19da42aa0bcd3690c4205e473f8083315e112c085810d02220cfc00082b9030262044bf821f30864ce425590e682f3065c31093690106186c32c85f9056e015cc7f844b29a2044400082b900fe4d6c1b483bf02f14d6e0c5895729a20d648e29849214547065f38bc917262f7440e947126ae0f1a404d35b238118863108e7f00020ae415b8083271a4d7caf78359101118860868083271a372401a8620ac7326f4275536985720adc000836506be593c3c4855d0ab6065cb1c939526d25782b27c3652bea57fab1cce7f2a962022affc233272a3d8e9648f62abeb0d949af55dd83725582404cbc917262eb44048bdcab474d5ca385593a71a11628aad3d122a9561e610930aaac708cc00085410a92154c5868b0501064d22a8ec54d1615541e41599870da950ce00082b728662beaa77c233272a0904be89506a94353a436a54338496588ca388e7f16115026718809d2ac14f46c0e8bd7068e2ed27dac3bd1f69188eb118622a63f2e5ca388bf6a6335acca4c8a72a5e3620444552e783325194be852dfb18608cc9e7819f2fa20304ab752bd90564af436a4be197922f84c688bdea57b1ab4357871529d14a3e4808bcaa477153c8e4c54917f1471e964819aa38b2f7c2a98bfea30b1c649a15183b0fa596c38c9432a2df360c5ce4c0b98162ffa8b1c5e10bca1d2c28e51559b062eac5e48bd7160607e45c8513b8466042ca6c931ea25336b4424510797d22f2453a953d17c5441641586d10ee63982873cbdb1796576c5f7509389522eac5eb8bd9179e5e44539509188ae017c0cd5081a37642048164cc7998e0e5455f5081a2621c248f4507d9dea09ac84f5079a12209ac773502f84c6006c973502596c2168452e4fb59cae4c227d9c1f303ea00cca9945838426160a7d7d56314c53e36c8a95b49523667c54883a315413e06d0781f095630e241d08ab09d9708cc2ac8eca9ed3632cc274b31966255327b1d7d103353d6e09982ea951f0e241d08a8e9e7b1edcb9d4f1d80f601fca6c989b03e6062c0c6817b251e1e4a78dc5a115953bde041855d08b13b2ea5d935326ce62a275ad7d719ed3a8e16a98129ac3166c2cc8a6895d72bac96f4d1188a636b4bcd4d098a824d24bcc4c358dfe2d6a598d79329752b3e2d087d08e1b3584c5885e887d717c438683ea94af5c5c6824847b09a4642404c24d1a1113b66a299fd19ee2b64ceb8d4287d316cc2584305877a087a106cb311869038e9308433241d01be7818ef51d46561c76c4001860a103c106810d056e038cb1182b9271a4e54992803b2cfe372c2ed938f34963b2c567806f00026a045569a57017e03240ab96f7177a512c3f4964b06064a4c78e90c520da09ac01392bd22be37fc941400180de2b3c1068305021a4e5415b967f264a4e3c0718ecb0076372cd2585dd0bb617ac176938d081e588c15c86c101f2295c5569a11017e03240ab96f72fb22ef4a2587e92c960c0c0db81b1252613b478e90c520da2024840800080df2b3c1068305021a4e5415b967f264a4e3c07185d91d9600ec6e59a4b0bba176c176938d081e588c15c80f90842633cbfe96cd155a695c3f48e250192055cd0781b125260bac5de974d008a65bc78e90c5004e578429583e910ce211c037826b24c10fa60a1814707d244ea567c20d060a04349ca82b72cfe4c949c780e31d9600ec6e59a4b271a103cb1182b90d822ae45678d11051e2ab405f80c902ae5bdca2587e92c960c0c7668eb504d64432765c03b06fe57fc1818309321d34469c68af323a209ac13690ab213e423c964830319db3fa4384908695e74e3477f8eb71e063bd41348ee525920c0c75187091db12b3e99285eb271a03e45679401019255245de868d16aa0e245a44acf95723be48e8880921412ae6bfe828f2e4d295e78091e72152202630695f482bb00e40ae45cb94ce295c1a48a5a8aaf2b3cbd48ad4881f1fe440486d487c31624579405f80be05bc20f420d81c60c14106882b0daa103c182820d10561b549b88ced056e038cbe897e90d5a5e7400d97b51c6e155cc2083e131b5083667680e3060a0ae4119820d271a2ae4be8935329764da4089800701ca32ac964819b1a2210842ac979b32e217642f185cb0daa090c12288270606690c1be8aad1ea53446964938d01c60c1415c8e372f3e1b542ec85e3104e090c12287210606690c1be8aad2ffa3d4a310c5d90bb61882676c20d200532aea0b8cc51b8d30863f99658841b2ae49c68305056e656ccb7820d18425e6c009801b25e20912610c5d90bc2593c122420d856e656ccb78ab926a608340714ab9860a37242ec80e3271a00d42ed80830c43015c08581112aca57249b8996f02de1fe4413821f12fe54cc04e8ab887c317fc1f0440f8106103a106c2332976044c10685e12881038e18282b9056e308436a87fd01c60434bb686212e0632ac9c6939508a62dd47da91c699570c14071810d0c425c0c61086d5056e)))) (q (q (ReplayFast.packedGroup 6 0xae415b8083102e5fe43ee9a4b0b0e1c5c46884411cfe2a7c0b68359106a0c3419a824b095250d41a9892926aa4c7a54fd3d109512346c408e1716fe05b40b79a5a902f056c0e88c0d180d056e23981d10002056c3b285410da608cc00082b9056e020c3278649102e5fcc67648179d960da20adc1d100021d942a0847303a208cc000808302b65fe4d258e1702de33b20adc083000204442a0833d03a208cc15b8817210208ac1a98549079a056c46c88d12fe62a7c4989355172d11ce0e88eff26ae2f7484984729dff68d42394bdd83a2150400086230ecb47142a6854f17cd11ce0e881110572000440b8bdd181a2bcc840822b08e60d4c1e684a911aa25dc6038cc90c7e5d6c3b287670f8e1cb45428bb730260e2ca504c078002205c088908106a608ac1e688d126aa236449884a905720adc77f8c07153e2e5e1ac8b96981b074408882b9056e000499f8c0d26af0d341a9829ca67f074411980010572460ebab8157106a4f446c14e3d8fd251225eec1d1022200045ee90810aa638f4664508195060e946094e3d8a82188a71ac38b2c392f762a0811100020cf49b486238106564a19ec2332eae055c71a41d183a21b449a981d10da2044400082b9067a2bcc311951d04660d94a4f834709523bfcaae855b02de4d24c40810b12fd188e3298cc91056151c2a6815b0e7a39845df433d83a2194c368882b0222000415c82b726b60b7c606834d067a2ea439f838d1cc22e6a16fd757267d07460e882df067e420216fc00102220b7c0e88ba30c46424c5ee839d14f6153453a4bdda6da2e7a5d1c36520ed188e0e8855d23050b7e0e8882b1e3a4cfc16f862306be4202311c00121260cf61a6834717310b7e000882b1e3a4cfc0e8987f04660adc2a0975905be0cf419f834d26922e8a19ec6230a9a4c849ab833c8c472e4c5d68bdd26420934ad142df90563c7499f8e3d21010746415811100020ae415b81d105be3324a178af30c46156c77f8347293e54765d494ef874a29b2a4fd49f150a2edc1c5943729430b545e3549f874a0e34538994f14dd3bfe1158efe8c47188c19f83470f261cfcb5846238456208c60684a926420d9446c879312621cf4311542f8002044441585410a8e056c39e879306ca50ba16fc2331e3a4d6c99f8c0d067e0d341a38ba917320e34a1b986902da2e6c16f815533f54cfe1b281572dee5efa606d49f18022ea4254973f2cce161c99f8c0ca93f0e7ccf28ba0a6b715049ad9369a85e4da278ec233021a042c78e542fa6da0e7c2a68c00a6db15345d0536997d20e7c5cf535baeae055cc7a4e3d810608cc71e817d322a0554073840f1bf6044a9a9c961349648eec4085baa3931eb4d2551c18fba1f7c3d686f72c4a2f12853c7ab09e9424e81484a8a10320ac610878d20fb1c4c38c93430da940a62c38ded904e40a2603c11105720adc0008623153e2e5cb948dec972f2e5c603833c972f2e5c5da824d263d40a6c2f87dc9dff208c99084a911b224c43114eb79cfe2f326f6cbbf178a301ed149a271509056e53e83a5180d054e0a9815b0041205e40e8817182536de11780c9022536aeabd80c9297533265f483a514e92bce1cf839d1509188e2c3955d34aa2efc756971915090cf65ca8bf3309251c20bcda29161504460bc80010c462c4c08895630679188e0bc80010c46194c579462382f200043118af3960a547419e46238222627219ec001057205e4111d7d71605044600082b902f22c0c19f822316260444aed8b0482230cfc00082b902f22c0c1118b1320fa23544bb881d02221b4c368862b056e193c324833d0ece6834396872f15fe548458683590ab25b92111c11100020ae40bc86530efe1e243b98b052a3a602c8ef988123ba1f0c6d58b14822305e4000822316260cfc0888b0500020ae40bc9515160504460bc833f00020ae45818223162641f446a89771232044419e980b271a114c22c84010ab22c345858d8509f25f3a19ecb130a9e2c2a111c36506be00040bc82b916062bf457f8ded11aa246408881d1160a552c200951d239a4c8c2ad8b0c83a34e3477b41119e0a00040bc81d105722c0c0888b13103a45941a7834915fa2bfcbab816d14a2088c66488d126aa50cc610833a82230744085810d0222000415c8179160620ac78e8a512a0e1504a178b0a83a304340888001057205e458181970316020c03d807f31362c145289829293e236449895f51626154cc28902903a23e4a0bcc1790c4636dc1198623067a05e400082b915e64f44c34803f04820c24733cc2129c9188e7828083067a05e400082b9056e2bcc9e8816d30f2188c9c695ee95e705e48b2485590aa4c0219ec179067a2bcc6dbc23325964b1cc8981591c652bce782833c8c43474c7c7849723650cf619e8179257a53ba19ec1790679112e2258eff04ce429a225c26d04d23ada19ec82b087e52820bcc33d02f20d649654179867a08cc310817926d20ae415b8001264e4db4be8819b0a82455219ec62102f24da419f82b9056e000419e824b2c4639fcaa591c0867b05e49b482b9056e4e34bfe844b06d24e541208243265605b4a5d985f1842005c2ee8383067918865798e7f0c421924327817926d20cfc00082b9271a4c9c9b692cb258e11449a994bb06220054d2185410ab20d646db8b7f2ff21ebc8404db78ff6) (q (ReplayFast.packedGroup 6 0xe2c66b4bc1a686656254fc59d153d2ee64b09a4a90e7346466888731591122e2458e9109123a72245c49709163c7a5d1d3ff2faa50946f54af3aa9e2bca5cbccb70a9a154c6b84b919526314c1d28c6a95f7254c2958062937b26f46cb4af3a9c616642cd8ae2953f2054a30974292032054be185c691a32f9c5e48349175922aec5f816f0ab659840d048a58e7a664a445d34309e91d163a284f4902f2ea4a778b9c8c8f599cb14462395e65d8c5ec45e78732229219ed967046601747138262866f00e40ab80d4863f00fc1848240861b360c5e442b986a24d5c5eb42b7813a11f20e8c05d04c505e632785e882b715bc2d74111849a2e62000c001056e0ae4088815b160605e411981d102da2c54413830d14a20e2c1ce8b0115fa1eb416a9713153e64641ac940b0382178458995632e5250cca678b0f34961f7458688a7106a1bdc2c38913027667b4585430d877e222c3238afd036a5df20bcc15b0002044415c8b0303a22c5457f830d14a20e2c1ce8b0115fa1eb4a4e8b130692208c99088d9126205e2186c15b0002044415c8b0303a22c5457f82b715f661fc584830d15fa0e1c1a08b0126424f0cd3388d9160e4e8c587430d82ae5d5c19e9a472dee4f742a08b0f067e12a42c3858b1b562c1a0e8c233073e0e941c68afd14a22c040ab83bd036a5bdc71e415b8222000415c82b702b607445eb8337173a179c4138623063e0efc186881714e60e444558bb90f5a3164a4a9a4a902f0efc41382b700020ae45c8987f0c8e4cf45e6821129b206d45e98db7251e2ee2186c31f0c46000415b82b90222056c18681d117ae0cdc2f38b9d06a2205c53988d1179218fc4c88bce91a3089440d82b9000215648148bd1179e6144397966c902f0efc15b800105722e44c3f8647179a06dc0da8bd3177224045e585ad1bd90c7e00082b7057204440ad830d03a22f5c40d83370bce2e741a88b911756093418f88a7125a51c45e6987f14e60e446fb8bb934ce2f4a18fc731117625dc18f82f50ec5188e00082b7057204440ad830d03a22f5c40d83370bce209c5ce83513102205c311862b0da22344539822507222ee43d687950fba1cb42c396b491a3191ca6c93a903be52ea311c001056e0ae40ad830d03a20cdc40b816d17ae2e741a882330222188c5e4863f233e234453991c7021a062cac0499190361c14bb59a2891a36204323913b036e06d49d48bc103c249ca40bcbd7173a0d445c88bab06d20934c61825f212d179e5ce823317b2599c1d583bd14e606d42f38647846605b47188c630fd2042c7c645e797ae2e745ec870106a22e445d5836930ba0934392909c866f0ae40ad800103a22f5c18682b7066e2f644138b750c8e234440b83bf02da0d644458a731156157c3a492ef2dae179c5bf48ab8c561564bfc8bd1179e692c3978990902f191c315800102b60ae419b8bd903a22f5c40d830d056e2e445d58817049a25ec4ba893126aa22aca388a7330fe2f32468c62b17ae206c19e8a73115624b44bb881702da0d64c6193cf298e020c985963b203922ae40d8ead179d179e16b96230f56179a445c16d2eae3892323c00102b60ae419b9a3517b10cde15c800102b607445eb881b061a044415b888b067a191c539862b044a4d441cc892d177225dc40b816d06b20cdca6893ce91172e4444588ab22aa05b41ac8e2514e6157c1cc9729177122ae085807b00fe5d5c7da95c314e5222e5eb881b0466020c2ac8bd1179e1bfc44583bf02da0d64c348e2502b2054453994d70732164c10f8bb903822f4a445cbd70e5e4f445d58763049a5bba323c2b90002056c0e88bd710360c3415b833d14e608949a8892d12ee188c5e4863f0c8e2f4440b83593235205e5eb93d12d222eaa323cbd70c7e560c37f8bce83a3191c0e882df8da24d4a0e8c00102b60ae40e88bc910560adc5c882df0ab62f445ee8c9f08062eaca75988d1212092c455947085bf00040ad82b905be07445e4882b056e2e4499698df17562f341268c9f28e22f4445498bf120e1004a75464780020ae40ad830d05be2e744158111056e599c5e786470da23b8c7308c850e7a205c5e84647857200040ad8111061a0b7c5ce8bd9075629cc5e79667036a0ef44158233056e3c74323855b17a2205c1af988d30d238c402e80e526f1205e5ce8b911756699cbbf8bd3117e246ccee4647822200040ad82b9061a0b7c5ce8bd9075629cc4158f1d2cce06d41de82b7172208cc9968bab30ba09341a195ff212d07462ae81d085bf000415c82df17b22e8c5ba935285bf000415c88171792044416f8a73044a0d9441582b7172220541cc8bb9077a2e5c36886471dc63984445873d318623425cbc00105720b7c5398815102e2f24112882b056e2e445cb855b17a25de45eed37117992e5e00082b9102e2f2416f8a73044a0d9441582b71722630c3c9873d0e7623465e8841d2ef23ada40bc3650ca6020c77b855d0f2263d496f9456861b0ae4000815b061a2f5c2a78bce861b150415c800102b607445e4854d179d0746329862282b707440ad830d26ae360a239c6e329c10c360ad84730da618ac0e882330222000415c82b7061a62bc40b918311a24f441a98bc5153f0b54b7848d1845612a42c391c0902f056c0e88111000230348408cc906a65452186c15b08e61b4c0e882330002) (ReplayFast.packedGroup 6 0x371c184815728161d9487597af29de4e5c9eb97eea1d732c42a68cba99a3067c11a931d0342334434a85d9017133469a5909721962e5c75e46f3a8ae11621fad29502da067c3fb809501a6116422b8c2130be33441fa94e50de62f0215cd35705722e72871c281056143361a883431769432eac99097a2b2067a3ffc7ff05393f4e35e87e101ea61ba354c6a90f653e4e26280f3298d3d7e62c85e8938f02cc05789c69d2f3574afd8889015e59a249dd7fb1eda3f547af8f931d2e3f4c14d84331276656c4884eed9dda467c8d0976122ee425c02597fb32893cc6c228f309fab432c7c98e9708663f4a798d2771e6248847ea90cd0be224ec05795faa1975fec7c98f5f1d2e01ac6ae888911ce3f4c34589269fa73e9414991b69d2f3a5c1498efa927724ec4934f939fa60a4c8ed4ecf9d7a0a1476790e304da43ac7c94ebd9d7a600a797c7f51c293af679790cb1d79445635e9580a1d73f4c14891149e5f09a41338f2ea19709b413390ca9f0b3bb48cf917708665d847769097233e3e148bb826b32e93e4e93b826d1e613db67b68f93222e0a348ee4f9385260a448754f6d9eda3f541478f929d9f3cc474b82911d9d560607a82b0aa5b29744f28b612a5a2d62741d5811b573a0c13682671ec10a1615195030576388c1428dab0505576e15882baabb302547365079a0f245ea962d2c50955540e1519502ab7713d46d6874aab675a242aa55a385760b1407482b0ab07551415f4071805201c2ac0cf871d1209ac7aa557d825e0baaabdc09301a93bfe77f94389be337c40a353458d964d146ed556392b65472aaed7251f11553ecda82c4aa4318344404539854e5e7229bd2d3253a14dc29c86250d29547634486c8a9df53bc21a8431271a45eaa77ceef271a10bc77354eb81563732a71c6892d5551864169460a9b303a4a1f546190560b126f7c12f05d1343e4168dd096d32da4ad94d0d846e20b41ea4847908e45ca666cdef097d25f659f8d0d12fa18ec1cf43e18b3616641f041a7a36643a48e981a71f1d0e7ea308ccd0732343a15ec39f19ea0eac55d42bb857a0aeaa17c73f285d140e2818eb6a9434ef4261542f8d7650ba947c4b1095615cc7364d0799e618ec6784ce399c64a3cb0a8d06873f0e7c1ce8ad4a93f12a46774c45988a61ac63552dfb43a4b7a4becb3f1a1a18ecbe6489192fa22441384ce399c64a3aa4eca57332a18eccfe547987662f3a9f1c5e127c6686aa17d42f0b7951c6cb886d498ab0aeca6482c4874b51c462a8a95074a31da15ec001057951c6a388cfb07562af2a38c39d34115186be68ac4a8bf5944261544f99465ed28c1c20f230537ae0df858499a3612cb114ba3805e513a097c12f19a12b0ebe98ac330412d0625384c53085201e40387f90f252cce5998b4116bd13ee5d18deb0a2613ea9e1c5d90bc66632685cd0b278548e658296c316261da491c5433960a2f9c31d8be4a09f5c848278491092e40d2a17c25b0c514a5ea12847a8af315e44de4305a52e1ba4099812f060a0b926a5c29d1a962c8c31d8c669a9718fcc384b579a962d5a338d425090119b633686710b7e647a8e2c8250f193876b658e1d2389429e41490a6a84b19b4b5b40bd8a2602f29ffc56d09cd3176642876a8e1b0eb41d08c5c8d9f1b3c3865351a6a2656a8e3da411eb1342e31f91c71a154f0e8e38b509c3b5b2c70e851124fd33266648bc8a7470efcc2b536da39e3f1c0e790549cff551473f5369b20a59429add3d3131d4d4e2f085db0bca386a1f5c5d107d54d46aa28698a0cb487c832851524f14cfe2cd859915a91e2e3fd87f10f154cb6b2899052bb14c7e585863b17fd4b7eb7f84b0a4d312acba584b08fdf178c3f744f789ee49a2661c3a519854a3e5598af1071a2afa922d7b715ea18fc5324d159bde13125abcb571a2e18ec68a51c78c7a18e45a951c5a45a144c91251c195be18ec57051899a862d8c31d8d40a307081c0f64e619056398235bc3bf0d6d094e17e8252a2ab1404b7e513b8b465d1a849c2f534dd42061d599b6a067125c8194d89811e36226abc22d1aad2a3e54797728c47667c3114a8f87362a3a713c50d2dbd37fe0178dfe99375c5464d47b18a2a61ea0d3c02d034d0b763d882dc807b00f4b7347b3844a4d4235ac6b50f6534ee3748d3a87830f047134e2582da389283dc81b34511c8e1838722a0eb000415d506f87b6491281dc2392c212e9e0148ba68d8f206436350338cce6712814c5012b7504661db8118a03b06e4c4c4f1f903251e23f1c58f0fc50e4e1c9945e9e3b08b4c3b406b84d601aa77fc4c32c453bdea99950c9d9755f407b4e7f890a41ea281c5031cfd3ade75b903320e9011e01780469d6f48749118513207532ee65d8ca50696341238ec0970e393ab61ac930a9cff14248374e3da3aa46cc28a90269c2f45cc80d8515232d37ded4784aa9bdb4ce459a4db7ac625974c624cf9a6f257da439c87318bd2d366db8b4d069e4d5c5b34b4d969a0d4467c4db7964a4d5c62a44fb89f65f8c90d4dab8bc2006c1314ca199420d04bd24d9796f260f45a74d7189124622668c133043d0b7616e837e993f20ac3c64c0d958a0d2c5514c0782a2067259fcc07167e0e941c58b48980f29a4c2c8a5a97bb0b6c1be4bd38fbe66142d84bd190221c043b04bcd8bca19ccd2d84f49797))) (q (ReplayFast.packedGroup 6 0x8b4c2985fd258e196400a861b18b20a2426287ad0f6e4a3c2da8e6919f513b637691b92596425c22086ed0412193c98596d30da21a5415d8171056219d411682050e86502c2a098810ab2192436993271cfe386c651830b21a21f7c6a18cf716c60d4c27646eda2b24b2cc4086d10da6193c32490970ab21a5415d8e3305622f3437685e8a19b5a5467f4cd199a2433414e834b173148c606580c3130547760bf91dca3c74564bf551dd9a9e313a8dcd15930d1468699384b0945f468451751a58eb217bc8aa4e9ba4da469474d842f1d19469621884351f510e36d088bc917760e345f44cc9a72e33228d0d5552e55467e92884ff20b1462e7e184ff1e9145f69619300a2ef20ac8b8c00118a945aed3385b2a2c34f4c80c51178d5a1abcbcb507d905641f2875d551145533ee6c18cfaa1bf64142d74f37add60a4c8b349e79b062c0a4e3c9c714be02ac4f34ec39e6e09a476150d189d20c7c27d509b94ea0e645dd44158efa08620bbc17708293cc69639159002e584a5c8cf31126510560798414857b0af45c84f879b8669dc6e94b2d965a3e1a841c28f21bd3dfe33396049eab601484d4ed1a5ea0fba744c6c121352d56768826d04ce420a596ce891efe00a47aa860d16591bb637686e3062d2cb67c38b2d1efd2c865908b5507362cba529ca5304ea2962865d1ab213a09ac779509bb00e464c8b9909532ea3e0a812cf8b21ca0a448de5005aa9259c4c304f85a3c63e2c8de849923713b2e40d96da8a671b5435684ab0a6602746fb453388a6103c0008f85000e14cc765821e9ddb0bd417f9004977b2ef4b224d71a04a3bb42498d70a11f001c0105025a2fa4694243918a9dcb45ac7729161211e00a4cb94b2187520e8c5904fd5af4200ec70a4f858daa114c00399709bd30fbc6f48b2c9ed312a45a74ceb872a33aa55bc3ad072e2ada798d2f534652a7e346879d153d3c66778909b04d646a2776d179091a45c2767da5b16fd390e69584e49a131b8cc7e4cf399e62d2c591834f16bd328e2d8987333fd1ffe14e854f0ffd0e7ebe6839e98cb4f448684c5d8c7a303a5d7cb11162a1a1c5834b7397de2c1c1a58bae966f2cdc05980af13a92cde56c80ab146d21c64f280ab14b91fde5ae868916c11b3e0b787450d9e200cc7d98548433086422bcebd033d0fd659b8b4f06822ca210cd097043265f40cf433d96e613d210cc3f518ca1fdc22b8219058a328c9e795a302da4a74262421988ae1fdc1fa9097067a4e8411a934b07aa4f543f887f5070621c46848219162629445828b1516021da41cc91da84330cf410c8c6527423e14c279325012a176476748718fee4e8411a83d50fe20e0c3fa93d52696115c19e819f02763da4a5a887113ba294458a8b0104521684a13934f25b521c62798f6c88af1fdc1fa9097067a21c416298c3279e08cc0b6816f18ba115c684938d34fd3176a1c893ba89e568a438c3f5212e0cf40cf813b274208d498e934b07aa4f540d0880f0fe20e0c438893b1a12390c9c6937f1e32463c5af8b5d29c62d8249dd09718ba067a438cb1316222c245288aff162a2c0435082250e62168443894268fef0fd463287f71faa24ec10c8c65033e4e8411a934b07aa06843fa816b2196371c01f82452ade176404f8ecf9092131a49dc7f707ea425c19e8f3112760b14b0d82bb01f24f3c119829b02de390c6849239271a3b3c776493b8fee0fd484b833d033e08d498e934b03423424a818e4324724e349bf8f19231e2d7c49d96aa9e631fdc1fa8c651e623f5698882c49e63425c0cf8235034231769c6803f048a11542ec805e8fef31940cf87f7012608ccc2743f5833e3af462e909731be0fd24d1c82f26e10fd68658f3107ea425c19e93a10d2a3e144d18a509f0b5ffc7b64f3198ba425cc6f90cb0d2a0aec151829b212e561c19e8bc107ea1b0484b833d271a5ffc7984c5d98ba425ca834c5d833e3af41fa909718ca0cf434a82bb0d663174158938d08b25ffcc598f6d1e322c124d1c00113ba26944d186c130be31541c18827160266cc58a4f319f0a3b3e7ea8f3098bb1a5415d82a30002425c19e819f18423154985882721962f04a00938d26fe5eb48428b5e97832c4c5818aff33b22c1234ac82f278d0fd60cf83f50d621a541168f688d2b1ac400098cb189d0fd60cf8c6500021fdc84b821907ea1e44cc393b317821a54cea95da978359ac39d882b2766661c01c80012d32313c62e809505622f0415d999d2ef50fd60cf83f51d7b055c6e34e5b82de396cc58826487eb00040cf8c4f012a5a6463287f70146425c19e93a11842617c75e82bb18aa1acc41382b107062cfc1fa9a172966552cbcc8b4b204a4fd21fac19f18ca00043fb90970432115c31383f525393af60008235269620bca3884571a1248c45af89e516b2206ca9f92a92ad1086610582190341399e12c82ba97831fec39c8bc08fef00e40498dc313061fda668cb1315fe0d1457e4c658412518a4f0c9e113d90cf619e819f212e65f234ac19f27424a541168157034231949e18694867b425cc40819f2742334475e8dc7061200fc12285d9067a0b147338cd121963b3c9e88765231d3b3e0cf8dc702ae4e84c408cd11d7a00fc12285d9067a0994b4c82bb0546425c8658ecf21d66a22679d35719e60d446294ebda12e432c0cf93a11d7a) (q (ReplayFast.packedGroup 6 0x438a157c66f055d2bee0098afa9663063459841738bba05caa33c22128cd54b61ec95e69f0308bc7c05409846650226fdc0391bf5541e04a9a4eaa070bdcd1b49918a9e2642a77c3bb2ef5538e19f96aaa96b0f84b3a54638d3a1a7c440545f8d7a515e206846ea4d70b64b69833b0d76687a206c40d24d5513e80c867304d23fbaa22c38915654db61c88b00999f54cc0f946f187360e3c1d48cce83ab07549b6412b82561bc2a13d28b22fd1bc639586f105c52ac673e82c494ef2ac453b53d994e62a0416589c8a7a302b44fd53cf815a2c1a9e1d60d01a654ac175437986f213d29abd45f222934166c18d04a65303d4160531194aa2bf41ca8b1e855f0abca1f5301836e07c23a1c7591c1d05d62f1874302e9495627e9816a02f0204779c07d00411d7692a97c70eb61d7493149cf8452273a775d8b724193b9e7798ee709fa3baa177c2ef202d286e1a9834b14354b4e09782e2a387152463746b9a5c2130435c841ca1d7130cb1190ea83ab0754d0044298852470c8db52c3839e3f2293bc211098a6a32936d671090149ae7ea84c4a4cf0ef4171446f80423f542374d7f9a4a18ec6934ac19afe07b2551caa326462b0291cd03720ae10cc75452158f6a0e02909c549191d07560e981d51e91478ec3a902a98771cc42a481670a4e30ecd06406380c600826f8cdf100e93ebe3f594769ac335847d751b9a18e498c1358f2aa2ef432c81391d505ee44aa8b3c2250b91337e5c685a114cd170666f85c08ec7206c3b151359a86152469e50eb898212fc0799818a1a314aca1c50cba12e403484ec2ff22a5425e17982f520b5423eb0b9364a057084410481ec99875e9c661842f086a3c22661d20d08623c9a5e5d6a71796330c1b583992d4d401e69b83ab15a53f8625d84529aef206c40a881f1aed3f560779a489ae7498c90884331e5532fed168368997b32f465f87351ae53f3e2dc964b031e57da6c0c1e703c2087a643d20d249e13f493146f18de25522278cd2b27b113be27784f097972f2c67a44f7991a163464344ef89de13dc2878d8089ef13bc27b92229f7716242cc8c988e8b65b496983688a7705bc29d87f30e8913c69339215245213c49354fa3b2a640aa7aac63b0d913cc6926925f09fa482a768c63b2d292d3e6c18b4e8e8b1fec4018744994f329c173816903352dee5bd8399168538be056810085cb0b9435f8da49bdb551494e91149b0313e49094d639c5e377a680cd011ac50ae615c8dec8497092c6c081e903c6017467d4d97a6f24f726b8c1e5260933ee0f481e31b3931a6768869290170e541d68cd68dcb31a4cee4673a88a508c83084fd207d082e10599010dca45da1bcc67306f2202c6c54c0d802e007cb5782448dcb082c10c877d0ee220acc4686d13102398479892ca8b0b1ebc2c2444b8da23982106d7412e6a0a72105c20b08960834cda900689db177c15d420d88963af4225820d0842103e11697ea841b112c1058cfb0dca08340ab8c2126161a54276420d8dca33ec606820b089608b40a781551b2e0004207845902fe4c1434a820c8dcb112c67d81570e4a05540a78c0d045a082c00086e5090a365cb9c8f548dcb1b9442398d71ae11b9639286e51eab432c8d6917f2356427477985ed00523d2e02595e29b2f103c22984b103be030c8474cfb889630349f64ca39e963f3c7d18fac981b1a546518c0d041b112c116820b0002308462a82bb26161fd467d820d02ae2f34a2493bc981b328c1058c0c99471a54651844b03d64f740b4820b0002315415d87f51fa9328e2258ca32729172e55585ca997732ec6cb4ab195625f9455e4f3d8382641416d8f3c9d134dfc734d3f1320d112e22586950576209c10594c8981b614c7444aab981a0d4c1a38aaa965b1d6c3ae8fe088971a542258b2d1cd2082c2dc8c2113024c2c59a4bc18452551a299d4fb21d5112e2258b2d0416308498585330d2a108400082190b9627845e09a7d0a820eb40558fba8a67082c610930b1cd2112c59685331962082c734844b0a6630849858b2d000211642a085cb13c269f463280ab28023eea299c001046a20bc15a93710a6621c4a96444b841630849858e69165a3b04741869518ca0a4c2254b2d9cd2082c00086c1212e3d542dc884716593d56734820b0d8212147aa50978416601a438c87116092cb658389c722ce2cb2818d8812a99401e41391709f77172c4f082252a8e07fc7dd4b4b96962d844f29329160939a600080d31cd2129c772c09531c939a6734820b081e00e40008fe5189e0864047954c9cd339a41058c2126161a540008c55041a0aec3fa9783179939a610586952b8238cc9f8819f00021b042da80d32d32601424284a330be63ac7348ee52fde5e0c1c14ee5af5e3b92734c5591a225e6c41385e32e7616ca177c2ef05fa0bc480342efa0620bbc89a4e1b812e55326f6cb0316260d3c57e4dd7a54a1f6267dc4ab1bd9018e4c180629953186ca4a4ca3a4625efa1cfcb3f19c60e7c1a9834b1951328687a97012221314e4c193dc986f166c25444ed994213b2376c0971bad13b6376829c8417082c27691e2979b593415846ed986e0d2462945b5802e5a7a105c6d10d2a086427686d304120aec158820b264e16d42fe92c71ce6196400a861b18b2131473f928f166916d610598af04120aec15893270a82) (ReplayFast.packedGroup 6 0x3aea3fccee7132641e22c1c58316aa0a3c7604583a0f2264c762828f1de1106e8dc96132b024494a45980686d30da46b08ca1132a294c52843379dce4d848b9405f84660664a25805f31961fd41ea40c183f200ec03b82610ab215742108233000203e420d817f26fe4e34229939502a20c2419b84850182331409182bb2b462dd4022940b05361ff41bf8e2d167e2ab44be95dd18ca45ecd1c8eee866f05fcc5583370ff2200404a87d90b72160c5758e64883708cc00098690332643c0b58d7b1276114a1b4cb7b14c5048e030802080ef09842ac855d084207e4084854104660cfc0c78185310200ec9ca81db264a0c0c9c6964d05da0d641b085dd08a6121494e836905763d44158829b0ffa0dfc03b867319c6048a03bc00101f201dca4e439fa62229649b68a5086d30da494e8b74861b59c420d426183f208cc186988104c2640415d839f02da61a4a1b988d04b23b7a1cfc26132020aec0fc855b02123b1cc40830d0a8208cc000839f02fe37ec83b8fbf1c3233245f091d2873f0e7c83b9394873f0e7c0008ded1d8e3864c878db916b24654404cf2904da49821cfd90f29e9098618682332fd6157c130831f25dd0986c4081f902120c3411997eb2a9a0694598848502fe353c6fd813b0abe028c000839f056639f41ea956f101e4c947df831f0bb2674c13081771c5a10b4c029727101260247608f2715721da2404d36714a635844ca439fb10207e4084830d04665facaa6817f1a9e2cc46fd81510576076c7df831f10124be46648e19300a35cc94e839f05621ff41bf52f9affa32c48b24edf9a9e00e497c4e2da366474477c90a11c5a4592404c7df282a3b7a186c1f9061a0d949ca430d831e07e408485410abe4e540ed83031f7e0d641b0963b2bd63efc7a9830d253a2022186c2bb05621ff41bf8e3d350a0c32b1dc2bb03f2076c9ca81091c325ff494e852b05622dd43fe837f167e3cb467155eb99925054bf746bf8d7e0b9a5acca5d16ba2d6411294f883f308cc08980e701ca07e4be88caaaa97000432d4be1a7ee2f84aa586891cb157767609830ab370a4c7604f6999763da2aa5d7d719e13966beb8cf49b1b05fc093954d1cb236329e0c77d0cb515ee2bd8480a6cf2c2c5848a5116221da4c60516badae62342af4d879a262f7c3458d2497570d341a18baa92f313ec4bc4b75800239f45ba95a291a317646c3430d91a20c320fcc23303f20d84b1848738ce601de7558f2d00ee3fba172c09b025e0ddcb5c41f9a91e07e4abb82b306ba62040c2823305ca21cc6c6441bac8216ca172c1f90b0e55dc1e882b306ce0d74c40818f04660004a5d936722d60b948bb9003083545aed3393c10b6521ceb20916a88370a745368ba5171e2bf431d968c83f3523cabb82b3265655dc159836706ba063c119939f0482090c9658013002e17642ee87df05ce52ec9b384b113020df4bcd841b10e607e4aa55577846658c275ac09b06ee597c6f7497992f23ad2a19c2f723d14bd6c91927da4fa48b42f9922aa4fb17b42f7922e910749f482042dd91060b7293ec2ff245d1c362f9869725ea4b92311c6230e19484e661959b0855475ebf793d71991117622e963aa137426c2ce964ea1375ecc63b4f5ba4260a72038c0292aee01c2753c071102f00a4af5470d8e1a205a557c43f1b920c5c2ee8f5a885b10b44058ad5072e2aba216d09b17d107e6753842d2ba6073c14981f88d7f1afc73a519b8d72027c6f647698ed2577280fd17b2356466c80f8c5d823a4f823b4d4330ed23172892d263221a49848a7909323a107e65358a5114ea2a0c0fc8a6e856f15d415b502d8bca56ea763d4bd056244548924e8f9d1e3b1a41dc5f71075048e81691bb23d244c48eb812327c13f6693e8fa91fbe124c7ec527dacb248ac24a927cacb3126424b9224a3cf479c83882ff2505593e2cf8aa0ac9b6204c5556459b06341a16ec2dd0bd158ee2f08416ac6358c40894d079a16341ab18c0e9057502f62f980bcac530ecc67a55dd96261da4582493ba53a24ea03bd6f900ed06f60de95dc943b1cc450e5625aff2617a811d1bf224e0bdc81151c3a3860a72b0ec6eb16fd33ae55b8ceb15f14d7640a85c896930e241d18b48a10f44ac813908723a9400e80197e899b70e541d68cdaa2074d7415d4f97a2063eaa745ce8b1f2d58567e59059039e474ab09d1b92b02483c8d9909321e95816b0291baa39f00b4740510ba39e497c92e914d2126442ab08cf3909263ccab02d22d227e43f4849922aa097124c244904aabff3c4c78384911d192a4606981e926091c363868a90a4cf102466650879bfe46ca09cc0210272033273ad2671ce93fa67f482f7210d57d617a82ff1fcd35c606980391ae1579e9a182bea9fb0d8c1624f5786c20b12745ce8b04d63d5a574cef9039e3a4a55fc1b103e12aa65548abf15d253f44924f2d9d563cb433955e3b32e0a7252cc3a7071e2962206c013003a1032ae0c3d707b247b2aaad5550539561e03e9a58ab03422476e826b229d55562a48a10aaa35544636859918ed55462cb859d191938a610482171c52067204cc0991a293eee2299623041513de7dd84f6aa8f162c2ce8d68827354cc09c50e38bfa038a703c8131c0d1d0e13487428a07150428150058d324012849c28f21251bc63789666a14f0eec853466f81da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c2568b750b650f0629d837b02a2031c0bd815d010601fc02f8001087e02e418f94d72ac225fc3c885d90bba31ec04893e9299e027404d84ab26722dd42db8b5709de44921bdc0c701063efc063823300be05740ce816f010601ec1bd8e4b1bb210721bdc0c70a7608cc02f898502ba06740b78217010601fc000958f087e09143c885dd1ea2263c5ad8d27195a0d2c1bd40a18b6602842dc437b96b6308c0fc909919590576063808300be06040ae853b06b2172c07483c1037a05dc2458fbf1c95057600080c7010614ec1b2835906c206042e583c100fe01ec0df81bd02ee1bac02f80e909160574b1f97ef067e14e465b837b23b51bae5ef8acb1a4a349c6568cef1a46334c68d936b10420edc39887a30d4256220aec181010608cc0ae8d7d0bc61bacb6445cb8a7616ee1b082ba8b070d9c15d453ba6be031a245c0832aca176404196792aca17842f1815d0a75031e02f82190b063efc964805f198608cc2dd83612c62160c000819b27960aec0cd816b27525354abf836106b20cfc0ed803b0606122c8cd80c68b774e5402f82331ec5160e02f95928af71ca43e985ba8a7f61f465340c7818e475c4ab4539b00260ca245c30f34b1031e0638bde88bb012c753441b8b960eca209c48b2bfd0f8677e993e85b70b6c80e437b852a30dc6834369813a15ec9d24337866e527a1a6c9c3069a0d0c6524337995a0d1c6774295a48a2974569863b15a10536333870c8217457c83892830e1248aa02fc05f021605342ad805f031a060c041807f00f608cc086988126123c149af8dc9087e4e344bf82ed0bb2176cba98d7d2b9249dc25593390b622bac82a924d2416317492f4215856e4ce20fcc1f930c5053602f8083032e060c2af82150216564403d897f029a099494e85e30c4a057429f414dab22020c11992ef029a04bca049a16842b017c0cb808322d6063403f807b021662049848fb5155e4d7a0fcd8251afd076680d917309fe46320bbd4a11bd90576119897f2c710536c9592ee818f361c6778d251596346c1d0814c81835cdcb178ba880ef166c2cc8a8480bf1504119800101f207e4084805f0126370c1f080c7027629240c78b312a9a05740228485034a03042ad85592a960a140bb8afb2dae07647df937f2cfe4c9415985eb19621fe403b41d996be29745828b5b03b22d62060c23303f2042402f8dc3018e0574aa68b31031e29240bf803907c2024c29c82852f620a542ae8583311a0b94c8082bb264e578410a94b120ee5f9c2ab8cc901810a56063817f03f2017c6e18109046629240ae82852f6255340d28b31090a01140c7813b07c2024c29c80a30a82157c20995cd088210ec9bf83092cfe4c9419a82b30bd61774ad4874b282221ac253880f0b0e0a54c03880119750a5607c8f69066e26542e540c783f2017c6e181090466031c1b4816f08ca505c14a836127290a56049829486d307e402f809312fa07e402f80930a72370c0848d910eea0da41ae82b30f0e5ab4449436983f2017c04981091b8636440c280c7052b0004b0d97b1007600840dc8c0c818f0f840fc805f1b8615041198001138a0a542ad816f0ab214c429594172dea0da40b794170212370c11984650f0e0004049853910d620c4c7380f9018e0aec14d833f0e9e21cc3ef8587293d0a560fc805f012625f40fc805f012614e46e181091b221dd414a835d05660f4444997dd20590a560fc805f012614e40848dc31b221dd4c738185138a0f842a08233083611049ca82bb05360dec14a836886f73d442ee9324852b031c1198835034a0cfc2008dc304e6028c00080f90e9e4c942ed85dd1ba60decadd880f10621f7c2c3829510e62d3c55494791a0a0e846528d0319fe0f1e31d8c3a852b4c6414a889f1142246446b83c729322a8a20dc1f900be024c29c81091b8636443ba855e87c307e402f8dc3021208cc487817f149205741f082852f610f8611981f90212017c6e1890f02ba55340938b31149200e4210809302460f8429581772822106c1598e7d2b623efc0e097bc883708cc0fc805f1b8604244878127012600e4091818f07c25b5c210855b2a9614ac0008fbf300a5ff49bf85cb18ca32ec1d08d0b190d0f860fc81090466017c6e1890f02ba5534598818f1c02640404985390b06042421088790072028c993845d2ffa4c94af090770bba0854a5895a92fce106c1f08f308b07370c3b687790b06369a22ec09308ba224a43cce7b10f24b842ec8416921f07e402f8093121e25f601d944a921f10847df81f900be024c29c8dc302121504000833f2dea364470c98e70eea4e540ed932506060bb41b08d730bb617746e9836b2e0e157c28d890f0ce624ee6c18d0a921f2d3cc1295812b32493a435c58327491e1e049853905660f44bee93a48837507420d47759b861dd43c396810b070dec7c3441b98022f3c5fd953d14f50da601d98aa80bf07e4993805e84c3243c43540c1a2d244bc85291e50c8a478203bccef1a4e3494bd58d1a80bf07e408480a3046603e413084210aba156403b803b01820eec159939503b64c949c682ed1cfa17642f585dd08a63d44b11805f027605fc598954d063e353c6558485034a0f54ce9940b008a203c71683690b06106c3fc8ec112761f14761826d04ce264c85a493b976e0d2c6094801a372560464398090c8a) (ReplayFast.packedGroup 6 0x213c539823511270d741ea484f90f22944be28d8312520d4c490884f150521e65288a6f10f239f453983471b0521e65378a5110e62a0441380371392133c53683431b0629ccc808a832e5a24b44bb985b341921ce44987b910f22a0c01b89c904525c4449a88db125e256c4ce899b14a264b47aa863b14e65fd43af88731cfa1a7434f85f3260e1bec5364893950a21e454180371392294431d875f0dfe29ea43cc037139208a4b88893511b624a449086c110f229bcc808a731bca4f6243cc81f0e7e213cc808037139229cc357986c909f50dc267982b0f5a1eac53d8a7114fe5f042c4941b32da29f2357ca73006e27245428623321a3a8c538454b8db6046ca1e44cf8d5e2a0c2678a750aa6152c54086b114f200044e486af1506133c53a881b10f25b6a2a5c6af1506133c53a869b10065f7c4af8931120e00dc4e4884f0a96376c53e840129661504c44487980da2942357c8790b0e227c54088930d5e1ab43fe98b93109227e01b89c90452133c53a87f50d36200c487889f14f61534bfa862b0f261e342ad981114fa521c53c490f806e272411484cf14ea1a6c19f836714e6524c528489f90f2224e03b8a7a90f300dc4e484cf14ea1a6c43c8a8111265a1a43cc879150a227c4118a7306ce1b4488b489f806e27243588a7901c21acc5358229099e29d434d88032ef2393453e84012ea121e601b89c90d6229e407086b314d608a42678a750d362054bdd9779080262fc53e44cf900621e454086ad0d5e133c541855d34a6573c53d833f06ce62e403b83b314e521e6360890f099f21e453c803713920384114889f099e040a487ca83150224ec4878a7a92772a0c3fe87f5100615743c9833f06ce29cc53d83b30b0e1f7403b490f806e27242ae862b0d36200cb438077301e4b2a450c81f29023c7a43cc6b10d7a4bb443c484f94f21af453586b11502206434d880304525f8453a8c3f14fa1524b96933714a1133e4508229113e4d8c070881b0d365cb4a6f892911fe12e4200804d2e5a24b448c808b004a200c4ce899b2f2a29f453d872f121e02ec267884e921f165c4398a7304362942450c54f14f5227e070869b1006216442e88ff125e12e4b9684010a925e5453e48938c7a294243cc037139121ce01b8235139208a44398a81105e21e454283d5067e0d7453796cf14f521ce01b8873150a21e65288e7d14da0d44cf3835d14de1cc4b998a7a90e727242ce88150452171c497895b0d0e29447aa9901150521ae40f971e82232e3c0888afc84f3199c13c483187860aea400d20f23f6123490547f9892648f2347c5f3115e22c4456894d0bae259434787878c5a1c2a3bcc10501b213123bad2a902011d2e4c187148e5305540a780212a66386a04bc17f02aa053c11687150036025c6ab8d8c8e2b0a2414385df1b291bae51980ab15a519ae7048d628c530bdcaad42a385460a14995461fa93e3cb45a545cb806e3d5a2ddc5ad03e914ee00b801d010914e602880f68a5f2da45d744efa77a12ba245da811d160a4474790ec883f49f491792032082450487f83db0cd60db4a8143fd9e0646fc21991e8878316b43ef43279dba453c219913884af1fb4b7040d78c3e035a124d9212dc508cebeb8a7283f30c9c75a821e837b5d9c5ea4185973e2fa45d68301177505762978f5082175a8c1be4109ab862f62073c1cf1f5503169b290b680e70f640268072817f418c20f40838c1a095a03fce8732be3b8203dd6dd1cda1f5a02fc77d00f500dec408037264e017a01bc05f1e0a000402f8083006e08ccbe881132976318c072807f2dea365a041c03701065f44a5d8c63006e020ca5d8f8c80ff00dc07280e726f2535203dc7ef29c1017e02f810d00be01fc03d8037046602fc0bd814f03f23eca05fc05f00fe01ec01b82333135017e01b83c102ae017c1e08311000205741e0803702ae38941b09577018a032405f94f50466042cd2c82bb030a04246ca94510fd206dc94e93570a820d841b2833f264a0c0caf085db0a564cc427d81bd2249042e1e08361006e055cabb815d019253d406280011c325bdc08487e91b2a5144a9997b1062253d41b0836502ae09243ef8db91ea6042cd08876887834e5401b823302260394a5d80e719f10deea9b90de83f3535c6c041bdac8a24ecd43415d806e08cc0ae815702aa053c0de946503f1057602f8037046605740ab817d02aa053c0de81f9a9ae37ea0dec2331c8105760ae8109006e0324bec8421038a08cc6bd939503b64c94181946506c2176c2ee94510fd236547a884fb0fbe06dc99890872216551c5de415d806e08cccfc405f806e08cc9734037b10200dc782805f046600dc07493270225031e676982280bf00dc782805f043200dc2dd92ca814305a46034037818e020c7df80c700be057429d8037333a372201bc05f018e02840bd803701d208cc03d807f02ba2b1c6d084c30916392c6c48c7b056610fc0de80832fde017c2559339210a345a050c0370a760acc11980c700f603a403f805f02ba2b1c00f8083000206744c2816f233659e408681f9330e4ecc3c8871b2be20decb0d93e32ae2028483484b108f50dee314866f0e2907e6b3c8e4b05da32c421f824530a617748b08f5103f2407a01bc0c7010601fc29d837b02f605441e0803707fa1764a6794d72ac225fc63d8091013a)) (q (ReplayFast.packedGroup 6 0x6740cf9449006248c4b2995490f6a339a0f5c03d03d6661cc6e822d007a016c0f593b3033a55240cf82c11b7a08ca160c037055f00c4918965283d707ac15781811b2a0d9c0da82c106f90abe01e8367055e17942ee86e9315a20ac11942af807a07ac0c08d9506ce0abc3c5954905830a9415d42af845a016c0da81eb006e00f4cd0836505ce14ec1b393150e8a06046ca82af2b8a64d4881844e855f06d4a9b987d03e207b4173824b8b5a58320f5c365007a08b402d99a103d614fca9b41eb807a016cc84816902d653541b38365045a66840da81eb1a76092c1c287fd326a0994aed424b83a207ac3bd836705760a9c36a41eb86ce00dc162803d2cb507461b3823280b7053c0aa805b06ce05f42768d9480b70ef40da81d118f6016c116803d029e0554095808f2519074601e8218825725acbbb405b82ae053c01e81b53202074402d812b049607ac0aa8157029e06d41de822d0bbe09f45609776849700dc160412b836a04ac1be41d182aa053c01e81b5077a08b401b988d252a38c402e85df1faa332ca6893b32a91016e415805b07024a6472a405b9dc64eca01ec1b5077a156c01e805b029e055c0aa954d0bbe3f540e8837b200a13a4a7385af104a54ac445872900b2623435f41d1807a00dc02d81b5077a55340bf8d712519056e64f82c480b700f40e8822d00b6092c15785af0f6e00dc2ae855b02b6539c9a89548855f06d42d5952b03da628404b424b83a200f42ad855d036a0ef4116824b0b5e20943d691288497016c2ad822d0aba00dc01e815b0f6e539cc78847915ba260c01d944883a308b4a29415b836a0ef4274953702b6271427393d30f6e5b64a6085e310924d420adc4e9077a056c2d7856d070a130c04b8849000e1784a1f86b8812f12fc15784c080b700f42ad855d045a00dc02d84e906f613a40da81ef138a391427384190f6e5b649a894c080b700f401b81b5045a64040f8900529ce16bc44582c4807b08b401b8097007a2b749188dbd03a2016c16241d1812e00dc116803d15ba48c46de81d115720b120e8c097045a00f456e92311b7a0aea01ec037007a03d4cf8803703a200f407a824a889706d411699a909465122125cbaf0581074601e882b175e03d483a403d812e06d4116803d03e1016e3b8844a807b016c154822d012e06d40f680cb00b6177c10b855b203a13a42ae80f1083200f4c8085ad0b0e07442ae8037045a025c0da81ed01960ef45dc41d18aba150401b833f032e074202dc22d012e06d40f680c30aba00f4c8085ad0b0e085c2ad8541077a00dc67d824b340a14e402d84e91c660cfc0e8c7890f02386430f40978aba06d41de814f02aa55347ea872b0b5207ac04b872b0b5a05540da83bd2a9a053c2ef8157031e08b4aa499b10fe204acc468bd903a1025eb5180970bb64b12395c155036a0ef4aa6814f0bbe00dc7ea815702fe08b49df8d9d340a0164c46812b0e56179404b4be1a43248bc280904097b364d4a1d4bbdb1b219025dccce71c65222e41583bd23921f4c38987190eda222a5d7c3671ba12ea636c952c971f17dc3874237846e0f52073c0e720812dee8ca8f8322ca465c80d94cb23192dd6097832f250e00825b4c2650bc655f25a4cb492cad19be2f486bb0cdd05d616c817496b31f1444b4b578002277c0578afc86531fcc1948e7496ab1a5415f4b4f8a86132c2c4852328692cfe40e83532da92cc638d8bb895f7037c565c81b0aa601b4a794ab990565322557c2171ae24c1401894d495530824a664aa3803e005413e8e14951f14547024a8586060c94a8f4a83839e01da540c65b281e082a53fc43132c129e602a8d8e8313062453c4a7d8316539253dc037029e16d253cc03723b929d601b82be810b00dc0424a73a71a082a538c52b1dfd29be285843134e529b62fe861b088257e205dc089112a21444a691f301760e64c884a6b8fe620bc65f48cd8bf21df44e498fc912f50641b68897119a0eba52cc3ef124e473a529c4f51b4e529a528ceed22424082145c6bb05150fd63f999be869b0d341fa4a498faa1f4c38d8c590ca927263ea87d30dc63d7a4e2c017003a5834d2849c38f5a1f72468c8d10c024e72246d06d209640f42469034937b402c2449008933b385415f499b9c865a5a4bfd525345525f6adb9525322124ee4f88b9f00da2bf2492d7c90f15243e9e88bea913f08840559468912708a4950487982f6355a439c5dd0bb23712427c0370d5f00d4c324529887e0862267c56f137901de03b8a7a87771b04119c037058901de01b89c9045208cc2a0854f0a8615345418a7d14ea1cf4c5f816f26de100453c80e107762a1403b88152f76171c3f586a112562a044aa98db31161bdc1b383650c461f321ddd96d0e7a133c4128c9b301e321427a8a6d262a29bc1dd83bd14e629c454782c91bf908ce01b89c9045221cc540884f150a4d744968929125e22ec9aa885d04661abc01b89c914d6037c5378a51049a625c0828a7900da29d4294825f217e15642ae8a7d15060d2cab346af90e62a0435782b514e51abe1198a6f006e2724114884f150a4d7449a88db124a2942119c037139208a44278a8526ba24d446d887911262a0c39f86af0465224e43c8a73006e2724114884f150a4d7449a88db325a294243cc873150208d44178892909f21cc540882710f2) (q (ReplayFast.packedGroup 6 0x1214096848d138a2c8c4da83c10b0e00ec0018ffd000b00dc47c400387ae1b6c11e87c50be61994a23868f260e252c4a786070c124ab44b1870f0e1613f43aa86330c5a18c42f68003000a0d542339977076e0dbc49187e496471f142f986673222252c250c8c1115a1282560d011209a40044e3c36d1cd526d6242812d061e271c82b868106220c3c82d88f30f8a0c0c17689b5153f1b6c80649b58be61a5c4a78963136e26d4983870b0c662c524e3c6652091128636d962a891b123409695f3094d1236188812d061e23cc34095f30fbe416c3e2848d17e104b625089c7012a00ec187932501a203542ed9293025929feb3e95ca93bb00ecbf349c7860612844a9809532ba0dfc4e2803b06220c3c82d88f30f8a1a047ff836d264a03545e385db0b564cca4e2c30f06064032250c30f094240dc188830f0946271482d850f20a9271618884a30fbe0c3c82d88f30f8a1a04600499b8c064a124a9c67526d2374a499c3d91aa523ce1879026910f4fec4404681861e409c4e28311061e416c18182ed05264e34c4082a30d023fac7a190092cfe4c9c99286db053640fc2ed85dd1ba60dacc8289c71d4a357444388b105a623cc08a84eb20711a064e282a331020a4c188830f20b617cc18186810db63cfc7f3967f264e4c9414d90110bb6374c4e38ea11aba10cc444806b11ce1a2c05b4681938a0a8cc408311061e416c3e282930be60c0c17686811e7e3f9cb3f9327264a08e414d90110bb6374c4e38ea10866266c0354681938a0a8c9c68311061e416c3e282930be60c0c176823d126600a4d3486810866266c4e789531e7609ac03585ed0536656c8274953854662049c6905b2cfe00ec992809305360a942ed85dd00d6374c7f999051fde3fc4b8384e510aa254c3f488f8939f1c3ca2189708d030c44187905b05da24cc0149a69138a0a8c9c687c50be60c0c19f89dd264e4c947fa906b0bb617746e9836b320a1a0430a9047139e1c3c4b2896d115a239c479970920c2572c82649cf8ce6634c83946819ba60dac049905b0be61a0433995cb139e199482649dd861e0a4c7a4493385262714187893313ba3c149938e8093bb62041878eaf1e9a4dd499289c72d5d24ce4e282a331024e34188830f20b61f1414982ed13ba3a0479d8dc90c1a176c2ee871d28826204144868119465c1c9ac4681847a0f5c2f9870f12ca25b44408de311ce1a04002893293bb2714c40830f264a024c2ed8289138e3aa24e7c3d7328e580a4e3d67f054a0434bc181b526b1271618789c5051e409a4e2c30f1ffd266e1eb85f30d1619f405b88df11ca22044b1878681cb03941e782ba93073bd41478ec892d73ac47708f391bfe3c4a453d97705a61b7c93741c7a72a071a089c03b01a90396b3f932b022652ec18180e532fd204eb8688a684071cc45d941c9851a01da0e3d32b2005045e95287dc81f702242fa83d70cce07240e3802525ee1e044938ba71026237c07d88c11cf21a8c366895f0406045c024901490db046c36d886c911748fc24498cd2419218617f811b0db64aca42ac1e902ba5142427c03701a515e6109857882e717940b94849805229fa294c60321c50ca6401832883f723d4294405980b207ea403c1b917b91ed6222884e8f3f0f6cae0422b845600dc4e7478b84222d022f6c5ed1bd10efe1df942e8f0b1df468447818bea31a23bdc497233d1dce24b918a8af308142bc44bf8bc612fa3a2c397153d1ceea5b8f3c8e7300dc4ee446185fa1182395c1ff23fd1ca61168cce8083010495746f196662c8a23dc9c700ee4f3c4ee40998902026423d46bf9032204c69b40bf8a5602fa35cd81f0575197613a83950cb919be1169a508ca304144309a5e8c97111c323cf050431187e24b85f510a917fe02a80848a7f1c74144807d0322060472e453996aa0aea27cc04d2baa56ba276c06d165d130689f922d0c5240fa25fc7412eb9113e0ea80768313531c1054039b102113c0c4803888f337241054039889e313c047939500723f94187988118f60862227c157272910662ec826287e70fcca1391a687e70fcc8cc84fd22f10fce94584f922e906160c28be6877b549c9f285bc870b0df46e899d50fea26721bec2c505761acc15841ad8f3e0b340d642c183a61444157c02f02964e441f942ad845a06740cf82c1339d08766e9933103d907ae11695f7248e405c9d441d183a2016a076c6f101da652207bc22d03e207d49d48091036200c477940ed8f72191c1cb83a3188501e6c8082c480b700dc116855d033a067c040898302de016c40393b30f22661ccd0803d058a0afc41681770f261b8c362873b2c6a17fc337405b80b615743bf9327339d016e2ae803700b667d40cf405b80b6192c328822d0aba6684a378079006e157482e822d00fa020456396771cbe1ce433782be80f300dc040807d2a6608b40c095fd043d016e01b998106ce4ca41168211043a1574a6a8805006e020401e99a133020d941b3805b0042085c22280790f0a192c32880f7055a16fc3d7899a80b703b4161403d845a00dc1de81b5007a016c0f582af033636540ce880506ce1dcc11986531cc21ac435992e901ed0abe0f5803d00b60abc0cf910500b600f415781d1033d0abe01e805b06fa0604ce18181006e673c157954886fb07ac02d803d036a0ef411680370efe) (ReplayFast.packedGroup 6 0x53489c427f813a17f430d94fd0ca902762fe9325271a12c4215833708420c3c2fe809d06ca57dc32c86192a6a09fc2d396fe84ff1084b03827f09d51146013802f1d190cde25f842b06220c0c2fe85cb06ca19b40e285410c560cfc25884ab0b0e0cdca9786492dfe16cc23887af08a217a437a83610e5a089452b99fd167e433219bc54116b60d841ac83368cdb12fc2e584b1061e0c44001866d038a12acb7f9a4b0f4e09fccaa466d9946073c2b9d0e71f2112fe2158541061e0c44181809d0b960d94000862b06c20d64afb84bf157627445698a5d154a089c3988b3e897f57dca9784b1095616ccc8293bd200601da228c471097e17a2215c30f0622014c2fe85cb06ca1144b03934306c210ac22886590c32581c19f8451296664f4a6a8b7f096212ac26285730b0e39b400f935b172e527a2dfc23103d915d674382931dc1084e8a991bf0236011a04ec213013a12aa109c2110bfa014c10985e30bca37dc26286b131e619543c48450842712c42558575042608442fe80531a2a37dc9478e3f0bc219b42df865908a20d642ac8ece8d2f47e48788b591f3914fe7d08511839e46ca281ceb71c4e140c28892748853074c0e78fdc87c71f142f99942879306c42bb99412525094624685d50e1906ee8498861240506462fb811b0db609420c0d13d244647f443090f880a7065c0294139a6ea4c0a029c13900a600d412285db271a0d64a15800306060c4401b836103020644c408233260a06ec21483e328821c7414483c9320a36548e48a2f220d0f8e11982bb0d660df470a83e323c6201c53b8bbf1f821434488442986c208cc15d86b3006e06040298191006a620498282450bb60d64a158311061e1e1c03e989b079238544038aad104e2f4a1e4d881288214fa0ddc037006a4e347828421028f6194725413980a600d412285db271a0d64a158f0500060c0c188830f05da255c0dd803706c20d940c0819102724bd4c40823305764c140a391b7237646fc3ab8bfe83770c4418180031e0a4e34c40830f12ae014c01a82450bb64bd41ac942b05da00dc1b083650302064411982bb260a04e47a98147204a3e2c8db91bb237e0ebca20853f252257420a3c6b334e64ff40e281150236177c70a8f730a7e28ba09cc42130ca10a2029c035048a176c9c6835928563c14001830306220c3c17681bb021a014c1b08697032e06440c0810d0bba176c210807d31024dd41e4950d027200840e280f72b9604542d484e50a3663e467d82a5028e255c38a851520ce142c14791188e2b222c28687152441051e97a8f17028e58144339399123a25b43f285550eae46fc445d101051e48ba3f2d13d244646dc91086db25d51c5614790f880a706ec08680528d2f0214974853b00a25a643a5837c80a7121401a82450bb64e341ac942b1e0a0c0c188830f0d2e1f940294697837600d49c6800306220c3c19f8361030201f40c8819731024dd41e4950d28f6161ca3c8595a4121434285921087934dd477b821e83770d841878311060600d41ac942b271a09142ed84850d2e222c0299677061e00d4188830306b250ac9c682450bb6121434b888b00a601f40c8989b030212ac258938f05763684d2581ba80a70d64032833f010a2c144d68bad00360074029803706c227dc5e48365044e2f9c40e83cd11aa2364469888d119e255413782710c1a09343b4863b17261acc70a8715051201dcc8291c917c62fa4664859507926724a5c8e631ea5222e01a938d1e0a00dc21087e5b0ca065c725469786220c3c181938d0b9600d412284ab09624e3c34b9a4b00ae0d840c081910576626c6d081bb8b665bfc0dd80208f0f000401a82450bb60d64a158311010a0d84028988126b20df499891c928b91a5e255846720051a0641d99f686ab17bc1aa45eda9561fa4548448f8c7628c21aac7c70a1e273a096d6a52649001618c942880070c3c82c8311061e416c09682ed11e61f141aa8003091a1424829848f025a0c44187905b05da23cc3e283550006123427e802d34d2125c002868106060bb482a9051201a14ac59193ff1ffe04c416d93bc891f04b40018497000a23cc3408311061e416c18182ed201a2c8c2338ffe891b17cc387944312e5000e001830f1e91119e9de995b320a5c721d7d651320a4ef21aac311061e416c1818a9e800b0c44187905b06062a7c1878003271a413c188905b11e61f1434085f305da0014387896d12d2239c4a686970cca3d1c4b99034800b0c3c824812d07ae0c3c188905b11e61f14001938d209e1a042f982ed0cca511c4a8894f129a239c4b1870b0e9a0d540cb8a590842001491c4355a0b61424904412d861e4e3481b400586060c3c2fe8659281e181449c8239047a3f9a001d5f3264e04b401d8311061e416c47987c50d0217cc18182ed000a000c44589bd047a1b6c1aa80932f424c9406a80010bb607146e9836b2a6e0ebc58a89b71822232433d848e86ab1b6c3e285f305da0d5481a8ffb25aa0db42509407129625943c3884086ab12248244003800a12342c3812d06220c3c82d88f30f8a1a042f9830305da0d54560800316462712001cff91ffa000c7fd435580760c0c99294ab17e2176c9eb8dd2800b00ec188830f20b623cc34082ed090a26d41e089c516460d54002900086ab0c3c81b82ed06220c3c82d868111e6)))) (q (q (ReplayFast.packedGroup 6 0x1bc091920c829b0a4c332808b26fa5494b7d412385260c4403792f5090a000c029827f00e21f144be94cb3102012418184ab08b2114c25885951e163b24934856d0a5612f40ca8d7c80e30c449c69211062247541768311000601bc181915302360cdc9c692f500e21214024842109c623a40138fcd039e0982038c071062201bc9c692f500060c0c8a9811b090a0bb490882c123a901c6188806f271a4bd419b80490842121403888df124e4842038c42b009201bc9c6805308a6116418892f5066e0c0c8a988c1256e048c8df922d2452128c90283db0cca053488082cf243614ac77f8070859f22b4181831122a608f417686df318a220418c860d253a42e2091c8ad009201bc9c6805308a6116401d8003066e009c181831122a6046c11e82ed07ae12fc41980870b9615c4b11929d02460c6416882cf318a1b5c1b58c0d08ba47641b691128b9701bc18892628ae30f5c215804900de4e34029845308b20c4497a830322a608f492f84a30a22490c8639a070cca5482288c52b264a62042ee84e527a616a42b881310fd216d225fc8ad06220cdc02590c7009201bc9c6805308a6000c181831122a6046c176929d06320b44c6286d7009201bc9c6805308a6588c188845924a6117629590d129621392215c04900de4e34029845308b20c4497a833700060c0c8a9811b084212141769283245e47ac27182c111be4a0448584a30856012c86990eb21a250e4938851b0dbe69aa215c485023647ac16092810946492c27188e910de237c1eb8027047a20cc046911f08560714bc180f926c209ac15190d28857009cb1643378622014c7954049862201242158fbf242101267df842b2366000c2888027097e11742f7842b0092121418182ed0f8a172c89c823d0db6152c289920b094647ec1ed8665138e1a3c19b90f48b9712fc001851108ba10ac02483031f42165625580270bde0bb43e28485052625f489c90f5023616546fc88b28b2b18a41b593bc8a2310ac0298fbf1e1113060498de2897f3efc215920e88bb3efc037920d0857000c2158049090a4b94474886f0a2a35d2215c00306060c448a9811b005e0bb4024848500de648c1f380531ae6138c13088e8829b0a3c1b6808d04f10126037848500a6000c181831105da07147df92f5009210ac0a6845d22a635cc8f492830236138c0e988df11c649fc46088ad129a128c9249531223a5e0c992967f0bb617741598dd323ae0dacc8281b909d6229a22ec14d05da0c0c001806f1f7e0124242914f02364f820a6c2ed06220c0c00180531f7e0124242814d1df23cac76e8f290f8a145497286db1075053617683110606000c029806f1f7e01242158485029a12fa228c43308a105360018433038a0c0c0a681918e1244aa0a6c0030a2a02dc472896311d221bc46f88ad06060bb40c89151029a4364bc182a32cfe03e422e9088897f3efc0248485016e238c4a688df11820bb418883030006014c037842b25ea07148ea926503a6497c25192432a624444bc182a32cfe03e4863845d853657ea228c26b32e510ae242842b15d202dc219845122561c248ea445191ca258c474886f11be22b40e78fcd06c63de2215d2c323a10d8e28a819086b71f1436d870f12ca0d8c4b440e582362632024c31124220c0c89c800306b646cc0e9831100de0c0c18780bf0092489c91580e7216e128cd0b91f90c160a8c20f404986b646cc05f800303a60c4403792f5090a1f1402492251f5242d42519201138e0a8c87e404986b646cc3e28003047a1b6c05f80e5004e0c4403792f5090a0bb419f842b0b9e174c30486070d1e380c31483b7072a0dbc9be8951129e212c4b1870b0eaa18c4319893d00ea22ec024832288570d6c8d987c500061b6c05f853f000646cc0e9831100de4bd4242842b0946482a215c00302360bb4228842b07b61e7cd0b90ac88a3199496a82a3215910ae11e842a81cb014c78440bfa41e000c0e9831100de4bd40e2848500a60c0c18782ed0f8a10f49128fa9094648041ed8665138e43f40499783264a03942ec85db0bba130c144836b320a1304a818997115a185490f896523ee534c05f9216887b1f1436d811b047a074c242860d0a7e482c25191fb07b61994215d603072a4c1a1b1c8ad129a18a41ca85cc86b7144400143378c520dac09642dd852601da130c86f0285084e31d8b60817b44cc0e78f7c813b144c13f82ed0f86152c56a91271eea3b6c14980bd00da29a2038d0b92ada59fa004c23d0f62152c36d8009004e1c3c7898f071e22258c84986651d92175c30682a31d7101be0388fbf013a17f430d80710cb20d6c1b1806f00024c9c88284ab277a4a7415d837d1bda5e7a038c5fd264a0bb418783110606000c0298485013a10f42108a6d00e2255c109806f2a5e12c413f93a92bee16ccb7f856104c246d4384912c84c30474130407186c2027421e831100de186c53685fd00a60c0c18793252a5e12c42558071320a0b749ed968b0b6501c6258952f00e2460cc84427f80561142038cce32dfe263a037c09d0c3629b42fe848500a6000c1818311061e0bb432a86570e9a0d6c210843d253a09fc07c9325095652ec90a93bd0346165419b8071085601bc8d9845d214101c686392111e56012c038442b8f8a053438890f4866f3ca4907845d218905363e2828f2126) (q (ReplayFast.packedGroup 6 0x2fc74c42d39e2a3cccb0885f505810b3e02983111e56048c02480bd07f601bc029800306220c3c17686db0be61f1416989650e1e143428a8eab1e1a62040c882db059e04b499297a12d16176c19bd4d910a90b6e7838e8d08260532169c123009202f41fd806f00a6000c17688ad121618a41b5812d05b63a34a6582d31e150b6e3e286db0a2a2e3c24687b112d20e544a694471d2259440c88561201e3a52091c0531e5102f6037804900a6000c1888421017a3ce478081231da60db431488b311ce2a3c6bd8f128247014c05e8f0108420124001830306220c3c0918d7b12d5048e0e281cf017e3a7205ec0491af60c4402980bd1e0601bc21080030e123bd205ec42100de0124029800305da02f419b86db0be61f1416881231af63a340e7829300fe225c2898ec91e1e0b4e0c88413029a3c1a091c2ed0006108419b806f0db61f14168804900a6048c0e281d31af60b3c78742d1805e145434042cf817e3b244c1886113ba3c1a091c3370f8a02f4210806f00a6000c1768dff2be6620400481231d92260c0a4c36d04fd048e01d804906064c94bd0812d017e176ca55838103d24a24a6c87fd099d00263e285f300de0124029800306060bb4787851321263b249938953001102fe01d957a817b1084001806f02360124029830306220c3c1768eb3017e02f40918e9f0056073c0a5877711ca25cc6bd8f148247014c188800300de046c024830305da048c16988b511d2052476a932512a6180c7908e491e29052608d82d311664e6414786671b9e0522091c06f00a60c441b5836d025a3b5205ec30f0622014c02480bf00de000c17685f30f8a01fc05e40bf9af63aaa05ec7c50be60c4402983031d661084037800305da424c387896512da22b44738629151e0dac05e938d1d1902f6029812d2be63b2203fc02b039e152a037c04900a6000c181831105da01bc05e80bf1db235ec8a98edb264e01fa05fc303017e01bc024842107f6048c89c914b084e29b48a14123886244e205fc0491af6048c0018027017a01bc181831122a601248939327017e073c7ba41238006048c16781cf060601bc9938f78859f0c0c89541918ada5942091c3030622454c0018515017a17cc1769a72817b01bc31583030622454c024805300060c3c176833f22663b8470580270246456cade8a6d0f124504c8e91450bee14541f8804d11be23a4475886f059e101c28d8191002e00ec7be80bd28b6455c16887df22ba07d43e3849515c50b4670686ef27a658743f742cf8a2a1744309860f2fee1a0440887bd2cdd0646963806e82470c0c0378049024606448a0412386060c448a985f7024506462fe83fe8247000c02983031dc201bc1768a6f264e02f203fc5150f8a15d4743807f04a102fe3e285f31eea68c4149897d029a435c1d7913680df0c0c18891530092014c00182ed00de454409180bf225617cc168914c82632504d11406f8606012403781228087010c02492ba824735ec89c406f80060c0c1888053017e0bb4037812322a102fe05f914e8247454c36c8515005e1a043e2912a80df01bc181831122a6000c28a804900a645448a780bf1a26657c24491491ef229fc8a340bf88663b72037c3030622454c0018515324600bc02482ed08422a3c46f88e911ca242c437896300de0474c0b84db261a4b5a037c30300de4542038d3ff003e63a2037c00306060c448a9842107ce014c22c845300920c3c8958a8f11c6253447289630a2a00bc17687c50e222e3c3a686d700de12248a498d5228d01be17687c5171e1b5c2ea83e317220a3c36091490a5646249e990db02620b6c606404980a6000c181831105da12140378049084201c405f83e73246138c28a88e512c6048c38481910f8a534c5c786d705a24534167914885a314540e99a72859f1164229852b0a22577c25541918606000c024842100e2064405f41238092108418880bf07ce0c0c1878f53090a0124210806f062202fcc91800309c623944b188e910de237c48588ad00e214541f3805306060bb41b1915f1dc2048c0e980bd22ba4e24251908d08b2114c77f851b0a5638448ab412388421454d3940bf80e201bc029800306060c4417680bf0a26048c9c692f5237a3c4c8a087c703a6009c2a54123a71a01c405f87c30be6000c289805305da46cc0e981230a96009c7844123860644e205fc123017e57cc8d940bf824657cc9058071059e17bc09180a3009201bc029800306060c4418782ed0946116422982d124063c4c8a083db004e046c36d851117c2486422e90b7017e18340a5841f0982219222eceff253a146c18c98a285a301c43e2812309460b3c242800306060bb4168845d22721f142f789c721e911768799137051e2c8a168d3250bb6374c1b5913923f619941ed823d0db61a3c31442cf8246028c038804900de1214029800306060c4418782ed059e57cc97a9225245644fc25187c508b2114c90089c721fa0a8c28890b50ce602fc00442cfa37612948f0412380de048c16782d1271a46ea168c00300de073c9c68fa8859f048c168938d059d10f6286842b804e21b2167c003039e014c1818f75059e01c42f7804900de0bb421e84531eb20d6494e42d1a71a46ca167c2cf271a46f2167c30f271a039a091d38d024509feb108628824746cc7d08123241d098645686288247) (ReplayFast.packedGroup 6 0x124181830f017e5e840969325000208bc0da95372d1668142ec852f28a603a4135945110aa0cac85840e5811a0bb40018009017a01bc36d809d00e21f14029833701ca009c0e981cb00920c0c188921d022606040e281bb06f604b20ddd0f90e2a05220c0c0bf13ba1c540c041138f8a17cc849854b21f2071405f405380a60bb4001806f0012009c04e80bd00e2074c04687c50be6044c0dd8997243d074e3e285f30a26074c2a54053811a027405e80710f8a072c03786db0092014c00182ed0a2a0b443d89093038a02fcb9341bb811a027405e8071039600ec03780490006620491281130c5222b44b294d3242e4c942f685dd040e085c0ae4113811a072c04e806f06d60db409690fc811b57cc0e54071839657cc05e800900de000c0388515011a18a445988e712e24982046c1cb00de02f436d809d0012000c176836b06da04b488d8433066e0e646ff407186224bd40e5806f017a1b6c004823d0092000c18782ed2456039491082af0c5222cc45881bb2d362f840468113012a01c473891f90cbe182c1ec85d68227000c004802700de046c11e920307b620f4025804d216e29c48fc408d861e0c445f080bd00065a6c03782af0c5222cc47782ed001203949108049001e021c08981e3011a47e430596472a06197c23195cb24050236024830300e214ac901919d011a0e0413041bb800602f403781cb055e18a4456831125ea0274004804905da06ea157c09d00de0dac1b68261825a43fa0ddc03b0db6009c08d886512ca052c38781c503a60eb405f922721fe5f9c0dd41cb85a60bb4001806f0012027405e804306224bd490781cb039e046c28a8ba3055e10ccc9241cb8db6009c08d8fdf1f561454219835517460fc419b81cb11be1f044c5826085a70c4402192f500de02f436d809d001201240298003061e0bb43e282d300fe3a6c1688fa501ca3ea203fc7c5039e0a4c03f8897029a1ec42868503131e47f40c890f885a7027405e87c50622010c97a806f0092014c001830f05da0b4c16d81cf052601fc44b814d0f62508c70e90fd0322480216dc7c50db63ea4b8d82d085a7027405e87c50622010c97a806f0db60024024800305da0b4c16d83371ece3e5c1b6853f04fd0cde21982d085b71f14013811b039e0a4ca65807f112e1ec428990f721f60b6c879814d8922053216dc6db047a15b4038869705b6146c9ff84e5003e179424042db8c160f6427c95af010e23b4821848080e314ac03842d38622010c97a82db05a50b764a5884085b70bb400180bd013a0a4c3e2806f039e09fc1b587b10db60024013811b047a012418183af054636bc14d82db009618341358e1f134a221481d8937010e60ea16dd1c7029a42b2169c09d017a0c4402192f500de1b6c0018009047a012418782ed05a6144c28a8ca31f4e06447cf83db0cca0b6c43f950310860dac00482a31b5e55b47ac42db8c1618347ce8a711eb10b4e3e2842a817b02f41889264859f0d8453b42c1851e0a4c7b840bd808600dc05e809d00060024037804906220c3c17682cf1a9a48442fa82c105a60a4c7e642d393f22c1c0368bdb06c23f3c162962534950b3e01b80bd009200ecc4080d10122023c6c842c182361f7c21481f5059e1f241608ae309323eb2167c2dd1fb90b0624982c0817b02f41888043242102f6001800900de046c188830f05da0f9c05e927b20ce10c49fe804725ea4c9c6a640bd80120c4405e843124b102f6001806f06220bb405e850b24b102f62fa90c8813b0c448ea8003008602f4176806f059e02748d942cf808602f4037800305da028c8de811b0c424f8205ec0bd1f3257cc05e806f0006014c8de82cf35061c22167c0bd264e3e6205ec0bd009235ec004806f00a6000c8d9870908624f7c53691cc817b01246bd80bd038a17cc03786db001201240298003066e10841b18f8b237600ec167948d00920b6c3338f8b007662040018009004e01bc08d823d23620b4c84f86270656034c08798aa866f01bc0018053066e0d8ebfe8708866f000c029804900de002405e81c5066e17cc36d8f8b23760b6c01d948d0cce000c004802700de046c11e91b105a6685c84f4337a7ee0b3a16dcf8b017e4392167c5f30db6009c08d823d0e123e2c8dd82cf017e199c87242cf9f1646bc01d83d9009a182c43e883d010e035205ec0bd0cce09cc167804323650b4e1ed808d18b50b3e2f9806f0db6000c004823d06060c4417683d70a2a23746ff886527321084219888112da1814ad3874d266a449205ec06f0db6000c004802705da0cfc167851528aa0edc05e42cf80060024013806f02360bb4167814b10ca22b4314836b00863e2c09690e4859f01240018311061e144c28685011af63e8c8db98811f1643948da93252f4202fc2ed85dd066d048e2a49850817b17cc36d8027023608f41eb851514de1ec446e8dff28aa0abc3df87bb10ca1ddc9cc84330cfe22b42eb896d0c521cccad3966f0ece18444ba88b9118a53da04ec11b092e4f82004c00900a63be2004c123009202f4001806f00a60c440048f2b07f60bb404e851521263b3204ec7c50db6046c764898321260db443085132cc609fc7838f0f1d1a07144ee40098246012405e83fb000601bc08d805306060c4418782ed059e1f7c16985f30f8a0b6c3d880091e1e07d404e42db838a))) (q (ReplayFast.packedGroup 6 0x30d448042af8b322d6a13fc5a1044a4b6c9a7994a84c3000c1ea425b8c723182129cdd309dd08f60558a9883a7005441f415b82b60d7c39f8253238a1c64a1b86e903a61adcc4699930ab652f41df99010575056e0ad9437047a074cb5080172771095ec80823282b764041af873f006e056c129c1d3259508f6129990106be1cfc01b815b311a640439f8037280608f2129d43705c2074cc52425180664ae211ece610589074ec8098810e7e3a8cb97988d286e0d7c01b82331056694c0e998bb06163efc712819f27e21e34a1d8df30a821934be4932709d21e84a1281090b0a16cc2578978845f096c15d41d3861250da084caad0211072e0ab99ce821301dc71a810883933ab459a41bbafc218e412b41918dee039a0c0c7170e3e17a20a5d8810dda2b1a0a4d881045a4bf20a1c4012f9d04e637b9640825b1424285905a822708b4c4d410f85fe125c3e2825081d31fe4920848724b9039e0018316812f5514cad809681cb1ac4aa28f9281ab019410c40c5b10211ca05fc6031b9102f6c408138816b1ae415f409d806e28ba046c2c1223e0a347f140878c364cd203fc769052a02ac438848f0dd501c659b890f00ed01be001939480a71c143988762809317d4148897f2c15010e28a8252805714acaf8400f80064e7a004c049001206d400799b12592000c9ca8243205636f4ada887306f9002600790ff237a000c9ca8fab051a003c87f91bd067e000c00292c9009201bc0389141265e014c03f8371245e486436c9041023a2f840e2823b24560224015945b001221944349399256e242c428896d09b202d4ae380dd2442065c789806701fa010ca878b1c80ff2f84624407180de003c87f91bd00060db49ca8b9b051a3eaa024d2c9001e43fc8de80030091014e001805280df4b2482091bd00060bcc441914100a71d3c00b96a080934e547d580e70391010e18c83250189003e96480271e26003c9018003272a46f4002922b01ce010c9de82a3216e09ac0248a5503ea36f46fa8b20808746f447a8882801f003c0219220809346f400192c9291e220c57e404380064e548de800524560a8c9af92c904860904a4790b71e26410407397310046220c025826b086a14346f8400f80064e547d5808b237a0014915800f004e3c4c15192c904860904a47932b216e039c2f585db002a220c14d826b0512295403594491b7a1b0411782c4804f000c9af400f80064d7c21080052ba6003c7898003237a4e547d581cf0276009415182430482523c85b85d90026220c11c804b083a14ac004400fa5924102004d21917c20f7408e960e800b4b2c001c0491af6000c002920e800702f40018009004e01bc17685f70a2a21b4176800300de002401380bd0a2a046cad0809d017a014c2fe800505da000c0378009004e003c21384210a2a17dc08d86290732052c9cc896d2b4e1d3432c861b2469003e28a85f72c65001602985fd00de02f436d809d047a000c17685f30f8a0014360800f12ca25b4473804300e20f5c16892e5084219ec443407180de000c007896d27320bb40298009004e046c993853f0285003e176800300de027405e80530bfa0014360800f001217cc3e2843d004e074c31586db023608f4024833f29a61c3c38585150e9a20646bd865b0caa647ca0284210c0a186c03f808700e2198435090bb2a5a47ba043c5f306de198ca81407180fe17cc36d823d011a359c45885d70cca01c4026823d011a359c45988ef107a1014ad6808709661cbc23f8e392cdd02361db808c80ff0f641ed807180fe43c2007c7c50be61b6c147836d0cce18a425088af12ca225438582790e9a003c32a86052a05001605e809d00de0bb4002828f0cce128416e400585da000c0378009017a17cc04e87c5004e010c002851510d90016176800300de002405e85f3013a1f1421e802700a618ac36d811b067e01c400281cf052609fc1da836f028621944349399115a232c4a6896d1c060ec4348870b103a1984046c7312cdd01fe8fa91ed032247c2002c05305da0c3c1888003009201bc04e80bd001217cc3e2843d264e01fc5369881004e074c08d8fa71f3a02fc0e2854b194602347cf8665028617cc36d823d10ca22b44998e03000a3d6203fc5f300fe3e9205fc053264e027405e806f000600240248303062229b43e285f3004e0bb405f854b06b64ce473f932c817f14049038191017e4ce42db9905059d02fe1fa894103224ce42d89905214e29da038d88105da000c0378009004e027405e81d30be60124188830f21f601c47b394cb029a01fc87b90f30ada16c4046c049061e40ac1e48d9080e34c9c029c06f017a1b6c04e80030012009c02482ed039601c42f987c5011a014c19b80e501aa152c0e280bf21e903963e285f30db60a3c1b686670c521284457894b12ca2254348870b04f218b4007950281ab03540e281cb0092213a06ac0e9000602f428080e5011a0bb4004806f0db6027403887c500a60cdcc40802703a6072c01d8049022643dc87d812d2956034c06a808f264a17743f4810f02b904b6074808d000602f428082ed001201bc36d809d00e21f14029833721ee62040e5803b009204b410b85ec825b072c0729881007621542ee824482271f14147814881d3000c05e850101ca0234176800900de1b6c04e80710f8a014c19b98810396) (q (ReplayFast.packedGroup 6 0x1c9c188828b06660b5c19884890762082c028803100410a2e0f481e30b5a209c209820b0062594c9e1425d816a08c44148e5307a9079e954988883cb02d4729954e83c300dc55841d1854e5e1a05ac03d0c52209438d87190e2666d405a81d1230607d43e9902b006e08b4afb9a4d339e118c0d9876d099e0ce414586c506f9074605a86290e261c6441281d1006e05540f087d306221aecaf341e1845a66d441287dd077a1ca40f987a92662097415d41d18c521c643fd88030eda6254a9381e703c2053c0aa812b331205f424940b58c5202d40f281df336a074419b88790575074610c877d0c2502d631880b500aa363c0e8865320f902d631499b5082a18b431480010e261c6441280b504321aec3b68311064a1f4c12e8f808c6318b431499b50e261c643188415000202d435d95a2882b105483e82c48c6318b4314810d336a18c42d6947b06f918c608680312606583404783848c5b18a438987190e362094ad88dd301261aec2f087a9099e0ef410c85ad260518a63bf8613a0fa095a0bec17d02f605fc10c44f982ae08b4a9393eb28f6514c9f683b109f200c4a068055067518460be8d568c1f270c7c344e7ac1a662a062d23b01891396273959509c918360aa814885730ae4306815b17562c0c1a08afe80bb0174132460d95fa2e7415c834702b62e6224cd86902da00c424c453382da05221dcc2250a66691467a8a2b25b62f0449581ff0771182e99f8f1b1a51181e2fc83710bd1180e28680d08adf0d6c32c452d806e00e224ac37b092a4fa4296856f062117462fb99f726e623842e889448be700b42fa963c8bdb62bcb0398fd0bf2538469084c08bab204c4ae454b8a9642ba2e9c08100fa4de495345cb8bf21df432a45bd95ba118a2dbd17104651696c6488448b07004c00d9586887308b401b990900fa0204243811280b70d9402d41ebabee06cc0f543c58062078c1b741c7b0220c42075c1c7006e28142c1833f06ce0d9460f8c15044e03ac1e2839b172903ae21c8c23006e28140e38583163201b41b38c1f067e2364498885f297e30a42d28271185e20ac0758d831046151c6158303151638bccb58c27253630b2138c8d5111a01b431e82708b4b10e46118037140a071c2c18367183e2c6446c885f297e30a446b895b0d361ac4617863d3395160e0e38b190b0615042d28c1f1b060d1c0ad8c1a8b4b64040e34583838e0aec41684391846086478287910f2656acaf68e4a8acb00c4c27443994ea071c41586530aba30842c18792838f00dc5028229038d093e220844701ca113410541c79062307c5ca856500ca093c10c8361038d093e2b28c310872206c4188c1f1632093c01b85410ab21724615892d2d2a22ec135956718360d745aa45659862206c2d285412a7215922d2c831183e00dc2d28c2b16aa20c460f8a75046a20bc1b0935f2fe255fa2d2c831183e093c6188549231e3c942cac36126bd1596618843914ea206c01b8a050a8215642e496db185624bc614872f10ba041406c8201311e4e0a1dbc69514e9093e19f8a75049e1a5460f424f8b2a30c20b0c731076e18ec11488190d4251ac78f946d19164b44012895912be019c45d8977120e05843b08bd1292e1c0c37d808b0aca19a4127883d2b0a1e9221cc037140a10e461480e1184630c401b8a0504522b2c58c44399862308c2a98c23186226e44dd8037140a206c1149569125a24bc478885d12b616dc61786390b4a2c6403698152fea1d7c0dd8101087217cc1a88973182a237c73e94630df230ca2d2c0370b4a28122dbc6b1184600dc5028c31103655a4497885d04522c64036843708021de22d2c81b2ad224d446d8c1f325a2c622cac3531631138601084e120d116161e18bbf074251122bdc3110f5610a2209c05d082515e638091aa8aeb1a24a3b422b84564c4a2b8c8270189144e24281970a2264a4c29848532521444289992504d2152e7ae849721890ade10882b71baa179468a4513890a64a428890af04d26492288d3030a1b023c048841c8a0738fc15844f9b10255f227ad88116d104aec40812a89e362045ba43bdb1020ef2277d8810dd9136ec408aae89b3620446844cfb102294a260d881139112fec4088cc897b620452441f9b10207e219ed88106790b96c4082e48967620475a415db1020572252d8810af51286c4092d2893362045484379b1020de224ad88109e1124ec408d8089236204721448fb1023422246d8810f091226c409450890f62049824473b1021b3a232d8812b75118ec408dee88bb6204338412fb10204ba21ed8811ea110aec4094248853620494b441fb102344220ed8812611104ec40876a880f62043b74405b1024f9a02ed88100b90ffec4092a2800f620400343fbb10236b21f1d8811b490f76c408d9e87b362046c843c9b102362a1dfd8811ab10ec6c408d4e86f762046954371b1021b8a1b7d88119cd0daec40846486c7620463d435bb10231621aad88116fd0cdec408804865762043d04325b10216f2093d881024d0c46c4084f4843f620410f430f93a62b847658ad686076204cb6873d0af24f9a16ec1ab0b490b6ec4088270f5631620c4d3cd273e004c0c442d380ae363a168d60731f90b3ea5a858f0b3616846b442c1806e5e0a157cb6116ba2d7c01b89e504520abc9c0892f160a256c3fb8ddd0fd6) (ReplayFast.packedGroup 6 0x101cd0a42838f061dc4141443d9bd659246d84135826a5d5221acd770b9110c62c28cc6885f5004a8243c993c2286c1e444159692567cb2b4413870660e2204c5b511f238521ffc2290ca10f362ad93d2879327b45168347143d0efe7a49037092e41621dec4ab2672041a1d2c03728c10e062ac944c862f08c4a29430f8c3668fa030c62700c20ffa138c00100724e540ed831684c70864223820a838f004c00d8e6729d90586413933c825306a413a9a64820f098c0838abd02c2360a083c1c70002098c094874d105e09c4315810726e20c3a137c24d2ace22f4447826e820f04a452f82710c6e18cc31f81c7056a2a24000826313a605840838adb0e5e267c033826b07022a9c0b395670baa22fc45c86ab0d4e246c4ba972326462ea46c2438180ca20bc11a97f1322d09c60e3800113a608a40948161020e5a5456d4263820e105456d41c7820e2b6c09481c702521d3452f91c115be05840838adb0e5e64fc4bd8931006e0f244e941c78a8a2b620b0c1c702c22af40838adb025200dc4e98a5f06a22a5473e8ae30a920e0403b41c782c22af419f869482c30e94094410782c22af40e38129020e2b240b09515157905861df8107025209c41de8ac8820f098c0b0882f020e08d4bf883cc82c300dc4e981290e9a267c4d08adf02de1564083823514be4c74bf9819b23822a9c19f836125822a54544816115ae102407a87e12c7e0dac6d080410aee1154c8f8480877f00dc4e94129877e04a411943bfb2022b82094cae132022af409483bf067e360a1dfc12908262b5c3588abd15c2360cbeb8a77077e398452f873f068e2a9a1dfcabd02525f5c570807707460e6c5719077152904a62098ad7157a2b841df812934762b22094cae10a8e04a456d43bf88262b5c55e8ae1067e4c8446c893134762b242a383bf15b5104e00089d3157a2b8452f8413159215741318adb085e10546c1442f867e0d1cc45873f154d10562a18ad888270384411806d2db6682c2a381c715b50f764b092f087931524c44438195be6224497893512b6236ca8e989f157a64048e08a5e84e32b241c08ac915be18e43a683c915922b7c31c803713a60d745538a5f0e6201b4448863904e264fa1e4c65b23250e0601b89d3077a2b7c1c08d4915290ef611482b514be2bec54443819cfa2b8c40d803713a6154cab4892f12b618e4a8e8076838f0cfc1e18263159204a45708349069e2a9c54a85530e923a8c53b97d682530f0c0b7873d0ab665b40e3882b0f1e59ac37397c931c21934356832b0a3a0c4453b87af025253ea131cabd0702156455e826315c2071cc6d86530de60f32131cabd074a0ef2083c40715c201f40408559285a05bc1e4826327f2396c29b833306ba63bc222810725de177c3ae96c105aa0f721e4d99b154e101c5708a5f06960f22203c23502de0d9c9b788ab1b690f26570823514be00dc4e9807d010201942ac822907922b7c8e0946d15ae1024c1f8e5b154e4b0454480f50fc244541b581bf2ca10f262ac8a5f285a0ad4a678a890b2a646c553824d21290e0652f8381067e0d4c5709963038d0e0601b89d300ca05bc1c08ad726de0f221e6c55902de067c0cd93a9067e08d455e8d830766161c56c8af315d61414283854f0f564b3c26f905b15c2461420343c995c20ef640e803713a6089c1e688d912625fb4ab443a586a6297a138c55115b1071e56f98bf0802156c01b89d302de0f2456b936f1592071c19f97db04e2297a0e3c03713a60ef449a88db2fb6156c01b89d3317e10041e48ad70e7a05bc41083c330da29dc1d288250f5a071cd3043a587862084c368a77074a6464553834714bd0ef60b7803713a6156cc5f840107920ef456b43c9844e208407086a11bb64d149a38e4d121218ac46d97db30da0cfc3e488a515c50efe0b783bda6de2b24be2854d15b10e0611380e134424d8cd0c87e710b22b8447f9517317d0d8e10299cc867344d42a785431a8d09463f8838080330064199942a80330154128801906c60ce200cc055031a062c0bd803700322d52128c055006602140c6818b02f608d4128860d0ba654cc04781f284a3062c128823507aa1fcca72942a84a30c241284363831600dc1548b54867300cca7783631cfa06fc2d94333846a05b46604057806e05bc9a493af033a015c9748106866310f44c74325afae2f52183cb9f18d61a2463343058eea5cb2174c2e9086210bc79a42e9a45610d4789428b830e052a141c3110f5e1172140c90d0d25097688090f70a023fea074c0e91001092e018860283a31134000877d292a14ec16886190c360b6ccc59534825f15c4392411783a20efc00f8117025d08be049950c83d33f4c15f41e58a62119208bc2a505050076374801d0e3e045c17481b12d8208b4afb824b03e1045e0da952b003a1c7c2ed822d288238c4182401d816a045ca44902b2306365405a86e903ca209c08b81e90e4e4d0c3e983111ca65224117801d05d64e8ccda902b0b5a0aec158828104ba230c010820b045a261403e916a84bb460c11697bf130a02048b5401d802e0074089422f86621894132801d079107a64e196c103e9045e37481e5104e07a44e181172b720c1c27c411783d2079441389c32d824fac3749527022e097405a8727060e08bc19d41e98dd207949a18827016a1f4c0f492e31ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x87e2fe9404842f084410f42078422081a0aec21702b90486284812081770a3c05d42dd8522187a159c20909b50a7e2fc84c084e71294a70421f840a0b92103c20509650576103815c83430b5419a4129815628e43448a3c818b13e450080b313b10076589801d018a337c5c68a6702522e2400089ed02c32f0496d81ff314e24aa094c0c5171a0074533954316250316589801d14ce155c06240f1a8e654fa062c0c517120074533803713da0584a4d40c5803a299c58980c516ce167cd228b5301e206845c2800113da03145b38b13003a299c2cf9a4516a621dc45488c71cfa0ad458d80df02522d1ccf49a66834300044f680c516ce2c4c00e8a670b3e69145a980ab03560684a3380df0ac9068600e8a67018a2d9c589859f02c369140b040c5800227b400e8a67162602ac0628b6f2a7e216c9a68551170a0b74a75816196a603c61d38e7d05390316589800113da209c358937101e20ad458d80c5315e05845c287ab192d0586589801d14ce02ac112950910ba24bc42c89210cba1f8c5a3845b0f5a320497040c5856a2c6c41393710d6200044f6801d14ce02acb12864f0622325c5c281a10cba2d1c8e480c50e2e1304711846d24ce458a078c9ed003a299c58980ab16a60aec16e94b1170900761398b8901e2087c5a98b13003a2e341d19a6302c22d9a139c3bb043f00dc1398b8d1052087c5b38b1305662e2434589ab13da4cf411480af053e2e14a3b93810ac651d43f5869f0d3a24a4495892f124223f442e849d093666ec21993b70be200a422f81ff01ba250c0e6856884e72c4c1c383a9053a0d845898387072e2d1c10f8b670b3a1a34159823107aa1fc4aa4803704e62e2458989ed015e546a1c3c21f16ce16741598b89162600dc63a89ec843f087c5c482b381e2675210fc21f171a66d4414823100de5fc42dd421f84622c4c344838716360acc4f68229043e0e3c5bc8599326616fc0ab829c871f2c4c0da838e843f08a458986890146032c06192311c0e2dbc07a93ad043e0e3e5a381b7072e51fc5c2438796261a24a3e8b470a6e1a8ca8895410146161ca8c416196f216641c383a0803b66d45a98b13006e0b1400e8e470a0e2d1a00ed9b5006e0b144f68161170a2c4c5a988230a820864032838f003a4aac5b3438f8b122de20b0c037336a0584162429f8b2e2de2078c33f01e22d9c14f8b5333e62de214fc00113da03c45b38229105e0ad45898b1b015e037ca84885910ba4d544978117171a4cf45c2858b0b8e1f9c14f827304ea54ac5a34117902a5f2a078c38f036a045c15d833f16a64c8446c885f000227b4114848b0ae21504279816f310610145b780f126c6184403299088ae34c8446c8931104655a2245d7ff1b050e3e08b8b1316a62d1c1c483a10ae22e3208bc117056a00044f6836106ba2de4d338b850b12161208bc231056a20bc1b0835d168e0a7459d82c916260e3c58d912b022e122a2c2cb13056a15c45c6881516f20d841ae829d2e6e699c1d48b850f361f344c489311b5115c647a83c08acb0ad458d45578b362de21d0cb790b3253ea1c3c01d171a0e8c589401d904600044f6822929f6171c1d9892f10ba00745b7953f0146155c28385bb168e055c1c3829c803b0cfc1e180010742299c2d683c10a0e549c15d801d29ca05da2abca6707430e8458945518b4e1eac50b4537806e27b2295d48f0fbd102e414964108161f62285d48f1281141ea9b8001003a47220e4c1c9169907560fa81d4818b1fec06283f4891709d4874442d858a20a4a9393e503ea51ec30782b0866f463c285901a83bf640414e412b81864a9c11681df14f604aa0bcc64902f10b8e368860683ab07540834119886600a42fa8889256e239c4a183ef0d16190a07ec0fd0231091e9958247272a00142454295ae861a1c36340c181825aa20d0d625270d0566ab99a22810707449e0400b915a4adc18d82691ace002c04141558a6e39da0a3c037317501fe0ac823500fe05540d0814700360cdc0ef92a6834305646c7807e82b301fc01b8039033d051e00a856480ff01fc34a9901006e053c0ac865b028d056611a81a1269605ac7df9212828f02fc0a3414f806a00fc0cf407f80fe053cce74155b2021a5410c807f006e1abc32d938d1c9501fe34a990133ce00dc03f8155231e196c8ed82af04d209b485198bb1df5055611a83d50fe66404171407f843200dcc80869502aa08d41ea87f333ce10b403f803506dd01fe01b92e92a1a196c1b181c102b2155c2d9986529662e5c7e8807f24e50556c8099e70a0e08d41ea87f30d2a6404cf3852b006e055414a452b98d62a4c1d68b9e852b14ac38083ab13a22b3414a8ad10a921d7a295cb6106a2684c8c74507a00e0a72171cb9702ab05bc02b853c829f08d41ea87f302aa141c0a78157006e14ac17181b506de0862295d9010d2a196c11a83d50fe60554283815733ce1c94b9c92890de208640aa8037010a619402a94b3172e433c8c7826924f111de3be949505a2662c16d865a886310c45df44178efa111ca4a861b0c3254d21f2c52b262a368c1f28ddf082e11dc39d453791d2213442444938c36124a298c7590ba1147684789708a0f4c742ff930a8a0b05b4b00450180fa020472b44f9815a02bc03b44df815621ea267c2fb05f2416a249c4412d99119623598f8888b) (q (ReplayFast.packedGroup 6 0x2ff409a8c03062e10ac5e181b7122e3022054c13518066404607872f006e27fc1148ebd17fa12140d88c1101f239449f5842b03ea0cfc9ee81b32bc902965fe803713fe04d460181c5014a0da4054813d182203e42c9827f181269545e140a5814a304409ec03713fe08845fe81351806166c2a185c3125a25dc05482351cfa2e94cf493d5320232f419f8203181d02a609a8c030a8607145ea832504366542052c03713fe08845fe8135180626c44d785a30a864b6c496892f126a24644bb885d11b64bec5ea81bd181e1cbc37f9765027a4c4c100816702c60594cdd8105176602a4052806504da4c747008836837b4b6c49a88db25f664045ea413d826a300c5fe8593181220542a185a3006e27fc110872f0dfe4c4c29385251b8218ac20084c9178655d4a73849f08d62fd4b5f96db2a762f9209ac13517fa04f403b859b05020d245ea83b3067e0d04607854f037a0d3c8598bb3174a5e345e1434182b6156cc078bb306822e921a4c281046a0d24607855b00ad0d2609a8e7d174a0504140859b006e27fc83d854f0e0a24b44898517099263dccf48be517665ee458842818b3604d439687490e7a2ecc607907b0a9e24b44bb81bd17aa39f45d2834504071c143b141bd86920eca09ecbfd026a04f42d68bed046606c673e9901336a2e94607833f06ba080cb99413d826a29d475e803713fe08ccc8099b51052303c1ae842508562c442168bb303625ee494e87db335a2f9209acc11026a16645fe413597fa304409a839300ee00dc4ff851b06b206f4607854f027a0a020decc11026a101c5ea81bd29f50a065d2833f006e27fc4d889af0f661aa449a8bc311b65ca497d8bb317aa101c1404359867e04d403b8815006e27fc114851b17ca15342e48929126a231446d92fb17aa04f45d2835932022ecc140c48b181d04f640a82290b9224ac4aa934d125a244c1d5908108320504383913b027a1f444a487970f32146426e85f505010e4e03b8c1107362f545fe840317ca0e4c1b38361181e5e3c5d2440387362f542038559181e153cb9e918f06c22e921c9c815006e27fc1148be50a9a17248c789290ab62314607978f2d9e2e941ac8bb280af62fc203836700ad04d601b89ff045204d419f83b317aa0d9c1ae8c0f17665b3c5fe4135845a3af401b89ff045205bc0ce93dd17fa15042ad855900ca5c646078be5060a24bc051885d020a03646ca8bc316220e4cbdc813517650e6e2d083b286b34bbc16382d5261e2f0a10dcbd507362e9456181bd00ee0d64201833f038230242c78501274215746078bfd04362c421acc07706b22f54201d71317660d1c588435997aa208c5f28211038230242c7996b076624b4494833f123224841ac8c0317fa15345a7856733ba100422d8bb32f1a200c20184c717e90d6619f972917660d2460781cb904a1c6c6f94135974a2ff48c1902b162208b41ac972f02b638c40e58d95181e06dc09a8bc31812245c60185592ab22f94200843681f330442dc964b01f2640460740f99d7a08a407c823108de2e941b095f709322eccb67848b86962c42237c54f1d7a08c4b68839317662f0c1ae84991b7910661d5841886d313e40558bec864709b4135832285df0da4177446d849230043438bea88bf4e341058fbb08a369d4963444ba73e4d7c150820a88573af46484425846206dc75e81f088332054395952287d7168435480ab32950eee00784fa86fb3af401b81f527d603dc7228d8f3211053e0a7822d130a000c0cf942b055b08b40508aa9006e0ab41c242f7806e08b42c1814f2a66668c33780c30589048e2a495571dfa048a17ad09705e64e547cd42f3a12e0bdc81342d385a6416c81382f520210b4e169909d22610b4e179943284e30bd45914159aabe538c8c74043884a3ddc7a280431f6d055e1498a82818f2b1451680ab17ad030e000803b0186034404796531c8a4e54001815733aa4c941be85d90a660992061d327272a000c95e815904e24c942ee85d9000200e49ca81db01ce4e3435981570186000ccea93270076308462a985f101e031c10582852a92071c6bc82ea838f071ca0640c7a64a176c9c6803b045a031c1b782d3078a03fe0db878a818f08b401d818300ca150401c81db01ce4e340618485038a000c17680a3084201f42ac8021281a052495884e9022a3034cd280d90b0e031c1e482290b8a4aa407f40c7a03640648b280c7232a69c4841427182ae4e54001812b807604aa0acc157272a000ccea82ba82af4e5400193270076000406985b52d3203347f28157011e056415a9325271a176420c820b25d2107411a836b2c6905669ca932702b257cc01d8001019a023c2da80d32d32055c2428fe511f24e5400182ed264e00e4360827103b64c9415d837d25ea1764359826505aa203408490270776671c0c9842112ae58d4842851b0856112c8ef91b707d65fda225c555123e2474472894712ce59cc5de98e3237d10ae8ed91bb005e56ca1ddd7fd04325e6c2a08b4b23a245941d1c26d1df10e6e1ce839b00ed0e862fe8005271a2a02178c2291595042ec21810a80170bc400541578d6211ba02dc15700b5012624b8048871f00a42284239847224ca16ec02d05b90e1e0ab844a856700dc1594369899e294219ac42b06d105ce3a08172829f000c0a74083889a020a172c0050c8d) (ReplayFast.packedGroup 6 0x12a46c285870dee58943eb425d9a865eac1658d390a8260fc19c4247878600dc1238b6304364c8446c885f0aba00dc51b8227078608be69c822f2a7e663c03280a30b0e01c4125cebd1e39091ed1d82c4845f28dc9b18d3884370d1c0ad8cb4842b3af4bec4175a81e4f244158175268632120e5ccc90c1660d41dc83b3157504461548e3100b9015e1b08241004e0ad41ae801304be005c003882f06c20d9c360803701860e8412188f525924cac2ee82e70222085402b808d839602347cd4057853a005c12185dd05ce176c99592c911ea4e34009825f0046015c1238e850012083410d8f650c7e446a10dc28d06da4dec7a7420da1ba0a347be4057841a5bc4cc284eb00ad085612185db26564b2447a83a1271a0854179821b003a5d0438296f101d62d0c865827521a9086e47a92c905e64cac1238e8505fe404a088c01704861774173932b07424e34009825f0222085406082f3330a13ac10d801d1e5a2ffa10dc70517be2c2cc24863f211508568a9909705ea46fc8f583fd21de40cc7814111853a2bf45cf8111127618fc75f4007804e001c417836104860904002938f0026268c20f40079af60d849ca92c9004e001c002993a800f009c002882f046a268cc2f86d507f61ab48488559087651c400d8df7000d07c6c5a978083d32f3c5ff83531615072e04699308247038435083fe80af014c58f8b17165209d43398ca31d563fbc12e8b57071d014e1198b7702462e0c2c4803713d608a4c80801d130e153c496897700ae2e2ccf38e7d067e0d7459580531671015e5bb805714ca048c5c18589006e27ac1149901003a261c497885d12562554052886b0f721e6c37f87cb1f7a4eec2978397335e2cac5a28b6d06c20e1c26183b6824700dc4f5805714ca08a41168ebd16ee06dc0918b8b0b32205421581ed0b52028c5b28117125623f40e58b5132020074052854f0b824a7c3a280d908b62d142029902839700dc4f5805714ca08a475e822d02462e2c0db842b0b522d9408b893511b6627c5884123836e16ac0f8405796ee00dc4f589a9134e088402b8b7d03d200742a28123168a166c4c3892b269a4e2c1f581cb1655048e0f4801d16ee085459587050282015c5be8545006e27ac11081c510d6166c4c3970b024624b44958b51068a244c4aa8b390a2e67a426484cb17162e0c10d9080842b015c5be81e9003a1cbc5bb8545006e27ac11081c503c22e2c2d188110dfe261c2c99313125a2e0c3158919042a388c59c9a5532064c8c2dc849f08d610040188b6d16ba54ecb6d41e980ae2df45bb8543320207a45a8421b83821edc2c094e70fd616e422d846b29be2db20e5cb8b1cfa42cc5a84057806e27ac1108b770b36086c5c581cb165608bc02b801d10d6261c382970b125a2d444bb8829046a67a41ea8b39067e5af202bc03713d608845bb859b04362e2c11781cb1656156c39e824b046a015a125cb770b362d441ce93f4845f05bc5bb803713d615342a78b5d003a4dbc2038c9b104a1cf4c5f8b6d16a20c4420080e110461a6c72641cb84362e2c5bb822f0a9e00741b281ca845f086c5c58e7d16a207a45bb421b806e27ac0b08b10842b2ddc2cd99ef16a1080e75e83ec82c316840b041e9a8622c420decb6306a6350a0bdc54f1a5105ce0d4999882cb02ac5f440518d42207ca6f40319c3210fc01b8043058a01447108037084238647258193006a0dbc0a3819723024ba40218031257a308498581650d621ab46fb81731669059602184211c32392c01b81972302051c610930b079200d42a0806530ce1b54d11880f2db66a2caf787c519fa69f41a98d5a80a34d7c70c40439c9638642108037031a064c0bd9181351600c401a814706de57bc34a83d50fe64c2c0de805120060a4c21f82171eba010c7e44051884200c40bd9181006e38647259a8b031a4114af78695037a051c0c983d50fe64c2c3fa8035010a0144262990133ce0dbc0c1853b25d207a47e49925039e5a74927820302ca2dca101c3bd020e15dc1f441e988421da20ded9011f424834149876882f7392c0cb8e188063030c21080371c32392c125850d006203340c9853b14f20f141b784a7036a06dc9de82bf0bbe07a42814173842a26020b1c5f900be12f409a40e5ac4603920a5c55d03f61e4208dc035004e3c140b18791017e37249af85dd05da05cc2108037057e01f411a80a11c52008400c81bd0296416c1998363055a0dac198817b045e027c13e8fc105d6454c08d8047244645fc85c826909e505ee01b82bf1b92176405f8f05222a58d20a5c235004e00d40bd814b1e5e5fc20decf0524c506ce1448e1483633e24149916c82e7009c0b1807e82cb00d415f85df1b92176c0138231343a0e1456e8dd282c7058c2218037057e0a6c9af8f0508924bd4210802724ca063403e8e7d20b6059420e82a902e612149319197218e48dc90882692cca585c27141738a5e498ccf1919682cb00d4a9981bf059e16cc92f4163804e00d40a3935f010a014401b818d0326107415f80e707aa1fcc3fa930b042e0ac209ec3f702e60f7a09ac77d3522172a07cc55909d102a636987832809029601b82c5026a300c5fe80a500ee150c01b89ff3202303c397972d125a24a448c892101522fb407c85a9181204f42d68c10827b132c2a1859933bd03e6c808c0f1d7a))) (q (ReplayFast.packedGroup 6 0x81408b81dc80b700dc52082290336161c75e88150b8e24a4495892f118a24844aa885d00b6340c08b80a50b5203646b28dbd0f3633841cb81af29b61f3ca6e94ff08b60a44075953f0986354202dc037148208a40cd8587102a171c49a88db1d7a08b41e1813d1ad6016c2ae99a119120d34ac6413d806e2904114819b0b0e20542e3893511b604f20eed9c11a05075e0a18d02834b3af40f540d9840a35b440a819b0b0e00dc52080a32462122406c99b8833700dc52082291d7a066c6818117062e08140528ce11ada0e5c0d280a3246264042158d6b036e3594ab5858d125e077442e8c8902020d8403297be834b066c6818117040a35b440a8ebd062e33843ce8037148208a4116974f03de35940d2858d0ad6116c9c684ae833700dc52082291d7a08b441181d7017a083c6b2858b0b8e24d446d80371482514c670819b30d9083e75e822d2601075e75e822d040a075c9808d6483af35b401b8a41045255ac49a88db07962ff20cdc38917f9050e01b99c0827b64b4029407b827a035403d413d9cfa322411a80371482349405280d5015604f4c9c8ce10352050c6b5836702b632e416480a500a601b41a1889f26be04ec71984a11dad050e01b8a410aa60934182407b806e290410d82353272338401b8a4100f6354407081431ad606a41da8247044221eca3399bb02be163c42d885d1aca4d3449787ab03ae5cb4672813b0a8215240cd8583041e357a0a1c1a9076a39f401b8a4104421adc2038cb91abe02940b384de80f701ecc808d6a80f764e467082470e9a206c1178d650f561194235807b0afa357c60b8919099215240a1422f806e2904cb5892b269a53ac5fe41dd9ada1e7401b8a410452378418094a519721504199413d875a0e9c1178d6c81ab029473e8c89074e035405e8037148202ac2d38d651b9a4d34495887510ba06ac2c38d9b020204f42a080651ad60d9c10c40d58b0e029473e8c89074e00dc52080ab044203540ff810310ba6404497992f1ad5035601b8a41014a02ac11081dd1b3647fc43a8541103621746b5810106ce0352126c06d00a502b60528e7d19120e9c01b8a41015a167c7ca4117822e2ff2123c38b0722340c117ce7d1911081610281e12729081675e85ba827b206c01b8a4104525cb42e3996b0a82154c2c38aed1a4a03de75e80f680f735ac40d892d120600dc52087ab0b4e3394102845b08d611c46a880e12ad212d425b85410aa61524200869b1a4a357ca59816f285a04f43f9807b0c0e115403e820f81021382102cd6b103624b401b8a412ad25d2410285a72caa1eac6728d6b1206235401b8a410a82154c2a48d251abe11946a880e1041e100420885350972138434d8081214e5fcc681833f2641083e2d39749041e549c29e41db8b3a4aaa0aec8150b3a544a08bc0bd006e014c15f829b022e20a499e8d650b1600dc5208229336a0cfc05799011d7a0d746b58cb910365ee42e392ab1a4a24b449780652fb2246445d885d1abe54fc2a496952ace4b74991411782ba322401b8a41017a02bc6b6824907520a6445189310452045a0aece7d006e290405e80af1ada09240ae8f99072e338475e8dbc82bb0924c488d6b046200dc01c932703b600ec992800302b2121c06885dd1ba24fac0ae80950fe210f42d7421b81562ff20decebd27b9044e75e811280833af402041339df242847a591b2824f07d422740b58da60b8a03cc07905be02d4098412384220814093813301cd02f65b180bd1a26048c0008a3700da06f467b82b501d6224c42e892f10b24d5411480df1596350c222815b1a7a32d42a3824d2ad21f9c4ae412384360cfc0de8cf7017a344c5b18d410c7a00dc51b82bf00da08a40918d392a8a1004a8582278a8201fa10dc1bd19ee02f46898b63006e28dc10d835d06ce32d4bdc8d4284372d8c05e8d13006e28dc036821b1a8218f48c98f051dd1086e5b180bd1a2600dc51b806d037a33dc15a80eb01be08a45658d43088a056c11341bd837a02f4689821b2a2a350a10dc1bd07860aec01b82c50d662d8c05e8d13146e01b45f594611046360cd0594c50a8e036408383031a7906f65b1821b0379089e69e826f196902f605e8cf7044e64046a14227806e28dc11480bd19ee2d8c3a6822f0ab234f41238e7d18da0d4411391892d29089e05e8cf7048e0ad41134247845e15043a680bd19ee00dc51b8d45048e001c5f5816133aa041a123cd45006e28dc1148d41231210d4497956317d508be3a680bd19ee00dc51b822f1a8a091c15a8d4123122fac236816128ea041c2c38ebd062e0bdc1998cd918da0c0465a4247817a33dc11a8a75105e001c1ea422f96c602f467b8e7d18da0d443a68037146e08a45f58227056a35048c496951a7a620c69c946d191651ac03285870146092c59b42279cfa00dc15f8007089502f61138247037a0f0ccc78d830b0e2bcc69f854106723af4116816f32165d3c05e819c844f00dc1e182c504ba32d41238d43006e28dc11381bd2c3e236442f88d512ee0f0c12f822f078609d419c9883057509d63589a252eb5097e1238d43006e28dc11381bd2c3e2364498827484bb091c6a18037146e089c0de961f11b224c45b1825d1a82097c13ac5412e59097e6a18037146e089cb0f88d910be0f0c11788271a8628dc113961f11aa25dcc1f83391a7a) (q (ReplayFast.packedGroup 6 0x45ba067c0c31f4245cc0678007087e523c9bf920d1e12082c8d9830b206e09b414281cf227243d41b6828d160266c403b40cfa422030c90780cf01ae0aeccea80770a7e46cc81b87c522b2034a067c0c3019e4ce4255920f22e63e84000829121ea0a8c1058f050a72308464f82b50391033e06780d7a3660ad4907921122e6030c7d082930f8a0ae406992c722b23c14009903701ce29cc0ab861d04ca0cbc0de40d39842327c0988eeb1825033e907921101863e84cad82bb21ea67541488077019e46cc29f8271206e0c7c89c40cf81863e8427c91b3241e48440618fa10002055c3e290371406456409840c785f60be4908937f206d012e28a810e804b0cfc004910f24c2416493285290476022401290c5150a1c248a84025951e238441c88df256e14541eb802504d6012c6ae851d1c1e64dc41980df01f902ee0138f2905263be203dd497120a516203ad2cb1e0a0014c80821f0bfa4c9c8ac92c701ce647c3f7982f0caa005c30c807500f60afc11b94bb2fa21fc4209407ba4d60ac4175820933a2320203ac5fd3202195430c86050cb63c140028219258e008c00a830f305e4e34c8f9159264e087ca2082870512025c6de96411cfe02d403a85b903a901d685d829b08426404c8f92df00f6017c12a8889109601d205acef91d523ca40ab8e92813338f481393df2366474c3108e2b1df243a47c780fb034d022e811909722a60bfc8044083854e0de203dc2190bfa0c3caa292c7002a001c965915901ce4e3499382b126a60a24711837910524b7c5bd805f04ce3ca477c8f2b1d523a4ca658f2280bf42847ae90c51fda42f4a6590c680b35e8c06b404f8d0e1674a3a4007800a001c323404790361d8477e85c68053013c5c38144800f00dc003877d0bf20164023805f088201ecadf809724d200a425385ad0b4e16d4cc5402980b2011c02f8007006e1df42fc807b2b7e110404b926901261b9c33a93db02f21864014407b80be110402c8047000e01ec0b184a70962025ca08407b80be192403d85e5016901ee02f864900b2011c0418037000e1df42fc817926864f6c9a984a704e61c8419585ad050a4fcc045826280bf020c2fc877d00b22a04a4a8007008e62bc32d86172c0e12fc02f87231952119c253405f8c2e18643ca825280b3111c0c8404780f6110401b80070efa17e402381630b9604d430c84a70962025402f4047800e46843be86d1025e1b4c247807b000e00dc32480b531da1ea433b847501060264105805906560dc41c08e25306e02ec2ac84911cfa1cb41768421090a150437b862b0b0e128c0239a8903b251e2023c0c7086207a48e59027204a047402340c7819e3d049fa822b018d033e1158bc4817740c40a881c281331df436886d3091e192405a832b06e204bc041818f0117065441a838080f7001c3be82d10bda129c25880950106001c3be85f90cb639bc5408057022e0aea02fc0292ff20d52014d769323e0afc1629545214e120a003c0070efa552c0148007292a185c3be98af0bc612fc75e81f500be4d0400394950c3232a43be9a912e0a139ca9a405fa92a185c3be98af0bc612fc65485f91a2a03bc079947b02a666aa014c007292a1df4d4880070efa017c32d8007292a185c30c86d305b615ec0148007292a185c3be98af0bc612fc30c8ca92a6a01ec067998a80bf001ca4a85e30efa62bc65485f90cb6333416d80988053001ca4a861d01b1001e22080bb011600a400385b90b621f4c3ea856d0d6a0d6c30381810d62017a003c0bb000e1df4b0c9a91016a058a003c4410176022caa282bb336a001c0b1408b811600a60148447264e4ce2045c0bb03361a646cc808b0176058c01b8029089a111c3be80d3200601dc9bf88f5077e585422f98530a7e0ad43b981e8811702ec0b186490efa16ac045419b8ada655c00f847c80eb42ec03a40bb817604d432480bb0efa022a05dc0bb2ff2285a05dc029088e1df42fc80bb1052172cbb489810c3203a4853809508b902ee01b80290882111c3be991f13020b0caa2934101d1022eb0c80b4805300a4993937f03aa058c47a824e8053022c014833f0efa11342238421264e4dfc0ea81630d821b44369820b0c92181c246812f0546197c3dc830b200617344a589511182239c05d91b3227243d4a0c8fa0817717d4d0184e31d51022e014833f089a4c9c9bf9615349a041a014c44d088e10840cd88f51dd202ec8c3916522e600a42fa83ef11d2215c993937f1f06406c04582932df5066e00291948177111c8b980290d32438421085f5124e238c05d93271f0502ee05d91648323540420b801708ed04f6a6380e500364a3a08bc3dd315e209c2fc80b5053e32a42b782db094e551473640d983a20fe410540d592c248ea03dc3f9031e4ce40ea405b80f6016a056c3a7014901ee03d81d680b7016c5768037148235b40b08bfc80f7016c576803700f6035405e80d30159016e0eb813d1ada205401b8a410452016c6b598911912066c08b803d0b0e056c2d48ce10b8e32e46b28929118a214a02dc13d1ada205402d8d25006e29042a99569125224ac4628955027a35b475e819b022e161c05285a901b235946de879b19c24eec1cb931b19121f341638190827b016c692803700f235ac2a9813d1a06081408b413d9ad6360c1a781e11911016e01b805b1ada) (ReplayFast.packedGroup 6 0x340168099009210841f788e3129a238441c88df11822ae461082b5053600043608e790152072425884ab0b0e00ac888874320fd00ae9af8035054a4ef404f81c718ca0f2414980ab275a2aac01540a9a32e4bfc8b24049a71a002c3599a2315720ad400086c10152033c0e59195038a012487082a308f2082c2ed803525d214ec3a540a9a71a002c07d829b00021b0421980310d5e29cc79482a32e4e45f473c409980524e3400586b334462ae415a80010d8200349309925015202e48c980cf00621abc7938a730546443414882dd00da026205cd2c911ea415c93192e511c6253405c40a9a4c24e34005802d2992203c55c82b505361b0421085f311be230447592b71cf2443415182a501520324072800314d6081c1ec40e58a82430c2108c210002082c8c998090886060c919833b2d765b6c1e440c9801610842f988e3129a07ec93180b9a5fe4742054c2a321864e3455c829b003a599491980a908b207ec013875c81530a8c210938d001603ec3599a23056a15042218a73067e000c4f38b21026500a63158028813308642a0822318ca05b40de842e810f0304795402b805602ac20d8a5a805753ec4f14029800e17f47828029005600140c48fbf04162a0404380e50c3a05d45988309205e04f43d793390b5e0752043c20b15024f2441599a680973ffc888804b21d100ae00280291e0a117a014cf050bfa001c15a938d000a0b9496580b908f20a8ca14861d015200a4220900301ce375c04c82d51c4a0422014c0050bfa4e3423c861d2852056c32c4023a5e61362006c00d006e0512006c029001a052c1f3802329e200ac00e80870f224b340178e93031a3d22015c0231f9a00ac006802929e23e0c7e4814b019209a47ae8fcb285600dc0a68f490e221f147c7414d863e29f40c387f318425fc4162408780463f34015800d005253c47c18fc902960074298879129d2021c28a850f1e923f1c1d28494805700a47c182ed05fa371c7a440238052052c0068fc90be24dfca478dcb03f610fc7a482ed002e008c74980c930363f0caf8802b0a363ec42d295a4828b00340a583e708425c6c090c6af0061021e0a583e71f86676c27f814c8053000c0068fc902960f9c964948f004e090c1208f491f9a3a4cb8d85dd002e054c384831905ce3de2006c0051e0a3a4c014845100520a8c7b580071f9a021c7e1814b22b23d2428a861d005e3e0c2fe829b055609141728013015256741bd8fb10bd2109c32f99f708c2237c00688c101b3400c13b402981b23d748ac8f491f0617f40a58121063205140aa8e9300523ec430d8493088267ac32c41558bfa1134739414582425b5c0a58f8322b23d247ae81571ef20bf42fb802f1f8a05543ad8e932052520c7e1817105b24f4a090c14b1f0645647a48f5d02ae3de417e85fd028a3a4c01a87b51f623e3c09086d91f86377c0b18fc50eb6108c38887c51f95058e01b814b1f063d740ab8f79089a064c1b783770cd504867d8803705fa052c28a85f7005e04847e2844d03263f2c1b787c534d22e3c7e3896512da08e4473866525ca3ee424282b68243108c090414582963e0c8ac8f4902ae3de42fe826702aa021c7e28fc3028a3ec430d844107c9051628a85f7084e205c0a2415785fa5bb2043cf8322b23d2417e814b0bee4554c0d874d0842021a014c267084e00a2043c0873379054e0a58515151e147446f8f5d115a2a147018f7882a3260425880bc829b4dfc7a4414ba71a3e8209bc79d09ad033e6588cf3067e04dc06780c32005033e0b68001050a4c2c0d08747184262bc067828925d2082a09bd879160904d6b6d8d1c826301942a08304819303247e4412f942a57a4052412d801e04b43258fbe825b052c7df4127972e157c8c7411d8a2a13f48284117822e425c45b808a822f15cc813410fa0ca04b4cbc410d9ae6145491c40fd8a2a14c207dc3e7034617d42f8800724c103ce7d7890081df0a4c10640df8c7218f400e40d9800e3f3206bc2ed2d89034e18a8724819f17ec32c40bb81763a4a064cf8304da3a4a063c3d1079e0de4152835703f100e6886826d1d990086c0498071d7609a4793400b81a645cc0058fa1264e4834010903700720434784826d26fe3bac8d980cf272a007490790771a1a14bc064842e8043002c7d09327241a00ec0699173019e04ec0638f0926be043421f80e7058a3bacc80801d04d242bca158055065e0b5c01082350761031e069917300163e84993920d04da019409d803b043209146e593950bba484477580e7234a007490381370799002e90791b30526034c8b980c701ae036481b915901720c7c9bf920d1dd617ac89c92110db61f1438589651182002ca0c90af050a43d206cc0d322e646cc063829301ae028c09d8157024e0364784843f2422039c0a694cb23f6659490340d98276034c0329a4c81af034c8b992cb26be2bf4906826d1e11034e00192c9241e23d49ca8241048640dc9088fa1002a005c2ed85dd01a646cc093814d2996055c8fd92071c7639c2069c003272a3e84069920e819f030c7d0920f019e034e14991b2819f033c47a9211004e3c249649037000a483406990af04d6000c57e82ff2365034e0678003048617641208013259240dc47a9211004e3c24002920d241e0cfc0618fa10546590c15090f522720ad414882f32bae)))) (q (q (ReplayFast.packedGroup 6 0x9418342ad804a0aba10fc025043d0a86012852e84930094124429f804a3d6a14cc0250ed10a360128d76851700946a54289804a2a72143c02518790576012815c850b00946264283804a2ad2140c02518fd04ce012813281db0094076427f804a323a067c025019d032601280c884fb009464e4277804a2bda13ac02515e909ce0128c7284e30094674426f804a3252136d64110520d741f1426783e21804133830b2829099e9d38726812f025cb51426386e2008c0f898a484bf187496385fd002a0a0a12ec33704b9041606e8104819b086c066425d801602fc774425785da371a04ec09d0019095634e954084a718ec127d6852e221fb41f0424d9d7a01bc0cf40f181e2376a119c5490e5e62f410081e683e303544a0823303e2095a119d90101aa52143d487a7124a08ca0f8c3dd3445035606a8256839712c40e581c903e10356389871926860354d114137873204da123c5f724a9076e40a81da82176414085423980020e8211bcebd349908be0128a7484571bdc179405780ae5ba2111cebd2bed0886414933c83cb079418841299d7a10e208cc26b023102ce059812884373af4629420d9ae648e417f97fc84170b24190408ba196022c8e884331df100be017802d20b214b47e541e783ce66ea104d41331110816646805b15324ddc0d141fb908e0fcc05e4135aaba2cb47eb40c5818a041c5f780ab026907e62398b9683df163463a41eb932a07fccdc40b981722d8201cc82d007107a62219544805300a4005412f801e116201bc037025d078601b8ee480f300dc03c40c5806e0312094c0370251077601b886283b300dc2044071806e01c20ebc03708f5075601b955483a300dc50e41cf806e28fa0e5c0370b69072601b9698838f00dcc7241bd806e3f92068c03701a1033601b80cc834f00dc4cc41a3806e283a0d0c0371411066e01b8a18832b00dc5054191806e281a0c5c0371421062601b89de830f00dc4fd4181806e280a0bcc03713e105d601b8a0082c700dc4f9415d806e28920abc037144d055601b89f482a700dc514414f806e28d20a6c03713ed052e01b89d4828f00dc4f44145806e29120a1c037148504f601b8a22826b00dc51d4133806e2852093c03713f9048601b8a0c823b00dc4e5410d806e27ba084c037144103ee01b8a4e81db00dc4eb40e5806e273206cc03713b1033e01b8a4a819300dc52640c3806e291a042c0371425010e1d191d08073001c3c940338d1602f2000c035048200940198035010a011400080370d5e3c142a080c3028e08cc73e80390a2602fc02180990d7e033c06c97890191036604c803700ca18ec09a8a32819f00dc35795828193002c9199057218603ec27186152d8d00e678280370d5e08cc73e8033017e010c15740338002064c01b803506de14ec78281970186051cc4680251b9653a401c899c80034d7c01b800300fe0b140018f0500fe00dc06486af00023084067803281933c140018037257a0b12061c18d031601fc05dc037004a0b1205cc03713ca29740b08b04816f129caec84b0815b02bc0ae40a98c163324a7d40998132640405440998152016c69980ad15a2153c04c80b718ce39f469a86ff1b82335471180b8816f34cc04c835100a5026604c80b733ce34d205bcd3300b61bfc0568ad10a9e0894728973d1b825b3c3968c6719aa3a8c65740ad9a66026402d80371d7a08b451897eb0452153c05b80bb336a02b469a96cf195d02ee6c18cf0816f34cc05b80b9995e0d2c02940b781323af411697eb015b02641168ebd02da06740a3916a813302641b080a9828633c204cc09915a2319c19f805b006e28c4114823332020d746998caf0e0a153cb6787311a6a1d8c414897b267a24c499d8d2e8133319c0568c6700b605049649026810f3af49f6406b806e276a025d58b1251012675e814e8073085c0734033a966049a015c033051500a608e997a804b030c0124001817e00042108120804b009434a802b05750096014802b001a000c007803911ea4cac01392c904860094794403991ea4b24006800f0016125c0168029000600ac360932b004e400c02586671efe04343c0402b8d82003414d82b50d6600a4c2f9a23271a002c01680990056000c01392c911ea090c01c849700922a14151837f2006012c0768e3d1efd01260068029271a002c14d80990056009c96488f50006090c01c849715721accd1186c100920e3c05d80868093125c75d90c7016e238c4a692ff214100e600580fb0d823ca4219802500d60a8c862402b80524e3400586b334462ae415a800d0056125cc2980392eea4e6c300937f2b7e1decb0c9983197500e6014938d0056614c006800b092e026455c8001003a031413488090a9600d4a158055055214ca015c09900524e3400580fb001a00b43599a231572617c15a829b0d82012421083ef11be238c460894d00560a8c0548e7921c200e488892ff21d100e69cd843f06fe43a401c8414815300a401582a3271a002c07d800d005a0264024842107de238441c88df11821accd118ab930be0ad48ca80a92eea4e6c21f837f23a6202420a40a9801a0a8c887808901324e3400580fb05361b0432085cf01b100ae014938d001603ec006802d0132012421083ef11c220e423c8601005649948ca8743218900ae014938d041611e4300800b01f6) (q (ReplayFast.packedGroup 6 0x8a4a2c8575270a1a8454394b1152d02fe0598aa10d1208a454d956b28fe24bc311895b14aa02de7aa81de8167207c0559377016e02cc64c81ab0b1e265405d8de70ac604ec60c8065165e00e401899173202620caa28c41053a324c200834b078d02ce05b93770156207c23580b318a2539ca5799050b0e4c54a4d856303d6188c032813b322d02ce9bb83950166526a05bd3770156207c64180e1337202ce2cd8c8c81530a74050c54f0345027e0008218808315fc02084ae810f021c64181ef18f9021e350809f12be021c6ee8c98813f207c114893109ee171a043c0e10d42207c11488c712be377436586cd137e270462886850cfa0ed40d787a329ba4c6c49f82910dba182404380f110f6175c3a8851f063a1cda040c33f33cd01f600c8ee880ab245449099de809352c411740018032000201ac485109e3e12015c63f0059009e31d8578803310fc02a8f05004e00bc0248019109e04d4038808103ad00660248027005e015478280bb045e00d412285dd26be05643c880bf00ca01f471482351cfa0064050881b0056517c1b1836b0662016c04f8689028a2bc468080ab0111027e0c38ced2db62fca02ac055005e009c7828791003a020605d822f1e0a009c05f802f00ca01f400c802b04ba043c1348ff680574d7c0138235014238a401a817d04c200ac7974049805e01249af4055805e009c782879100ca2ffc05d935f0092050c02d8aef03ba05842b18d6f0b0e68bc08f402f805e08bc22195451b92176c2248081013e12ac02a935f006a12c42ee8183087e06342ae8197089a156403e81932bbe6a346d0944f083a405c152817120062dec5ff834b1761015601a805505526a3420e409f806a060c9af843f017608bc04f805528560aa40c98e23083a05241d881bf0246070a04fd35f05da00bc05d843f0236060c2248081031a065c242844d03260ec480b811500164f8482b901b04d23fb2017c09f0102112405980bb1b924d7c2ed802f2f02072c2588095046214b49808482805f0bb405d843f023611240058197010211342a080650842063405480b724c2416401780fc816f161c05d805300ca1a2405b8e7d021902de029881f0ac6028c05596db14c265a45b840a980a6385c0a380a916d502ce029854100ca2c2439c80a981c2082204fc1e9045d02060cb80bb33ce1124288844d031a1574040807d0326027c2dc964b03d9027e00687291302031457981d7020e496c92e863b0166029200fc0bb1052088400f83c107ea2504214845d081a005404a8112803f02ec11099b50462007c9c393e50f4e027c054899b01963af405b8abf28ad02a60f899690b760c4ca94409faa4e4f9411088290462541c19a81f2813b464432290c0810f021c13e408980b63554a618144810f066ca618c8280b3000ca8f403d80621a2404c40338066016a01cc4ed033500c60188039015233d201cd90100b100c60a78229013200c42a09711125a22ec02c855b1a5a00f466b80393122056c6358cb3276a0d0c5b0403980b200c401e8541071a3962018c059029e026401c808700ca00c4d2e9421184a038468f8089007a05da044c14f010e019404c80310ac6059456a40318c1602242c3808700b200c4101812b025a05a40b598b501d23462044c08700ca00e465980590132207c0a7833f06ce0d943058cf518d600f499094a319ae31141054087810e0224126860a8113021c2c3824b0c15021e02c8087067e0d9cb144087829e08a404c9381125e2174495934d08ae067c56a813b262e2fa201cc0590e7e05b41af8031007233d430594fb057a3a8c5e5403986be1cfc01c8e5e80b334dc043817b00b1021e69b8cb3011234dc0a7809904522d8431d817b049d01660a780991a6e08a402c8213049d01660a78d372e5a24d446d8b6106a264b46358cf517d2021c02c8ad500023892043c587029e0d843058ebd03ea021c03f80a3026101660a780ab00b234c40e28099103e52b4a4d99b9125a202c9cb83a7040222ecc828c6b058e388c65999011a6e393c044c34b16c101660e28099103e053c2c7996b125624bc9a6885d17d202aca4d93170ac64e5c1d3813b00ca31acc80823506c25faa018c22d1d7a0672016c0df00a5007e00f8e7d0175008ecf380ba803f001c00f80d525e6169c3ea802d0062008c25d96931c6d00c611787d5003e169c016849f25b21f4c06a92f308b216dc01886bd06e267a40f240318906006c20f402da5b2007c24f80310b5a128c3e987d508a6035497986010e4e07dc37486e72a6a119c0fc82671eda47345dd807707222e7a00fc7d5040a4cf44278007040a035404492f30faa4cf42b687d30f72007c23f8d7b04c64b6402c8fe10062027200fc01f013e58dc0e996a12006003403b802d2c2902263ea8205267a213c38b871f0faa081499e856d0ac21f4c06a87b9062a022415a9002811335ec005800d0616000c176802d20b258549289151232a13fc6db8aef0696298a016cd7b001600b424b85f5017a001c1d791090cce6444044982d12961084460800104f20c9c1b697fc856b4d441fd93da840b08142d887d50006374405d420581aa4bcc6ea9333044616c2012c025040902660128098806f009401b4075804a01d202cc02500b1016e012805a80a70094029411b804a046a052c025014902ce01280b2855f) (ReplayFast.packedGroup 6 0x4c9401d93950bb2388c02381c90582071c0de82650706023c3fe82b1045d011e9ca806f1c464c942ec803b000208c40da8dd100ba1fd41178aa3043501061b0801080732a34c938276806f1cbc2a299e0804b0eac8e8401f8e5e1514bb24011803e00445d0401f8176004457e81790452007cc80829d0a9e18ec3af802501020302019c0670209009600f801102f2094c57e40238e620d2c31d993e803f0294008c0bb045e077c0088133003e09cc05780530452206c011828902c2167c13e85c733724aaccf3892d1256080419f835d11764d3414394910e620c8c1428139008d008e40d874d026608a475e8023125a24bc45d897710ba0404081806500da0804c8b8099050e0854398834b06460a7c3b34023903608a42e3972d0b0e15041be401f8022014c0998229003e0a04070802332020a7440d82f101321564012892f10ba4d8ca9f8065042a00da012c011026608a42e3858701ee0a240b0996b04fa68bc13740238022640413f8133053a0a7cb968929125e248442e953f014600dc75e82230b7636f40db805b04fa0a142c8826e803f077c00881330e9a007cc419545296209fc14f840104de1cbcb96892d12321484265805a803f004402981330132624c21b4011804a07c414e8041003e00cc2a08069060a010401985410022009400f806903ce03740f8829d0072008c3458685318e0152034c1f1053a01a401cc2290c7600e202ac01f00820154034c0ab14a9015600695f3001500ce0208023004a07c414e80110d161a14019992700aa0c140f3806501ba4e7c03498c7001501a6114863b04320cfc127405581460a4c7b68001273e4b2c1518ef9236e474474b90a28067007c020802503e20a742a7823d004a07c43ff802500aa00ccc41822e80ab07c4042829c806700940f8829d0a9e010463c946b0c7602b200fc0410452008c01281f1053a0044345822d045e01a462f801f18e201542a08559311231bc019892d099636ec39789192e46311c2928c392a5654dc0af82e1054a16f202ac0110d1601a4012802318be007c638804103e203dc094858702de05b4a2c803318de470c3728c3880830094008868b0242010402a811c808300940f8829d014207c414e881f22ce24b44bb80bb33ce0d740c4833f032218ecb484023804a07c414e804100f604741128023037501ee008868b00820484034c02500ab0f042d68ebd272607d2020c02503e20a742a98639045200e61278023867e008a012c01100aa066cbc2802500820abc75e822d00d200e42a68c8c8073066cc44892f10ba00e40804069af0a066c0518293052207d4a2485870b523144a2c83751931010602a819b00225e140128229103e32340349459125e4e1442e8c19045a3af40548c8300f654fccd7845b01460104a2480868153620caa294b11926100464c85430996148a034c05503360044bc280250b0e02ca008c0110b0e02a403480b3885606dc27b40ad83e2578a054c0110b0e14aa042c54f332101a602a819b004a426a008c05500d251d4008808503e200c431e8b2e810b0044034828b28e900460349459125e256caa086a10d361fac3f68229103e4e140088055010a02a40f8829d1eaa2c940349459125e256c02a80110452207c9c295410fda1fac34d86a1010a02a40f8829d1eaa2c9c0348229103e51649c2808528ea497492b822f005e3ca4aa284c30876128c005800d20063a5c70990c48153207c60c8c8318ee52c4c41954501ea3264649840125c262f422d81fd0ad5021603495410d421a6c114881f28b24e1400880550a82021414e81f11832320c63b802501ea4b8492e84a3034902160349459125e256c3a68f552bc501a602a819b03e20a74050805500d1004602a8011033607c414e80a100aa0044034c19b03e20a74b87863b0311007e00f97048023207c11494592a8251d405792ab125a24a44958935270a1fb43f586a10d3e1a74cdc88c51242227447e81ff0402036c06e8069093612741ed84330be202b4054856908d241bc47d92b5010a21f416681ad00221b82054c3db015211a483792ad256a237c43e84d507e102b611d82968153073446f83f109a613449d540118be210cc1ed80a9010a0a5c11d836d002202b423488f7255a258c46f8247151e0492056c569039a259412340a991f625bc23482470ad1021644d827b052d015640f868900aa021411480bb0152516463a954128ea03cc495892f270a0e5c34f869d0bde227447e895b016602bc0ed80ad253e127406d806907b610cc14b823b04f6226444a88e712721bf41f840b3816e2c92054c7b92aa1021605d8055024202142a09543023a0df4c80829d03aa154c05481e3034a0652054c22305661012042c6892e8624bc4ad80bb016e062202ac6892a861ee405991d3072e02ec05f811d034206d40549257005e031414e8ebd019610ac2ac99172c4e16a40e8818b034624a404284cb00a902a6c8080a88167550c3dc80b3023a065406580d50a9a068a06ac6892e1e18e40ef80ba8197161c10781ce818b640405d40bfb2021a248e980bf053a18ec39292652e6e2ca205fc68928ea4984003905e8167009434491d301760e5c75e99010166161c2c6842b062e06dc62540b3853a08a407994752e6e096a020c5a9036e01040fa402581662a8405f80c50b320092062caa1103e))) (q (ReplayFast.packedGroup 6 0x2748d14017805a011c005800d06c200bc11a83d50fe23a2400d80f916f500362ae802d0ab2003441496410f5a67a4285833c801b4e7c003800b005a011c2ac8021005e5b1401480171dd212c402a829b0019005e010802d008e4e7c2ac800b2d8a00a49e283d106ba090c12085d90bb6177400b838105ce00d4085975e80534e7c57985b934aa13940fd818f077601c2005c02d067e679c11a80470ab20084009802f07aa00f40059a55059e00a40bf967b0072674c12884ef007e08440dc8063087612c44c08f31017900e60148013046a0f543f9930b0d4900a6016855934aa08d41ea87f1005e006c9f880f9070600b40238029087635ec04b84ac805313ec0a8400b807a00b419f99e7008e15640108013005e10842dc85b3061a015424281c1320a640c152903101f2127c0038039016a00a4005957900bd00f619f803d0aba679c069403d846a0f543f8802d0aba679c392802f1cd100e601e8042806b59c4c8299030106656a016c0391cfa523c2ac803900b2157401a802d00c100d673e80110042063c4a0805d04da01bc965984700ae0234115803503ba011431d839e80c300e473e8dc7007239f49cf9847259608d44148013005e38cc0cc816b045e0ac43fe841e80b300e402c855900b6017673e80111052679c4a09985031e09b4248938d022d016673e948e805b00b41174039804215042ae828d00b200e413b80c900b609c4055839502e500e601785590aba016414684210a8200e402e81a701f6030c0a9814520f61cbc1ca81a9125a6664b79941f123225dc05380b1002204ec09f93ef322e057c08485271df2008c039405d8a82649c05581e703fe0384030802d01d6017460e40618112337402ec395333100e6010854100d62be401c8229005a29a44508ae680b300842a080590d1201740308ab3029651f411480eb29f200b457240618d1216640308229295203cc37f8ab680c3166407280d90f3a0e5c37f93b080bb1a241d6822526ee179c567813d0dfe055a02cc05b00b21ecc495895502c2033c09b815c80b30a0c13a80ed0f3a0e5c7de4039807201aa02ac5b3061a656cc81403d8026566c6d5403b836246b2010c005004200ec0178361046d00ee01080110462523c1218dc70bb6177400a902b043a118c02a808c804300841174005800a08ba016c013310d008601d8013005a07643fe87f50392001401084c32be64c9c000841e805b01bc000801301764e540348dd10fea2f32010c06f0076000404a80cc801b004c0059195212a01d48c9400581760034002874d047200ac010803d005a015e8e8800300de23d496480111ede479a01ec005001a0084000874d047201bc9c6806080430014006802b0e9a08e48e8803d000a0034015874d04724984147910c801b02ec006802133ce00143a682ac804302ec001806f11ea4b241208011200645dc00b82a70652031a006c0050e9a08e404c863b00424744930829300de0032010c0050e9a008201ec07f005b00f419f802d0176679c02e402d807a0cfc00082a5000a019c19f874d005a01640158013017608d41ea87f32616679c11b938d1b66100403c829300ad01e602980bb046a004c7ef8f610d1229a40868b3d044a0c6c1198f7b1702085c1b540598026016414980671d0500ae3a6802a805b4744021802c80cf00ec04980cc807b02ec00082a500ce0f641b0818f0136081c00880bb271a523c205808b007a00c41d48f5280cf02ec00099e700f24e3402e806900cd01e605d99e700024e3402e939500cf3cdc0334069854e4c940498047181a01a203ac1191ab901a600985db047e06ca033c0012ff9018674d97ad05260ba4c22405781c63ca200dc2ef00350016062800100ae0024002938d2592000c47a820d0021015e00e80218472004c0008020802b011c6de400980ae02ea002c015000a01e405d9891006200441d4822f053600f40098001271a4e54965805d0012474477c90a91d2e3e62002c01503e2000405c8031007a02ec002800700b9001600980050006018200ac013000208e400a803d00620174001801d00c300441d49a80802b08e4000801301760074010806f000623d48018241002a102a02ec001007a016405d80b91a1e0ab202cc0131d823c6202ac22b006a03bc022d1330522435201ac22b1ee60bfc79f40138546400c05d8235264a176411780bb007614b49c68013006a04440f181bc806b129c068884f0122668a009c013271a02ec11782ab055200d404a84a30a5a00ec99281e100aa176c118806101fd00d67099002800f001c03a401b81ce0042009c01b11ea00d405d801b291e18046e5830b002639f4d4896193306099201ac0bb074a006c9bf8058803708bc155801b05ca097c10f401b80f6090400180bb278e02ec03d8241000601a47099a89011a09142ed85d900ce4e3497a822f05521fcc1e9801b04b213c4a72401b817620a41d283d300d24e340008e13253a099402e8db3008a006c6ea84812ce200d40838cdb00863be4c639024806b00d47ec875919d501ee11782a9017600047098013002a00fc03d83d30102547c13280e70bc249b427a4081b22e02ea03dc03f017601660009917046a01641ea407180e209247ed4069812a00ec0684067800208dc05d8231045e0aac03783d100b20cb4964833503d9015664881e0808f) (q (ReplayFast.packedGroup 5 0x2f9c00183511b26009a000c0bb00820004002800d013d000605d8007013e02ec00a8541014a4e340628021001e1ce40c08175029a18ec000855902c6049c1a58c3b00fa46a414a917b009a1a0c4c9400f804215040528229311224b4494891912ee2484000800f005a15640088c130027008c5db4011814a6224497895b125a25dc48c8011009e004c00b80230ebe1bfc5d84017976a30145f78bf72e4601246054011814a6224497895b002e08a442e8033125a22ec48c881f0c7618bc01f89b3176a30142cc81672e464c8c39a8323099a5b6ca96867904a9003e052881f0a8200ec58a801d0ab22c2c01a8b0d0dfe166401b801f0ea603cc58786c30542012401e802b1602116c0084001817608d4000800f322e1fccbf8400f8002645c007802480730bb401c403185da1412008c73b002100a61768cd0804b604c00840159cfa0042007c3090021000e05d8367004202ec007800300de009400a81f1000a0bb475e835d1b7a565ca47829905a50056012800f000a02ec00182ed0029009605d802503e2003c00283d100060bb41ae948f1b8e0a64014402581760d9c00780310006001403b8299004900561ae8367002a0612007c001001d00fe98f80a4801f23d401f800f00060bb40978dc7017601bc2df81b7205636f400682ed1b8e0f3c2ae835d00961284021404b842a00745878b01161a245c585400f91ea0cfc001812f001a15642ae8045001e0bb46e3803f008603e4796804780b601dc5ff8bf9044a3b42022c01d161601dc5868705044a5a3a021c2d30086425c8a982ff2bea09ac75040439df209ac7f490aa807f02ec00182ed06ba547a001c003002100f602585c8807700840028b04802b3af400a40399b8e406a016c031013200145f38299029a00b45ef402b814a1ce40288b088043008405d402980220b4c4a0964107c500862108005004200a401580a500ee08940dd402b867e000410c802100720d44008803b00020cfc210855f00560c24977403b80720004c8b802b80420d2c0158421047200141b981628073108419f802100fe679c2a0802b0842001401ac0530e722c54585802d8dfe1d7a014c021017600a4210802b0472000479340299d7a00542108005014a0194c8b802900da05540b197450022000c20740299d7a108400280a50e7208a40dd833f081d00860108421000a1d92010c22f084200140528421000a00a400e800502ea207c0108dbf080255145fb4029845205d2010c06d2aa5005e31a86830d91004e35092be801b02ec005c00b046a00b40238021002600bc2108007001a39f41b083d50fe23a2401d8017063e64142d982cf2246) (ReplayFast.packedGroup 3 0x280032c120002002c0bb000e0014005809e800b0014003c001001a027c05d80090e7202940008007030266d403b80c502ea0d4431d8991030d0026000800d0012004405d80c50012003c05280010a82095c0178559322e00a401c9889125a25dc00999b500ee01140a080468027029460980131629004600c8218801302ec052800100120314010803b05322f9c1148351044e093a004c0090005003e000800f001a027a007c001000e0036b048002800f02ec003802f0002095c3dc823501ae066462b801b0bba00c2003c0c5014a0004010803b0472)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38915 : (runProg 6 (evenMask 217) (s38915,get4 s38915 0) p38915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h82 h84 h86 h88 h94 h104 h106 h118
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3256 127),Z7079,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4797 u86 86),Z7745,(R u15 Z735 15)⟩,⟨Z1765,(R (R Z5402 u86 86) u106 106),Z1765,Z1765⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6412,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3467,Z7303,(R u76 Z182 76)⟩,⟨Z1065,(R Z5085 u86 86),(R Z7851 u118 118),Z1065⟩,⟨Z1922,Z5564,Z1922,Z1922⟩,⟨Z2763,Z6713,Z2763,Z2763⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3682,Z7452,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1310 u18 18),(R (R Z5196 u84 84) u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2146,(R Z5733 u106 106),Z2146,Z2146⟩,⟨Z2978,(R (R Z6837 u94 94) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z599 76),Z3868,(R (R Z7653 u40 40) u104 104),(R u76 Z599 76)⟩,⟨(R Z1496 u94 94),(R Z5302 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2344,Z5966,Z2344,Z2344⟩,⟨Z3113,Z6973,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u63 Z3273 63),Z7117,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z760 15),Z4837,(R Z7761 u118 118),(R u15 Z760 15)⟩,⟨Z1818,Z5464,Z1818,Z1818⟩,⟨(R u113 Z2633 113),(R Z6488 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3531,(R (R (R Z7346 u40 40) u94 94) u104 104),Z244⟩,⟨(R Z1154 u24 24),Z5114,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1957,Z5598,Z1957,Z1957⟩,⟨(R u63 Z2814 63),Z6735,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3733,(R Z7567 u94 94),(R u1 Z424 1)⟩,⟨Z1364,(R Z5224 u84 84),Z1364,Z1364⟩,⟨(R Z2210 u47 47),(R Z5768 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3012 u106 106),Z6862,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z616 76),Z4155,(R Z7680 u118 118),(R u76 Z616 76)⟩,⟨Z1514,(R (R Z5333 u86 86) u106 106),Z1514,Z1514⟩,⟨(R u48 Z2364 48),Z6064,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3138 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,(R Z7135 u118 118),(R u65 Z70 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z4886 u106 106),(R (R (R Z7801 u40 40) u104 104) u118 118),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1852,Z5520,Z1852,Z1852⟩,⟨Z2668,Z6552,Z2668,Z2668⟩⟩,⟨⟨Z277,Z3581,(R (R Z7379 u40 40) u104 104),Z277⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5142,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2025 u104 104),Z5652,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,(R Z6777 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z478,Z3774,(R Z7595 u118 118),Z478⟩,⟨Z1395,(R Z5248 u84 84),Z1395,Z1395⟩,⟨Z2242,(R Z5799 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3056 127),(R Z6890 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4419,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5358 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6168,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3190,Z7015,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,Z7160,(R u65 Z130 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5065 u84 84),(R (R (R Z7830 u40 40) u104 104) u118 118),(R (R Z965 u81 81) u84 84)⟩,⟨Z1885,(R Z5544 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2701 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3633,(R (R Z7427 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1274,Z5163,Z1274,Z1274⟩,⟨Z2122,(R Z5690 u106 106),Z2122,Z2122⟩,⟨Z2935,(R Z6816 u118 118),Z2935,Z2935⟩⟩,⟨⟨(R u15 Z524 15),Z3832,(R Z7633 u94 94),(R u15 Z524 15)⟩,⟨(R u76 Z1432 76),(R Z5276 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2295,(R Z5841 u106 106),Z2295,Z2295⟩,⟨Z3093,Z6929,Z3093,Z3093⟩⟩,⟨⟨Z704,(R Z4771 u84 84),(R Z7727 u94 94),Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5376 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6286 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7035,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3261 127),Z7097,(R u1 Z7 1)⟩,⟨(R u79 Z744 79),Z4814,(R (R Z7749 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1796,(R Z5409 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2596 49),Z6436,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3505,(R (R Z7325 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5093,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1930,(R Z5569 u106 106),Z1930,Z1930⟩,⟨Z2768,Z6719,Z2768,Z2768⟩⟩,⟨⟨(R u88 Z382 88),Z3688,(R (R Z7468 u40 40) u104 104),(R u88 Z382 88)⟩,⟨(R u82 Z1322 82),(R (R Z5200 u84 84) u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2150,Z5746,Z2150,Z2150⟩,⟨Z2986,(R (R Z6841 u40 40) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z604 76),Z3878,Z7663,(R u76 Z604 76)⟩,⟨Z1502,(R Z5310 u84 84),Z1502,Z1502⟩,⟨(R u48 Z2349 48),(R Z5988 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3117,Z6981,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3294 127),(R Z7123 u94 94),(R u1 Z39 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4848,Z7765,(R u48 (R u15 Z767 15) 48)⟩,⟨Z1826,(R Z5481 u106 106),Z1826,Z1826⟩,⟨Z2645,(R Z6504 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z258,Z3542,(R (R Z7351 u94 94) u118 118),Z258⟩,⟨(R u88 Z1161 88),(R Z5120 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1972 u104 104),Z5607,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z6741 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3758,(R Z7579 u94 94),(R u65 Z437 65)⟩,⟨Z1371,(R (R Z5228 u84 84) u106 106),Z1371,Z1371⟩,⟨(R Z2215 u47 47),(R Z5773 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3016 u106 106),(R (R (R Z6867 u40 40) u104 104) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4243 u84 84),(R Z7685 u118 118),(R u15 Z621 15)⟩,⟨Z1518,(R Z5339 u86 86),Z1518,Z1518⟩,⟨Z2383,Z6088,Z2383,Z2383⟩,⟨(R u127 Z3152 127),Z6998,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3355,(R (R Z7145 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4897,Z7816,(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1859,(R Z5525 u106 106),Z1859,Z1859⟩,⟨Z2679,Z6572,Z2679,Z2679⟩⟩,⟨⟨Z288,Z3598,Z7387,Z288⟩,⟨Z1236,Z5148,Z1236,Z1236⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨(R (R Z2882 u24 24) u40 40),Z6783,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z483 u12 12),Z3799,(R (R Z7612 u40 40) u104 104),(R Z483 u12 12)⟩,⟨Z1401,(R Z5257 u84 84),Z1401,Z1401⟩,⟨(R u48 Z2248 48),Z5810,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3063 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z682,(R Z4752 u86 86),(R Z7704 u94 94),Z682⟩,⟨Z1629,(R Z5363 u86 86),Z1629,Z1629⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6248,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3197,(R (R Z7019 u40 40) u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z153,Z3415,Z7166,Z153⟩,⟨Z979,(R Z5072 u84 84),Z7836,Z979⟩,⟨Z1897,Z5549,Z1897,Z1897⟩,⟨(R u49 Z2717 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3641,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u79 Z334 79)⟩,⟨(R Z1286 u81 81),(R Z5172 u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2133 u106 106),Z5706,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3845,(R Z7639 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1442 u84 84),(R Z5284 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2318 u47 47),(R Z5846 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3097,Z6937,Z3097,Z3097⟩⟩,⟨⟨Z712,(R (R Z4777 u84 84) u106 106),(R Z7731 u94 94),Z712⟩,⟨Z1723,(R Z5381 u86 86),Z1723,Z1723⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6304,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3237 63),(R Z7057 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),Z7104,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4820,(R (R Z7753 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1800,(R Z5416 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2607 49),Z6448,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3515,Z7333,(R u65 Z225 65)⟩,⟨Z1086,Z5104,Z1086,Z1086⟩,⟨Z1934,Z5575,Z1934,Z1934⟩,⟨Z2775,Z6723,Z2775,Z2775⟩⟩,⟨⟨(R u88 Z396 88),Z3708,(R (R Z7473 u40 40) u104 104),(R u88 Z396 88)⟩,⟨(R u82 Z1329 82),(R (R Z5205 u84 84) u86 86),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2154,Z5753,Z2154,Z2154⟩,⟨Z2991,Z6845,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z608 76),Z3882,(R (R Z7669 u40 40) u104 104),(R u76 Z608 76)⟩,⟨Z1506,(R Z5316 u86 86),Z1506,Z1506⟩,⟨Z2354,Z6008,Z2354,Z2354⟩,⟨Z3121,(R Z6986 u94 94),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3316 u112 112),(R Z7127 u94 94),(R u65 Z62 65)⟩,⟨(R u79 Z787 79),Z4865,(R (R Z7777 u40 40) u104 104),(R u79 Z787 79)⟩,⟨Z1833,(R Z5492 u106 106),Z1833,Z1833⟩,⟨Z2655,(R Z6520 u94 94),Z2655,Z2655⟩⟩,⟨⟨Z264,Z3559,Z7356,Z264⟩,⟨Z1181,Z5129,Z1181,Z1181⟩,⟨(R (R Z1976 u104 104) u118 118),Z5615,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6746 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R Z7585 u94 94),(R u65 Z447 65)⟩,⟨Z1382,(R Z5236 u84 84),Z1382,Z1382⟩,⟨Z2223,Z5782,Z2223,Z2223⟩,⟨(R u63 Z3025 63),(R Z6876 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4303 u86 86),(R Z7689 u94 94),(R u79 Z645 79)⟩,⟨Z1526,(R (R Z5345 u86 86) u106 106),Z1526,Z1526⟩,⟨(R (R Z2396 u106 106) u112 112),Z6108,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3163 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,(R (R Z7152 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z926,(R (R Z5057 u84 84) u86 86),(R (R (R Z7821 u40 40) u104 104) u118 118),Z926⟩,⟨(R Z1866 u104 104),Z5531,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2687,Z6588,Z2687,Z2687⟩⟩,⟨⟨(R Z296 u86 86),Z3614,(R Z7395 u118 118),(R Z296 u86 86)⟩,⟨Z1259,Z5154,Z1259,Z1259⟩,⟨Z2089,Z5663,Z2089,Z2089⟩,⟨(R u88 Z2892 88),Z6790,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z488 76),Z3816,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u76 Z488 76)⟩,⟨Z1409,(R Z5265 u84 84),Z1409,Z1409⟩,⟨Z2256,(R Z5820 u106 106),Z2256,Z2256⟩,⟨Z3079,Z6900,Z3079,Z3079⟩⟩,⟨⟨Z689,Z4758,(R (R (R Z7715 u40 40) u94 94) u104 104),Z689⟩,⟨(R u88 Z1650 88),(R Z5367 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2515 49),Z6256,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,Z7027,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3451,(R Z7170 u118 118),(R Z163 u12 12)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5076 u86 86),(R Z7842 u118 118),(R (R Z996 u18 18) u24 24)⟩,⟨Z1905,Z5554,Z1905,Z1905⟩,⟨(R u113 Z2743 113),Z6660,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3654,Z7444,(R u79 Z343 79)⟩,⟨Z1292,(R Z5177 u106 106),Z1292,Z1292⟩,⟨Z2138,Z5714,Z2138,Z2138⟩,⟨(R u113 Z2956 113),(R Z6827 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3854,Z7644,(R u79 Z550 79)⟩,⟨Z1455,(R Z5291 u84 84),Z1455,Z1455⟩,⟨Z2328,Z5856,Z2328,Z2328⟩,⟨Z3105,Z6945,Z3105,Z3105⟩⟩,⟨⟨(R Z720 u94 94),(R Z4785 u86 86),Z7735,(R Z720 u94 94)⟩,⟨Z1736,(R Z5389 u86 86),Z1736,Z1736⟩,⟨(R u49 Z2544 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),Z7063,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3269 63),Z7108,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),Z4825,(R Z7757 u118 118),(R u79 Z752 79)⟩,⟨Z1813,Z5430,Z1813,Z1813⟩,⟨(R u113 Z2622 113),Z6464,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3524,Z7340,(R u65 Z233 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5108 u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1944,Z5580,Z1944,Z1944⟩,⟨Z2779,Z6727,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z411 1),Z3719,Z7482,(R u1 Z411 1)⟩,⟨Z1341,(R (R Z5215 u84 84) u106 106),Z1341,Z1341⟩,⟨Z2162,Z5760,Z2162,Z2162⟩,⟨Z3002,Z6851,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z612 76),Z4045,Z7674,(R u76 Z612 76)⟩,⟨Z1510,(R Z5327 u86 86),Z1510,Z1510⟩,⟨(R u48 Z2360 48),Z6038,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3126 63),(R (R Z6990 u94 94) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z7131,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4873,Z7788,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1844 u40 40),Z5512,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2664,Z6537,Z2664,Z2664⟩⟩,⟨⟨Z270,Z3572,Z7361,Z270⟩,⟨(R u88 Z1228 88),Z5137,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5635 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2849 127),Z6769,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,Z3767,(R (R Z7590 u40 40) u104 104),Z455⟩,⟨Z1390,(R Z5244 u84 84),Z1390,Z1390⟩,⟨Z2237,(R Z5789 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3045 127),(R Z6883 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4341 u106 106),(R Z7693 u94 94),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6132,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3177,(R (R Z7009 u40 40) u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,(R (R (R Z7156 u40 40) u104 104) u118 118),(R u65 Z126 65)⟩,⟨Z960,(R Z5061 u84 84),(R (R Z7826 u40 40) u104 104),Z960⟩,⟨(R Z1870 u104 104),Z5536,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2697 u84 84),Z6608,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z300,Z3618,(R (R Z7416 u40 40) u104 104),Z300⟩,⟨Z1265,(R Z5158 u106 106),Z1265,Z1265⟩,⟨Z2107,(R Z5673 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z6807 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z499 76),Z3828,Z7622,(R u76 Z499 76)⟩,⟨(R u76 Z1423 76),(R Z5269 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2277 76),Z5831,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3086,Z6922,Z3086,Z3086⟩⟩,⟨⟨Z693,Z4766,(R Z7722 u94 94),Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z6272,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7031,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3458,(R Z7296 u94 94),(R Z167 u12 12)⟩,⟨Z1048,(R Z5080 u86 86),Z7847,Z1048⟩,⟨Z1912,(R Z5559 u106 106),Z1912,Z1912⟩,⟨Z2755,Z6688,Z2755,Z2755⟩⟩,⟨⟨Z353,Z3668,Z7448,Z353⟩,⟨Z1300,Z5192,Z1300,Z1300⟩,⟨Z2142,Z5723,Z2142,Z2142⟩,⟨Z2966,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z557 79),Z3861,Z7648,(R u79 Z557 79)⟩,⟨Z1491,(R (R Z5296 u84 84) u106 106),Z1491,Z1491⟩,⟨Z2340,Z5890,Z2340,Z2340⟩,⟨Z3109,(R (R Z6964 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z727 15),(R Z4790 u86 86),(R Z7739 u118 118),(R u15 Z727 15)⟩,⟨(R Z1759 u106 106),(R (R Z5397 u86 86) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2569 113),Z6348,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3252 127),Z7069,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3257 127),(R Z7080 u118 118),(R u1 Z4 1)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4798 u86 86),(R Z7746 u118 118),(R (R u15 Z741 15) u47 47)⟩,⟨Z1770,(R Z5405 u86 86),Z1770,Z1770⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6416,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3498,Z7304,(R u76 Z185 76)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5086 u86 86),(R Z7852 u118 118),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1923,Z5565,Z1923,Z1923⟩,⟨Z2764,Z6715,Z2764,Z2764⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3683,(R (R Z7454 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R u82 Z1316 82),(R (R Z5197 u84 84) u86 86),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2147,(R Z5735 u106 106),Z2147,Z2147⟩,⟨Z2980,(R Z6838 u94 94),Z2980,Z2980⟩⟩,⟨⟨(R u76 Z600 76),Z3871,Z7657,(R u76 Z600 76)⟩,⟨(R Z1497 u94 94),(R Z5304 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨Z3114,(R (R Z6975 u40 40) u104 104),Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z35,(R u63 (R u48 Z3274 48) 63),(R Z7118 u94 94),Z35⟩,⟨(R u15 Z761 15),(R Z4842 u106 106),Z7762,(R u15 Z761 15)⟩,⟨Z1820,(R Z5466 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2634 113),Z6492,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3533,(R Z7348 u94 94),Z247⟩,⟨(R u88 Z1156 88),Z5116,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1959,Z5599,Z1959,Z1959⟩,⟨(R u63 Z2815 63),(R Z6737 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3735,Z7574,(R u1 Z426 1)⟩,⟨Z1366,(R Z5225 u84 84),Z1366,Z1366⟩,⟨(R Z2211 u47 47),(R Z5769 u106 106),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3013,(R (R Z6863 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4189 u84 84) u86 86),Z7682,(R u76 Z617 76)⟩,⟨Z1515,(R Z5334 u86 86),Z1515,Z1515⟩,⟨Z2367,Z6068,Z2367,Z2367⟩,⟨(R u63 Z3140 63),Z6995,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3328,Z7136,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z4887 u106 106),(R (R Z7802 u40 40) u104 104),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1853,Z5521,Z1853,Z1853⟩,⟨Z2670,Z6556,Z2670,Z2670⟩⟩,⟨⟨Z282,Z3587,(R (R Z7380 u40 40) u104 104),Z282⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5145,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2027 u104 104),Z5653,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,Z6778,Z2860,Z2860⟩⟩,⟨⟨(R Z480 u12 12),Z3793,(R (R Z7598 u40 40) u104 104),(R Z480 u12 12)⟩,⟨Z1396,(R (R Z5251 u84 84) u106 106),Z1396,Z1396⟩,⟨(R u48 Z2243 48),(R Z5800 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3057 127),Z6891,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,Z4617,(R Z7700 u94 94),Z669⟩,⟨Z1606,(R Z5360 u86 86),Z1606,Z1606⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6242,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3194,(R (R Z7016 u40 40) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z139,Z3410,Z7162,Z139⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5066 u84 84) u106 106),(R (R Z7831 u40 40) u104 104),(R (R Z966 u81 81) u84 84)⟩,⟨Z1887,Z5545,Z1887,Z1887⟩,⟨(R u49 Z2705 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3635,Z7429,(R u15 Z320 15)⟩,⟨(R Z1282 u81 81),Z5164,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2125,(R Z5692 u106 106),Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6817,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3837,(R Z7634 u94 94),(R u15 Z525 15)⟩,⟨Z1433,(R (R Z5278 u84 84) u106 106),Z1433,Z1433⟩,⟨Z2300,(R Z5842 u106 106),Z2300,Z2300⟩,⟨Z3094,(R Z6930 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z706,(R Z4773 u84 84),(R (R Z7728 u94 94) u118 118),Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5377 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6288 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3232 63),(R Z7036 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3262 127),Z7099,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z4816,(R (R Z7750 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1797,(R Z5410 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2597 49),(R Z6441 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3506,Z7329,(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),(R Z5095 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1931,(R Z5570 u106 106),Z1931,Z1931⟩,⟨Z2769,(R Z6720 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u88 Z385 88),Z3697,(R (R Z7470 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R u82 Z1323 82),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2151,Z5750,Z2151,Z2151⟩,⟨Z2987,Z6842,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z605 76),Z3879,(R Z7665 u118 118),(R u76 Z605 76)⟩,⟨Z1503,(R Z5311 u84 84),Z1503,Z1503⟩,⟨(R u48 Z2350 48),Z5996,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3118,(R Z6982 u94 94),Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3295 127),(R Z7124 u94 94),(R u1 Z40 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4849,(R Z7766 u118 118),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1827,(R Z5488 u106 106),Z1827,Z1827⟩,⟨Z2647,(R (R (R Z6505 u40 40) u94 94) u104 104),Z2647,Z2647⟩⟩,⟨⟨Z261,Z3543,(R Z7352 u94 94),Z261⟩,⟨(R u88 Z1162 88),Z5125,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5608,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z2826 63),Z6742,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z440 65)⟩,⟨Z1375,(R Z5232 u84 84),Z1375,Z1375⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨(R Z3017 u106 106),(R (R Z6868 u40 40) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4245 u84 84),Z7686,(R u15 Z622 15)⟩,⟨Z1519,(R Z5341 u86 86),Z1519,Z1519⟩,⟨Z2384,(R Z6096 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3153 127),(R Z6999 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,Z7148,(R u1 Z91 1)⟩,⟨Z917,Z4901,(R Z7817 u118 118),Z917⟩,⟨Z1860,Z5527,Z1860,Z1860⟩,⟨Z2681,(R (R Z6576 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z291,Z3601,Z7389,Z291⟩,⟨Z1238,(R Z5150 u106 106),Z1238,Z1238⟩,⟨Z2084,Z5660,Z2084,Z2084⟩,⟨(R (R Z2883 u24 24) u40 40),Z6784,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z484,Z3810,(R (R Z7613 u40 40) u104 104),Z484⟩,⟨Z1403,(R Z5258 u84 84),Z1403,Z1403⟩,⟨Z2250,Z5814,Z2250,Z2250⟩,⟨Z3068,Z6895,Z3068,Z3068⟩⟩,⟨⟨Z683,Z4754,(R (R (R Z7712 u40 40) u94 94) u104 104),Z683⟩,⟨(R Z1630 u24 24),(R Z5364 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2509 49),(R Z6250 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,(R (R (R Z7020 u40 40) u104 104) u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z154,Z3417,Z7167,Z154⟩,⟨Z980,(R Z5073 u86 86),Z7839,Z980⟩,⟨Z1899,Z5550,Z1899,Z1899⟩,⟨(R u49 Z2719 49),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3642,(R Z7439 u94 94),(R u79 Z335 79)⟩,⟨(R Z1287 u81 81),(R Z5173 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2134 u106 106),Z5707,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),Z6823,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3847,(R Z7640 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R (R Z5285 u84 84) u106 106),Z1447,Z1447⟩,⟨(R Z2319 u47 47),(R Z5850 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3099,(R (R Z6939 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z715,(R Z4781 u84 84),(R (R Z7732 u94 94) u118 118),Z715⟩,⟨Z1733,(R (R Z5383 u86 86) u106 106),Z1733,Z1733⟩,⟨Z2541,(R Z6308 u94 94),Z2541,Z2541⟩,⟨(R u63 Z3238 63),Z7058,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),(R Z7105 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4821,Z7754,(R u79 Z749 79)⟩,⟨Z1801,(R Z5417 u86 86),Z1801,Z1801⟩,⟨(R u49 Z2608 49),(R Z6452 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3517,Z7334,(R u65 Z226 65)⟩,⟨Z1096,Z5105,Z1096,Z1096⟩,⟨Z1941,Z5576,Z1941,Z1941⟩,⟨Z2776,(R (R Z6724 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z401 u104 104),Z3710,Z7478,(R Z401 u104 104)⟩,⟨Z1330,(R (R Z5206 u84 84) u86 86),Z1330,Z1330⟩,⟨Z2155,(R Z5754 u106 106),Z2155,Z2155⟩,⟨Z2992,(R Z6846 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z609 76),Z3883,(R (R Z7670 u40 40) u104 104),(R u76 Z609 76)⟩,⟨Z1507,(R Z5317 u86 86),Z1507,Z1507⟩,⟨Z2355,Z6016,Z2355,Z2355⟩,⟨Z3122,(R Z6987 u94 94),Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z7128,(R u65 Z63 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4866,(R (R Z7779 u40 40) u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1834,(R Z5493 u106 106),Z1834,Z1834⟩,⟨Z2656,(R (R Z6528 u94 94) u118 118),Z2656,Z2656⟩⟩,⟨⟨Z267,Z3560,Z7357,Z267⟩,⟨(R u88 Z1216 88),(R Z5131 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1977,Z5616,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6747,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3763,(R (R Z7586 u94 94) u118 118),(R u65 Z449 65)⟩,⟨Z1383,(R Z5237 u84 84),Z1383,Z1383⟩,⟨Z2224,Z5786,Z2224,Z2224⟩,⟨(R u63 Z3036 63),Z6880,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4305 u86 86),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5349 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6120,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),Z7006,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3376,(R (R Z7153 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z938,(R Z5058 u84 84),(R (R Z7822 u40 40) u104 104),Z938⟩,⟨(R Z1867 u104 104),Z5532,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2690,(R Z6596 u118 118),Z2690,Z2690⟩⟩,⟨⟨(R Z297 u86 86),Z3615,(R Z7397 u118 118),(R Z297 u86 86)⟩,⟨Z1260,Z5155,Z1260,Z1260⟩,⟨Z2090,(R Z5665 u106 106),Z2090,Z2090⟩,⟨(R u88 Z2903 88),(R Z6791 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z491,Z3817,(R (R Z7617 u40 40) u104 104),Z491⟩,⟨Z1412,(R Z5266 u84 84),Z1412,Z1412⟩,⟨(R u48 Z2259 48),(R Z5821 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,Z6917,Z3080,Z3080⟩⟩,⟨⟨Z690,Z4759,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),Z690⟩,⟨(R u88 Z1652 88),(R Z5368 u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2516 49),Z6260,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3209,Z7028,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z164,Z3452,Z7171,Z164⟩,⟨Z1023,(R Z5077 u86 86),Z7843,Z1023⟩,⟨Z1906,Z5556,Z1906,Z1906⟩,⟨(R u113 Z2744 113),(R Z6668 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3656,Z7445,(R u79 Z344 79)⟩,⟨Z1294,Z5186,Z1294,Z1294⟩,⟨Z2139,Z5715,Z2139,Z2139⟩,⟨(R u113 Z2958 113),Z6828,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3855,(R (R Z7645 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5292 u84 84) u106 106),Z1470,Z1470⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨Z3106,(R Z6960 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R Z721 u94 94),(R Z4786 u86 86),Z7736,(R Z721 u94 94)⟩,⟨Z1737,(R (R Z5390 u86 86) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2546 49),Z6328,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),Z7064,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u48 Z3270 48) 63),(R (R Z7111 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4827,Z7758,(R u79 Z753 79)⟩,⟨Z1814,(R Z5436 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2623 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3525,(R Z7341 u118 118),(R u65 Z237 65)⟩,⟨Z1129,Z5110,Z1129,Z1129⟩,⟨(R Z1948 u40 40),Z5584,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2806,Z6728,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z3722,(R Z7486 u118 118),(R u1 Z414 1)⟩,⟨Z1343,(R Z5220 u84 84),Z1343,Z1343⟩,⟨Z2189,(R Z5761 u106 106),Z2189,Z2189⟩,⟨Z3004,(R Z6854 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u76 Z613 76),(R Z4125 u86 86),Z7675,(R u76 Z613 76)⟩,⟨Z1511,(R Z5328 u86 86),Z1511,Z1511⟩,⟨(R u48 Z2361 48),Z6040,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3127 63),(R Z6991 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3324,Z7132,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4874,(R Z7794 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1846,(R Z5514 u106 106),Z1846,Z1846⟩,⟨Z2665,Z6540,Z2665,Z2665⟩⟩,⟨⟨Z272,Z3575,(R (R Z7363 u40 40) u104 104),Z272⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5138,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2015,(R Z5636 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R (R Z6772 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,Z3769,Z7591,Z459⟩,⟨Z1392,(R Z5245 u84 84),Z1392,Z1392⟩,⟨Z2238,Z5791,Z2238,Z2238⟩,⟨(R u127 Z3049 127),Z6885,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4343 u106 106),(R Z7694 u94 94),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5353 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,Z7011,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,(R (R Z7157 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z961,(R Z5062 u84 84),(R (R Z7827 u40 40) u104 104),Z961⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨(R Z2698 u84 84),Z6612,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3619,Z7420,(R u15 Z302 15)⟩,⟨Z1267,Z5159,Z1267,Z1267⟩,⟨Z2108,Z5679,Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z6808,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z502,Z3829,(R Z7625 u118 118),Z502⟩,⟨Z1424,(R (R Z5270 u84 84) u106 106),Z1424,Z1424⟩,⟨(R u76 Z2278 76),Z5837,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3087,Z6923,Z3087,Z3087⟩⟩,⟨⟨Z694,Z4767,(R Z7724 u94 94),Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5373 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z6276,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3226 u94 94),(R Z7032 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3463,Z7297,(R u76 Z172 76)⟩,⟨Z1049,(R (R Z5081 u86 86) u106 106),(R Z7848 u118 118),Z1049⟩,⟨Z1918,Z5560,Z1918,Z1918⟩,⟨Z2756,(R Z6696 u118 118),Z2756,Z2756⟩⟩,⟨⟨Z354,Z3670,Z7449,Z354⟩,⟨Z1301,(R (R Z5193 u84 84) u86 86),Z1301,Z1301⟩,⟨Z2143,Z5724,Z2143,Z2143⟩,⟨Z2969,(R Z6834 u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z593 76),Z3863,Z7649,(R u76 Z593 76)⟩,⟨Z1493,(R (R Z5297 u84 84) u106 106),Z1493,Z1493⟩,⟨Z2341,Z5918,Z2341,Z2341⟩,⟨Z3110,Z6968,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4792 u86 86) u106 106),(R (R Z7741 u40 40) u104 104),(R u15 Z728 15)⟩,⟨(R Z1760 u106 106),(R (R Z5398 u86 86) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2570 113),Z6404,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3253 127),Z7072,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3258 127),Z7095,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4806 u106 106),Z7747,(R u79 Z742 79)⟩,⟨Z1788,(R Z5406 u86 86),Z1788,Z1788⟩,⟨Z2594,(R (R Z6424 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R Z190 u84 84),Z3500,Z7306,(R Z190 u84 84)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5087 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1924,(R Z5566 u106 106),Z1924,Z1924⟩,⟨Z2766,Z6716,Z2766,Z2766⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3684,Z7458,(R (R Z378 u24 24) u40 40)⟩,⟨Z1317,(R (R Z5198 u84 84) u86 86),Z1317,Z1317⟩,⟨Z2148,(R Z5736 u106 106),Z2148,Z2148⟩,⟨Z2981,Z6839,Z2981,Z2981⟩⟩,⟨⟨(R u76 Z601 76),Z3874,(R Z7658 u118 118),(R u76 Z601 76)⟩,⟨Z1499,(R Z5305 u84 84),Z1499,Z1499⟩,⟨Z2347,Z5972,Z2347,Z2347⟩,⟨Z3115,Z6977,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3291 127),(R Z7119 u94 94),(R u1 Z36 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4846,Z7763,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨(R u113 Z2635 113),(R Z6496 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z249,Z3536,(R Z7349 u94 94),Z249⟩,⟨(R u88 Z1158 88),Z5117,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1968,(R Z5601 u106 106),Z1968,Z1968⟩,⟨(R u63 Z2820 63),Z6738,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z429,Z3739,Z7577,Z429⟩,⟨Z1369,(R Z5226 u84 84),Z1369,Z1369⟩,⟨(R Z2212 u47 47),(R Z5771 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3014 u106 106),(R (R Z6864 u40 40) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z618,(R (R Z4191 u84 84) u86 86),(R Z7683 u118 118),Z618⟩,⟨Z1516,(R Z5337 u86 86),Z1516,Z1516⟩,⟨Z2368,(R (R Z6076 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3149,Z6996,Z3149,Z3149⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R (R Z7138 u40 40) u104 104),Z88⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z4888 u106 106),(R Z7810 u118 118),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1854,Z5522,Z1854,Z1854⟩,⟨Z2671,(R Z6564 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z284,Z3589,(R (R (R Z7381 u40 40) u104 104) u118 118),Z284⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5146,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),Z5654,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2870,Z6781,Z2870,Z2870⟩⟩,⟨⟨(R Z481 u12 12),Z3794,(R Z7603 u118 118),(R Z481 u12 12)⟩,⟨Z1398,(R Z5255 u84 84),Z1398,Z1398⟩,⟨Z2245,(R Z5801 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3061 127),Z6892,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,(R Z4665 u106 106),(R Z7702 u94 94),Z671⟩,⟨(R Z1627 u24 24),(R Z5361 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6244,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3195,(R (R Z7017 u40 40) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z7164,Z141⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5070 u84 84),(R (R (R Z7832 u40 40) u104 104) u118 118),(R (R Z967 u81 81) u84 84)⟩,⟨Z1894,Z5546,Z1894,Z1894⟩,⟨(R u49 Z2706 49),(R (R Z6638 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3637,(R Z7434 u94 94),(R u79 Z328 79)⟩,⟨(R Z1283 u81 81),(R Z5165 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2130 u106 106),Z5700,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),(R Z6818 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3842,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u15 Z530 15)⟩,⟨(R u76 Z1436 76),(R Z5282 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2303,(R Z5844 u106 106),Z2303,Z2303⟩,⟨Z3095,Z6933,Z3095,Z3095⟩⟩,⟨⟨Z708,(R Z4774 u84 84),(R Z7729 u94 94),Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5379 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6290,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),Z7053,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3263 127),(R (R Z7100 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4817,(R (R Z7751 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1798,(R Z5411 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2598 49),(R Z6442 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3510,(R Z7330 u118 118),(R u1 Z213 1)⟩,⟨Z1084,Z5101,Z1084,Z1084⟩,⟨Z1932,(R Z5571 u106 106),Z1932,Z1932⟩,⟨Z2773,Z6721,Z2773,Z2773⟩⟩,⟨⟨(R u88 Z391 88),Z3704,(R (R Z7471 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1324,(R (R Z5202 u84 84) u86 86),Z1324,Z1324⟩,⟨Z2152,Z5751,Z2152,Z2152⟩,⟨Z2989,Z6843,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z606 76),Z3880,(R (R Z7667 u40 40) u104 104),(R u76 Z606 76)⟩,⟨Z1504,(R Z5312 u84 84),Z1504,Z1504⟩,⟨(R u48 Z2351 48),Z6000,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3119,(R Z6983 u94 94),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3297 127),(R Z7125 u94 94),(R u1 Z42 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4857,Z7767,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1828,(R Z5489 u106 106),Z1828,Z1828⟩,⟨Z2652,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z262,Z3553,Z7354,Z262⟩,⟨(R u88 Z1165 88),Z5127,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5610 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2834 127),Z6744,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3760,(R Z7582 u94 94),(R u65 Z441 65)⟩,⟨Z1376,(R Z5233 u84 84),Z1376,Z1376⟩,⟨Z2218,Z5778,Z2218,Z2218⟩,⟨Z3018,Z6873,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z630 15),(R Z4273 u86 86),(R Z7687 u118 118),(R u15 Z630 15)⟩,⟨Z1520,(R Z5342 u86 86),Z1520,Z1520⟩,⟨Z2394,Z6100,Z2394,Z2394⟩,⟨(R u127 Z3154 127),Z7000,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z7149,(R u1 Z92 1)⟩,⟨Z922,Z4902,(R (R Z7819 u40 40) u104 104),Z922⟩,⟨Z1864,Z5529,Z1864,Z1864⟩,⟨Z2684,Z6580,Z2684,Z2684⟩⟩,⟨⟨(R Z294 u86 86),Z3602,(R Z7390 u118 118),(R Z294 u86 86)⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨Z2086,Z5661,Z2086,Z2086⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6786 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z485 u12 12),Z3813,(R (R Z7614 u40 40) u104 104),(R Z485 u12 12)⟩,⟨Z1405,(R Z5259 u84 84),Z1405,Z1405⟩,⟨(R u48 Z2253 48),Z5816,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3071,Z6898,Z3071,Z3071⟩⟩,⟨⟨Z686,Z4756,(R (R (R Z7713 u40 40) u94 94) u104 104),Z686⟩,⟨(R Z1631 u24 24),(R Z5365 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6252 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,(R (R Z7021 u40 40) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z160,Z3418,(R Z7168 u118 118),Z160⟩,⟨Z990,(R Z5074 u86 86),(R Z7840 u118 118),Z990⟩,⟨Z1900,(R Z5552 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2738 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3644,(R Z7441 u94 94),(R u79 Z340 79)⟩,⟨Z1288,(R Z5175 u106 106),Z1288,Z1288⟩,⟨Z2135,Z5708,Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6824,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3848,(R Z7642 u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,(R Z5289 u84 84),Z1452,Z1452⟩,⟨Z2326,(R Z5851 u106 106),Z2326,Z2326⟩,⟨Z3100,Z6941,Z3100,Z3100⟩⟩,⟨⟨(R Z718 u94 94),(R Z4782 u84 84),Z7733,(R Z718 u94 94)⟩,⟨Z1734,(R Z5387 u86 86),Z1734,Z1734⟩,⟨(R u49 Z2542 49),Z6312,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 (R u48 Z3267 48) 63),Z7106,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4823,Z7755,(R u79 Z750 79)⟩,⟨Z1809,(R Z5424 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z6456,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3521,(R (R Z7336 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5106,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1942,Z5578,Z1942,Z1942⟩,⟨Z2777,Z6725,Z2777,Z2777⟩⟩,⟨⟨Z406,Z3716,Z7480,Z406⟩,⟨(R u82 Z1334 82),(R (R Z5207 u84 84) u86 86),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2156,Z5758,Z2156,Z2156⟩,⟨Z2995,Z6847,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z610 76),Z3885,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u76 Z610 76)⟩,⟨Z1508,(R (R Z5320 u86 86) u106 106),Z1508,Z1508⟩,⟨Z2358,(R Z6024 u118 118),Z2358,Z2358⟩,⟨Z3123,(R Z6988 u94 94),Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3318,Z7129,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4867,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1838,Z5510,Z1838,Z1838⟩,⟨Z2660,(R Z6532 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z268,Z3561,Z7359,Z268⟩,⟨(R u88 Z1217 88),Z5135,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5618 u106 106),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u127 Z2846 127),Z6764,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3764,(R Z7587 u94 94),(R u65 Z450 65)⟩,⟨Z1388,(R Z5238 u84 84),Z1388,Z1388⟩,⟨Z2229,Z5787,Z2229,Z2229⟩,⟨(R u63 Z3037 63),(R Z6881 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4309 u86 86),(R Z7691 u94 94),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u112 112),Z6124,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3165 127),(R Z7007 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R (R Z7154 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z940,(R Z5059 u84 84),(R (R Z7824 u40 40) u104 104),Z940⟩,⟨Z1868,Z5533,Z1868,Z1868⟩,⟨(R Z2695 u84 84),Z6600,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z298 u86 86),Z3616,(R Z7412 u94 94),(R Z298 u86 86)⟩,⟨Z1262,Z5156,Z1262,Z1262⟩,⟨Z2093,Z5669,Z2093,Z2093⟩,⟨(R (R Z2906 u104 104) u118 118),Z6792,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z496 76),Z3823,Z7620,(R u76 Z496 76)⟩,⟨(R Z1418 u12 12),(R Z5267 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2266 u12 12),(R Z5822 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3082,Z6920,Z3082,Z3082⟩⟩,⟨⟨Z691,(R Z4761 u106 106),(R (R (R Z7717 u40 40) u94 94) u104 104),Z691⟩,⟨(R Z1655 u94 94),(R Z5370 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2518 49),Z6264,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,(R Z7029 u118 118),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3455,(R Z7172 u118 118),(R Z165 u12 12)⟩,⟨Z1025,(R Z5078 u86 86),Z7845,Z1025⟩,⟨Z1907,Z5557,Z1907,Z1907⟩,⟨(R u113 Z2745 113),Z6672,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3661,(R (R Z7446 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1295,Z5190,Z1295,Z1295⟩,⟨Z2140,Z5716,Z2140,Z2140⟩,⟨Z2961,(R Z6829 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),Z3858,Z7646,(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5293 u84 84) u106 106),Z1471,Z1471⟩,⟨Z2330,Z5868,Z2330,Z2330⟩,⟨Z3107,Z6961,Z3107,Z3107⟩⟩,⟨⟨(R Z722 u94 94),(R Z4787 u86 86),Z7737,(R Z722 u94 94)⟩,⟨Z1750,(R Z5394 u86 86),Z1750,Z1750⟩,⟨(R u49 Z2547 49),Z6332,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3250 127),Z7065,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3271 63),Z7112,(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z4832,Z7759,(R u79 Z754 79)⟩,⟨Z1815,Z5453,Z1815,Z1815⟩,⟨(R u113 Z2624 113),Z6472,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3528,Z7342,(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),Z5112,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1950 u40 40),Z5585,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2808 63),(R Z6729 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3726,Z7487,(R u1 Z415 1)⟩,⟨Z1357,(R Z5222 u84 84),Z1357,Z1357⟩,⟨Z2191,Z5766,Z2191,Z2191⟩,⟨Z3006,(R (R Z6856 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z614 76),(R Z4127 u86 86),Z7677,(R u76 Z614 76)⟩,⟨Z1512,(R Z5329 u86 86),Z1512,Z1512⟩,⟨(R u48 Z2362 48),Z6052,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3128 63),Z6992,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,Z7133,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4875,(R (R Z7799 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,Z5518,Z1847,Z1847⟩,⟨Z2666,(R (R Z6544 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z273,Z3577,(R (R Z7377 u40 40) u104 104),Z273⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5139,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2016,Z5640,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6774,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z465,Z3771,Z7592,Z465⟩,⟨Z1393,(R Z5246 u84 84),Z1393,Z1393⟩,⟨Z2240,(R Z5796 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3050 127),Z6886,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4416,(R (R Z7695 u94 94) u118 118),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5354 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6144 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3184,Z7012,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,Z7158,(R u65 Z128 65)⟩,⟨Z962,(R Z5063 u84 84),(R (R (R Z7828 u40 40) u104 104) u118 118),Z962⟩,⟨Z1873,Z5541,Z1873,Z1873⟩,⟨(R Z2699 u84 84),(R Z6624 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3620,(R Z7421 u118 118),(R u15 Z305 15)⟩,⟨Z1268,Z5160,Z1268,Z1268⟩,⟨Z2109,Z5686,Z2109,Z2109⟩,⟨(R u49 Z2927 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z510 u106 106),Z3830,(R Z7628 u118 118),(R Z510 u106 106)⟩,⟨(R u76 Z1426 76),(R Z5274 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2288 76),(R Z5838 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3091,(R (R Z6925 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z695,(R (R Z4768 u84 84) u86 86),(R (R Z7725 u94 94) u118 118),Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5374 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),Z6280,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7033,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3464,Z7298,(R u76 Z176 76)⟩,⟨Z1063,(R Z5082 u86 86),(R Z7849 u118 118),Z1063⟩,⟨Z1919,Z5561,Z1919,Z1919⟩,⟨Z2757,Z6700,Z2757,Z2757⟩⟩,⟨⟨Z364,Z3672,Z7450,Z364⟩,⟨Z1304,(R (R Z5194 u84 84) u86 86),Z1304,Z1304⟩,⟨Z2144,Z5731,Z2144,Z2144⟩,⟨Z2971,(R Z6835 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u76 Z594 76),Z3864,(R Z7650 u118 118),(R u76 Z594 76)⟩,⟨(R Z1494 u94 94),(R Z5300 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2342,Z5922,Z2342,Z2342⟩,⟨Z3111,(R Z6969 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z731 15),(R Z4793 u86 86),Z7743,(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),(R (R Z5400 u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6406 u94 94),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3254 127),Z7074,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3259 127),(R Z7096 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z4813,(R (R Z7748 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1789,(R Z5407 u86 86),Z1789,Z1789⟩,⟨(R u49 Z2595 49),Z6428,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z194,Z3503,(R Z7321 u94 94),Z194⟩,⟨(R (R Z1072 u81 81) u86 86),Z5088,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1929,(R Z5567 u106 106),Z1929,Z1929⟩,⟨Z2767,Z6718,Z2767,Z2767⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3686,(R Z7459 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1318,(R (R Z5199 u84 84) u86 86),Z1318,Z1318⟩,⟨Z2149,(R Z5737 u106 106),Z2149,Z2149⟩,⟨Z2984,Z6840,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z602 76),Z3875,(R (R Z7660 u40 40) u104 104),(R u76 Z602 76)⟩,⟨Z1501,(R Z5306 u84 84),Z1501,Z1501⟩,⟨Z2348,Z5980,Z2348,Z2348⟩,⟨Z3116,Z6979,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3292 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z4847,(R Z7764 u118 118),(R u15 Z766 15)⟩,⟨Z1822,(R Z5474 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2636 113),(R Z6500 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z255,Z3539,(R Z7350 u94 94),Z255⟩,⟨(R u88 Z1159 88),Z5118,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5606,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2821 63),Z6739,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,(R Z7578 u94 94),(R u65 Z434 65)⟩,⟨Z1370,(R Z5227 u84 84),Z1370,Z1370⟩,⟨(R Z2214 u47 47),(R Z5772 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3015 u106 106),(R (R Z6866 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4241 u84 84),Z7684,(R u15 Z619 15)⟩,⟨Z1517,(R Z5338 u86 86),Z1517,Z1517⟩,⟨Z2382,Z6080,Z2382,Z2382⟩,⟨(R u127 Z3151 127),Z6997,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,Z7142,(R u1 Z89 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4893,(R Z7813 u118 118),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1858,Z5523,Z1858,Z1858⟩,⟨Z2678,Z6568,Z2678,Z2678⟩⟩,⟨⟨Z286,Z3595,(R (R Z7382 u40 40) u104 104),Z286⟩,⟨Z1235,Z5147,Z1235,Z1235⟩,⟨Z2029,(R Z5656 u106 106),Z2029,Z2029⟩,⟨(R Z2880 u40 40),(R Z6782 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z482 u12 12),Z3797,(R (R Z7605 u40 40) u104 104),(R Z482 u12 12)⟩,⟨Z1399,(R Z5256 u84 84),Z1399,Z1399⟩,⟨(R u48 Z2247 48),Z5805,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3062 127),Z6893,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z676,(R Z4751 u84 84),(R (R Z7703 u94 94) u118 118),Z676⟩,⟨(R Z1628 u24 24),(R Z5362 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6246,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3196,(R (R Z7018 u40 40) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z147,Z3413,(R Z7165 u118 118),Z147⟩,⟨Z978,(R Z5071 u84 84),Z7833,Z978⟩,⟨Z1896,Z5548,Z1896,Z1896⟩,⟨(R u49 Z2707 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3639,(R Z7435 u94 94),(R u79 Z331 79)⟩,⟨(R Z1285 u81 81),Z5171,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2131 u106 106),Z5701,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),Z6819,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3843,(R Z7638 u94 94),(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),(R Z5283 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2317 u47 47),(R Z5845 u106 106),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3096,Z6936,Z3096,Z3096⟩⟩,⟨⟨Z710,(R Z4775 u84 84),(R (R Z7730 u94 94) u118 118),Z710⟩,⟨Z1712,(R Z5380 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6292,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3234 63),Z7055,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3264,Z7101,(R u1 Z14 1)⟩,⟨(R u79 Z747 79),(R Z4819 u106 106),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u79 Z747 79)⟩,⟨Z1799,(R Z5415 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2606 49),(R Z6444 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3512,(R Z7332 u94 94),(R u65 Z221 65)⟩,⟨Z1085,Z5103,Z1085,Z1085⟩,⟨Z1933,Z5574,Z1933,Z1933⟩,⟨Z2774,Z6722,Z2774,Z2774⟩⟩,⟨⟨(R u88 Z393 88),Z3706,(R (R (R Z7472 u40 40) u104 104) u118 118),(R u88 Z393 88)⟩,⟨(R u82 Z1328 82),(R (R Z5203 u84 84) u86 86),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2153,Z5752,Z2153,Z2153⟩,⟨Z2990,Z6844,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z607 76),Z3881,(R (R Z7668 u40 40) u104 104),(R u76 Z607 76)⟩,⟨Z1505,(R Z5313 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2352 48),(R (R Z6004 u40 40) u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3120,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3299 127),(R (R Z7126 u94 94) u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4859,(R Z7768 u118 118),(R u79 Z786 79)⟩,⟨Z1832,(R Z5491 u106 106),Z1832,Z1832⟩,⟨Z2654,(R Z6512 u94 94),Z2654,Z2654⟩⟩,⟨⟨Z263,Z3557,(R (R Z7355 u40 40) u104 104),Z263⟩,⟨Z1171,Z5128,Z1171,Z1171⟩,⟨(R Z1975 u118 118),Z5614,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2837 127),Z6745,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R Z7584 u94 94),(R u65 Z446 65)⟩,⟨Z1381,(R Z5234 u84 84),Z1381,Z1381⟩,⟨Z2219,Z5780,Z2219,Z2219⟩,⟨(R u63 Z3024 63),Z6875,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4301 u86 86),(R Z7688 u94 94),(R u15 Z634 15)⟩,⟨Z1525,(R Z5343 u86 86),Z1525,Z1525⟩,⟨(R (R Z2395 u106 106) u112 112),Z6106,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3162 127),Z7001,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R Z7150 u118 118),(R u1 Z104 1)⟩,⟨Z925,Z4903,(R (R Z7820 u40 40) u104 104),Z925⟩,⟨(R Z1865 u104 104),Z5530,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2685,Z6584,Z2685,Z2685⟩⟩,⟨⟨Z295,Z3613,Z7391,Z295⟩,⟨Z1256,Z5152,Z1256,Z1256⟩,⟨Z2087,Z5662,Z2087,Z2087⟩,⟨(R (R Z2885 u24 24) u40 40),Z6788,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z486 76),Z3814,(R (R Z7615 u40 40) u104 104),(R u76 Z486 76)⟩,⟨Z1407,(R (R Z5261 u84 84) u106 106),Z1407,Z1407⟩,⟨(R u48 Z2254 48),(R Z5817 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3073,(R Z6899 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z688,Z4757,(R (R (R Z7714 u40 40) u94 94) u104 104),Z688⟩,⟨(R u88 Z1649 88),(R (R Z5366 u86 86) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2514 49),Z6254,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,Z7026,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3420,Z7169,(R Z162 u12 12)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5075 u86 86),Z7841,(R (R Z991 u18 18) u24 24)⟩,⟨Z1901,Z5553,Z1901,Z1901⟩,⟨(R u113 Z2739 113),Z6656,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3649,(R Z7443 u94 94),(R u79 Z341 79)⟩,⟨Z1291,(R Z5176 u106 106),Z1291,Z1291⟩,⟨Z2137,(R Z5710 u106 106),Z2137,Z2137⟩,⟨(R u113 Z2955 113),Z6826,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3849,Z7643,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1454,(R Z5290 u84 84),Z1454,Z1454⟩,⟨Z2327,(R Z5852 u106 106),Z2327,Z2327⟩,⟨Z3101,Z6943,Z3101,Z3101⟩⟩,⟨⟨Z719,(R Z4783 u84 84),(R (R Z7734 u40 40) u104 104),Z719⟩,⟨Z1735,(R Z5388 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2543 49),Z6316,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7062,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),(R Z7107 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4824,Z7756,(R u79 Z751 79)⟩,⟨Z1812,Z5429,Z1812,Z1812⟩,⟨(R u113 Z2621 113),Z6460,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3522,Z7338,(R u65 Z232 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z5107,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z1943,Z5579,Z1943,Z1943⟩,⟨Z2778,Z6726,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),Z3718,(R Z7481 u118 118),(R u1 Z408 1)⟩,⟨(R Z1337 u94 94),(R Z5208 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2159,Z5759,Z2159,Z2159⟩,⟨Z2998,(R (R Z6849 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z611 76),Z3886,(R (R Z7672 u40 40) u104 104),(R u76 Z611 76)⟩,⟨Z1509,(R Z5325 u86 86),Z1509,Z1509⟩,⟨(R u48 Z2359 48),Z6028,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3125 63),(R Z6989 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R (R Z7130 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u79 Z792 79),(R Z4869 u106 106),(R (R Z7781 u40 40) u104 104),(R u79 Z792 79)⟩,⟨(R Z1843 u40 40),Z5511,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2662,Z6536,Z2662,Z2662⟩⟩,⟨⟨Z269,Z3563,(R Z7360 u118 118),Z269⟩,⟨(R u88 Z1218 88),Z5136,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5623,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2847 127),(R Z6768 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3765,Z7589,(R u65 Z452 65)⟩,⟨Z1389,(R (R Z5240 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2236,Z5788,Z2236,Z2236⟩,⟨Z3042,Z6882,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z648 79),(R Z4311 u86 86),(R Z7692 u94 94),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5351 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u106 106),(R Z6128 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3166 127),Z7008,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3380,(R (R Z7155 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z941,(R Z5060 u84 84),(R (R (R Z7825 u40 40) u104 104) u118 118),Z941⟩,⟨(R Z1869 u104 104),(R Z5535 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2696 u84 84),(R (R Z6604 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z299 u86 86),Z3617,Z7413,(R Z299 u86 86)⟩,⟨Z1264,Z5157,Z1264,Z1264⟩,⟨Z2102,Z5671,Z2102,Z2102⟩,⟨Z2912,Z6806,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z497 76),Z3826,(R Z7621 u118 118),(R u76 Z497 76)⟩,⟨Z1421,(R Z5268 u84 84),Z1421,Z1421⟩,⟨Z2276,Z5826,Z2276,Z2276⟩,⟨Z3085,(R Z6921 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z692,Z4765,(R Z7720 u94 94),Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3224 u118 118),Z7030,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3456,Z7294,(R Z166 u12 12)⟩,⟨Z1046,(R Z5079 u86 86),(R Z7846 u118 118),Z1046⟩,⟨Z1911,Z5558,Z1911,Z1911⟩,⟨(R Z2750 u118 118),Z6676,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z349,Z3666,Z7447,Z349⟩,⟨Z1298,Z5191,Z1298,Z1298⟩,⟨Z2141,(R Z5718 u106 106),Z2141,Z2141⟩,⟨Z2965,(R Z6830 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z3860,Z7647,(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5295 u84 84) u106 106),Z1490,Z1490⟩,⟨Z2339,Z5872,Z2339,Z2339⟩,⟨Z3108,Z6962,Z3108,Z3108⟩⟩,⟨⟨(R Z723 u94 94),(R Z4789 u86 86),Z7738,(R Z723 u94 94)⟩,⟨Z1751,(R Z5395 u86 86),Z1751,Z1751⟩,⟨(R u49 Z2549 49),Z6336,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),Z7067,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 (R u48 Z3272 48) 63),Z7115,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),Z4836,Z7760,(R u79 Z757 79)⟩,⟨Z1817,(R Z5457 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6480,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3530,(R Z7343 u94 94),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),Z5113,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1955,Z5586,Z1955,Z1955⟩,⟨(R u63 Z2811 63),Z6730,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3729,(R Z7488 u118 118),(R u1 Z421 1)⟩,⟨Z1363,(R Z5223 u84 84),Z1363,Z1363⟩,⟨Z2197,Z5767,Z2197,Z2197⟩,⟨Z3009,(R Z6861 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z615 76),Z4153,Z7679,(R u76 Z615 76)⟩,⟨Z1513,(R Z5330 u86 86),Z1513,Z1513⟩,⟨(R u48 Z2363 48),(R Z6060 u94 94),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3137 63),Z6993,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3326,Z7134,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z910 82),(R Z4884 u106 106),(R (R Z7800 u40 40) u104 104),(R u82 Z910 82)⟩,⟨Z1848,Z5519,Z1848,Z1848⟩,⟨Z2667,Z6548,Z2667,Z2667⟩⟩,⟨⟨Z275,Z3578,(R (R Z7378 u40 40) u104 104),Z275⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5141 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2024 u104 104),Z5650,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z6776,Z2855,Z2855⟩⟩,⟨⟨Z466,Z3773,Z7594,Z466⟩,⟨Z1394,(R Z5247 u84 84),Z1394,Z1394⟩,⟨Z2241,(R Z5797 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6888,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4417,(R Z7696 u94 94),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5356 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6148,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3188,(R Z7014 u118 118),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3397,Z7159,(R u65 Z129 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5064 u84 84),(R (R Z7829 u40 40) u104 104),(R (R Z964 u81 81) u84 84)⟩,⟨Z1880,Z5542,Z1880,Z1880⟩,⟨Z2700,Z6628,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z308 15),Z3632,Z7424,(R u15 Z308 15)⟩,⟨Z1273,Z5162,Z1273,Z1273⟩,⟨Z2121,(R Z5688 u106 106),Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6812,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,Z3831,(R Z7630 u118 118),Z512⟩,⟨(R u76 Z1430 76),(R Z5275 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5840 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3092,Z6927,Z3092,Z3092⟩⟩,⟨⟨Z702,(R Z4770 u84 84),(R Z7726 u94 94),Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5375 u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),Z6282,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7034 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3465,(R (R Z7300 u40 40) u104 104),(R u76 Z178 76)⟩,⟨Z1064,(R Z5083 u86 86),Z7850,Z1064⟩,⟨Z1920,Z5563,Z1920,Z1920⟩,⟨Z2761,(R Z6712 u118 118),Z2761,Z2761⟩⟩,⟨⟨(R Z374 u24 24),Z3680,(R Z7451 u118 118),(R Z374 u24 24)⟩,⟨Z1307,(R (R Z5195 u84 84) u86 86),Z1307,Z1307⟩,⟨Z2145,(R Z5732 u106 106),Z2145,Z2145⟩,⟨Z2977,(R Z6836 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z595 76),Z3866,Z7651,(R u76 Z595 76)⟩,⟨(R Z1495 u94 94),(R Z5301 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2343,Z5956,Z2343,Z2343⟩,⟨Z3112,Z6972,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z732 15),(R Z4796 u86 86),Z7744,(R u15 Z732 15)⟩,⟨(R Z1763 u106 106),(R (R Z5401 u86 86) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2575 113),(R Z6408 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3255 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38915 ok38915)
