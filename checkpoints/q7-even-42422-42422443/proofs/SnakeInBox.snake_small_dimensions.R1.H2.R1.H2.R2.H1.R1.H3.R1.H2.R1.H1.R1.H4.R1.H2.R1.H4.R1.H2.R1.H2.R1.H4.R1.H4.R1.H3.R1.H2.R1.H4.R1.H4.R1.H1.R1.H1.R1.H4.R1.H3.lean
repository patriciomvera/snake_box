import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s19867 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102265521045562) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 8265123229802647207990) (lf 56628540203047) (lf 56628540203047)) (node (lf 925713) (lf 81370034765844) (lf 925713) (lf 925713)) (lf 2105583)) (node (node (lf 9597722763) (lf 837755296490422288) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 105012487553032) (lf 33538930286643) (lf 33538930286643)) (node (lf 106390194929471084095537184) (lf 909818390100131878) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3309863)) (node (node (lf 10537312389) (lf 702645112269930520) (lf 10537312389) (lf 10537312389)) (node (lf 67623924949035) (lf 1044936275599810616) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040960235) (lf 1062957271447437380) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 1008892084880932892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486173319) (lf 828737104132898824) (lf 127007486173319) (lf 127007486173319)) (lf 7986798647) (lf 837759151358033948))) (node (node (node (lf 1335435) (lf 136352529055808) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 13691125824) (lf 1400875) (lf 1400875)) (node (lf 14094467220) (lf 8560117993903508357140) (lf 14094467220) (lf 14094467220)) (lf 8658034753)) (node (node (lf 1206980094371930116) (lf 138546786975760) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12416622741) (lf 860278798225293332) (lf 12416622741) (lf 12416622741)) (node (lf 1876163) (lf 882803389405626418) (lf 1876163) (lf 1876163)) (lf 3408183)) (node (node (lf 14429642899) (lf 8043600154838469885976) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 12818546776) (lf 35738222026781) (lf 35738222026781)) (lf 1639378441600868452) (lf 3506557)) (node (node (lf 221207) (lf 837768490630152238) (lf 221207) (lf 221207)) (node (lf 860229) (lf 8560181037701221892104) (lf 860229) (lf 860229)) (lf 13872528070710259286072) (lf 102265520603182))) (node (node (node (lf 10000343173) (lf 1135024764781297750) (lf 10000343173) (lf 10000343173)) (node (lf 1941645) (lf 1008923977966157910) (lf 1941645) (lf 1941645)) (node (lf 8120901719) (lf 91265370996772) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 1204243) (lf 102258876825616) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 12818546724) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693637) (lf 7305793459875714990136) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 101715094446217) (lf 1117004867975446552) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 6789068426640514777096) (lf 12685058205) (lf 12685058205)) (lf 13577380161132323242088) (lf 89620666875920)) (node (node (lf 1564815) (lf 819754095744565300) (lf 1564815) (lf 1564815)) (node (lf 120410282221707) (lf 666609716838957068) (lf 120410282221707) (lf 120410282221707)) (lf 16980599027) (lf 98966985769012))) (node (node (node (lf 13355901063) (lf 702645106632753168) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 8265123247394833252438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 108857557303332) (lf 68725987057755) (lf 68725987057755)) (lf 3391773)) (node (node (lf 29139004497941) (lf 1135020364117164048) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 882810541734133802) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911047) (lf 8560172059089269456956) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 14698127515) (lf 85769423536156) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 1062924286098178056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 2072819) (lf 89620398587928)) (node (node (lf 123156108116120) (lf 981883682330198068) (lf 123156108116120) (lf 123156108116120)) (node (lf 5302214727) (lf 7748479264659274694668) (lf 5302214727) (lf 5302214727)) (lf 16980599021) (lf 112162401181750)))) (node (node (node (node (lf 155659) (lf 13691805760) (lf 155659) (lf 155659)) (node (lf 12282290311) (lf 9298167919530025418806) (lf 12282290311) (lf 12282290311)) (node (lf 12470512453668770955282) (lf 747678908178284564) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056383)) (node (node (lf 11476787339) (lf 1008892084880637968) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 882780300131205128) (lf 33538661834773) (lf 33538661834773)) (node (lf 140752589668512) (lf 828755795830571050) (lf 140752589668512) (lf 140752589668512)) (lf 3309867)) (node (node (lf 1237015) (lf 83570400280600) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 909834889686761540) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040943819) (lf 1044943972181147718) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 103914654638229) (lf 963882480913006620) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575395639430) (lf 7231970428395444469768) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712130775) (lf 927831143905607708))) (node (node (node (lf 7158066364012550996100) (lf 123158993854560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 1117005965339246656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834326425623) (lf 882786896999645204) (lf 47834326425623) (lf 47834326425623)) (lf 17249050873)) (node (node (lf 13758472325) (lf 927840484519739408) (lf 13758472325) (lf 13758472325)) (node (lf 31339772796967) (lf 882810540257738772) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 8560199075189475590194) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 1253401) (lf 837753097870065688) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 630578717038575624) (lf 68723570860061) (lf 68723570860061)) (lf 15906676941) (lf 3408255)) (node (node (lf 778255) (lf 123158993305646) (lf 778255) (lf 778255)) (node (lf 7046995977) (lf 945830694713180168) (lf 7046995977) (lf 7046995977)) (lf 16712130793) (lf 113260637044782))) (node (node (node (lf 13221666949) (lf 119857707090010) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 123158993436768) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288921) (lf 828760191729549348) (lf 6510288921) (lf 6510288921)) (lf 3195149)) (node (node (lf 3422740499) (lf 123151745286160) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 860285396503117862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1908965) (lf 8560181064089500958776) (lf 1908965) (lf 1908965)) (lf 3178821)) (node (node (lf 828746454143238280) (lf 8265105198911463276568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1135011022429913244) (lf 7453151213295266594824) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 7718199347) (lf 100066497314832)) (node (node (lf 2214830097) (lf 837768494254080052) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 1044912086343516172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315739) (lf 963869287243235380))) (node (node (node (lf 1677860873) (lf 837753097467133968) (lf 1677860873) (lf 1677860873)) (node (lf 100617462112403) (lf 9298276023513268551766) (lf 100617462112403) (lf 100617462112403)) (node (lf 1567305453124927516) (lf 129749620555812) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3408159)) (node (node (lf 10182836929063844724740) (lf 1135026961187029008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639129) (lf 846774592856358962) (lf 12416639129) (lf 12416639129)) (node (lf 15503777959) (lf 8560181066288524214332) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 14698111115) (lf 8264952078723155656732) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 6936777487219280986120) (lf 1614019) (lf 1614019)) (lf 2040037) (lf 107212584779800)) (node (node (lf 352291) (lf 1135006070466281524) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 882782498684698636) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980484285) (lf 1008913531129298998)))) (node (node (node (node (lf 1204357) (lf 117660831105088) (lf 1204357) (lf 1204357)) (node (lf 1368201) (lf 1116994970222854202) (lf 1368201) (lf 1368201)) (node (lf 16309248211) (lf 8560054943508725055508) (lf 16309248211) (lf 16309248211)) (lf 1958079)) (node (node (lf 13624500363) (lf 102258474074128) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 1044940126038065160) (lf 31339638464533) (lf 31339638464533)) (node (lf 876647) (lf 6936804531906789441586) (lf 876647) (lf 876647)) (lf 3162419)) (node (node (lf 3691175943) (lf 8043591147639215128600) (lf 3691175943) (lf 3691175943)) (node (lf 138001260109995) (lf 107764958068804) (lf 138001260109995) (lf 138001260109995)) (node (lf 15772246187) (lf 1062977062656868440) (lf 15772246187) (lf 15772246187)) (lf 3473785)) (node (node (lf 846764701413228692) (lf 9150548916650155622428) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4765294601) (lf 8560136001704948105224) (lf 4765294601) (lf 4765294601)) (lf 16577781975) (lf 981891931620196380))) (node (node (node (lf 4630585349) (lf 1008919579315667022) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022219) (lf 123152819290176) (lf 129205167022219) (lf 129205167022219)) (node (lf 1108007568553951430) (lf 81370035191828) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162371)) (node (node (lf 3154239499) (lf 98963563118608) (lf 3154239499) (lf 3154239499)) (node (lf 30239992635415) (lf 105014769303588) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925283) (lf 7231970454783723536440) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 48932092846101) (lf 981868287690801176) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570810909) (lf 7305541231908302716936) (lf 68723570810909) (lf 68723570810909)) (lf 7584210991) (lf 3539327)) (node (node (lf 1319055) (lf 123152819290158) (lf 1319055) (lf 1319055)) (node (lf 7047159817) (lf 1044909887320719368) (lf 7047159817) (lf 7047159817)) (lf 16712016057) (lf 123158389325870))) (node (node (node (lf 2617434119) (lf 123158389456992) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 8265105228598277226574) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 101160975794212) (lf 51133398278219) (lf 51133398278219)) (lf 3490065)) (node (node (lf 10403094675) (lf 113263388508176) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 882810541465698342) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876165) (lf 101161244491832) (lf 1876165) (lf 1876165)) (lf 3342661)) (node (node (lf 3959660571) (lf 9298140881439586730008) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 8707529810309797806088) (lf 516151) (lf 516151)) (lf 1990835) (lf 13691543568)) (node (node (lf 4362346521) (lf 98963563216948) (lf 4362346521) (lf 4362346521)) (node (lf 130305886822541) (lf 747674510131773452) (lf 130305886822541) (lf 130305886822541)) (lf 16846119099) (lf 1008905283517022260))) (node (node (node (lf 83572078723204) (lf 963853888912556048) (lf 83572078723204) (lf 83572078723204)) (node (lf 133603213631667) (lf 1135026961187209306) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 6936741474914936373286) (lf 778327) (lf 778327)) (lf 3178789)) (node (node (lf 10268876947) (lf 136347495825424) (lf 10268876947) (lf 10268876947)) (node (lf 16711622837) (lf 105015306584114) (lf 16711622837) (lf 16711622837)) (node (lf 13282196226605860044900) (lf 1044938474623008828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162467)) (node (node (lf 51131384569883) (lf 819740898383806492) (lf 51131384569883) (lf 51131384569883)) (node (lf 1613893) (lf 801715506368626696) (lf 1613893) (lf 1613893)) (lf 2072757) (lf 1008913529116033048)) (node (node (lf 1466531) (lf 927841584031465526) (lf 1466531) (lf 1466531)) (node (lf 794703) (lf 76971988680716) (lf 794703) (lf 794703)) (lf 1007727) (lf 107214866481210)))) (node (node (node (node (lf 1204359) (lf 123158389325888) (lf 1204359) (lf 1204359)) (node (lf 1908921) (lf 1135009369001164858) (lf 1908921) (lf 1908921)) (node (lf 1728709) (lf 8560090972305744085012) (lf 1728709) (lf 1728709)) (lf 8658067553)) (node (node (lf 15944059559941) (lf 119852807602192) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416622771) (lf 860285394758287372) (lf 12416622771) (lf 12416622771)) (node (lf 106994141370981130044981282) (lf 846774592655032370) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326259)) (node (node (lf 10268893319) (lf 9297969744653746339864) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 108858027212870) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13429788193594314408036) (lf 3219847)) (node (node (lf 270363) (lf 9298167905236374257692) (lf 270363) (lf 270363)) (node (lf 7047159879) (lf 8560172030501967134728) (lf 7047159879) (lf 7047159879)) (lf 2039929) (lf 1134996726765027356))) (node (node (node (lf 2483200005) (lf 1008923975214694486) (lf 2483200005) (lf 2483200005)) (node (lf 1941675) (lf 138546787516480) (lf 1941675) (lf 1941675)) (node (lf 9076798001593970114710) (lf 1062930883168403476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391)) (node (node (lf 13892706439) (lf 927841584031383568) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 108864469516324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 846777890921480248) (lf 1876069) (lf 1876069)) (lf 3277117)) (node (node (lf 84628054252200188107210760) (lf 1134990677303099416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399665309) (lf 8559919828922833928200) (lf 103916399665309) (lf 103916399665309)) (lf 131407344877774) (lf 10939293760)) (node (node (lf 1564827) (lf 138546787516462) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 6789068428839538032652) (lf 120410416455883) (lf 120410416455883)) (lf 8389615675) (lf 819754099167117364))) (node (node (node (lf 11208302727) (lf 1135030264486920288) (lf 11208302727) (lf 11208302727)) (node (lf 32439284424723) (lf 9298140911126400680014) (lf 32439284424723) (lf 32439284424723)) (node (lf 999919527894007962) (lf 1044938474622779428) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293461)) (node (node (lf 14161436819) (lf 136353133035536) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 105014501244966) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040927463) (lf 8707908139066776682552) (lf 16040927463) (lf 16040927463)) (lf 3162451)) (node (node (lf 6107389979) (lf 1116976278525575192) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 891787497707962376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16309182643) (lf 123156241842192)) (node (node (lf 6510092321) (lf 8265069185507607035956) (lf 6510092321) (lf 6510092321)) (node (lf 129756131049612) (lf 828739303424589836) (lf 129756131049612) (lf 129756131049612)) (lf 68726792364093) (lf 1135006073083625524))) (node (node (node (lf 2885787659) (lf 1116976278524854288) (lf 2885787659) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 107764958093380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827031) (lf 7231970444888118886438) (lf 1827031) (lf 1827031)) (lf 3309861)) (node (node (lf 99516339658901) (lf 702645109048705048) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064487979) (lf 882810542673657912) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315742795) (lf 909834882774548548) (lf 7315742795) (lf 7315742795)) (lf 3211625)) (node (node (lf 51131384569877) (lf 8264979100320919928860) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026932878448541828) (lf 6936804508817045258248) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8121147479) (lf 1134996726496591896)) (node (node (lf 10773348927598900822020) (lf 1116992771199598646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6510206993) (lf 846758097832935444) (lf 6510206993) (lf 6510206993)) (lf 909407) (lf 963877535123947578))))) (node (node (node (node (node (lf 155653) (lf 1116994973108994106) (lf 155653) (lf 155653)) (node (lf 56628003266567) (lf 9150566945342316298294) (lf 56628003266567) (lf 56628003266567)) (node (lf 7584096273) (lf 1044916484390027284) (lf 7584096273) (lf 7584096273)) (lf 2105535)) (node (node (lf 10403029131) (lf 85766202163216) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 860278797419986952) (lf 31339638579237) (lf 31339638579237)) (node (lf 17181712606) (lf 1062940778773020710) (lf 17181712606) (lf 17181712606)) (lf 3326247)) (node (node (lf 12147990677) (lf 9150287705672744402968) (lf 12147990677) (lf 12147990677)) (node (lf 67623924883483) (lf 882810542942093372) (lf 67623924883483) (lf 67623924883483)) (node (lf 16846266603) (lf 8707908145663846449220) (lf 16846266603) (lf 16846266603)) (lf 3457393)) (node (node (lf 86322065875085) (lf 85769423683612) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 828737104401334280) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7986667575) (lf 89620667170844))) (node (node (node (lf 1597579) (lf 138549404860480) (lf 1597579) (lf 1597579)) (node (lf 32438747488267) (lf 136353133035584) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 846758099712180244) (lf 1761367) (lf 1761367)) (lf 8657969249)) (node (node (lf 10537246859) (lf 819754091852234768) (lf 10537246859) (lf 10537246859)) (node (lf 12685058197) (lf 860285395295158292) (lf 12685058197) (lf 12685058197)) (node (lf 1876131) (lf 882803389674061874) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 12282159239) (lf 8264961083723387158552) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 127550328922200) (lf 68723839311931) (lf 68723839311931)) (lf 16980484331) (lf 3539325)) (node (node (lf 221199) (lf 100063074762798) (lf 221199) (lf 221199)) (node (lf 565257) (lf 909801897425715208) (lf 565257) (lf 565257)) (lf 13872496543862660726840) (lf 10939269166))) (node (node (node (lf 13221568645) (lf 1135024766928781398) (lf 13221568645) (lf 13221568645)) (node (lf 15906349197) (lf 117661435297878) (lf 15906349197) (lf 15906349197)) (node (lf 5973401625) (lf 846770192460890148) (lf 5973401625) (lf 5973401625)) (lf 3211529)) (node (node (lf 1543675923) (lf 1135009369000722448) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 127556167467044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 882806687940509752) (lf 7315693605) (lf 7315693605)) (lf 3506497)) (node (node (lf 6789122479188201341064) (lf 8043708241229526974488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091061) (lf 6936642379230459625480) (lf 16980091061) (lf 16980091061)) (lf 1990771) (lf 10939121680)) (node (node (lf 8191210140627507527822) (lf 9150404814656219037748) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 8559955859918876213260) (lf 129207314800843) (lf 129207314800843)) (lf 16980599019) (lf 98960543318068))) (node (node (node (lf 13356032135) (lf 83565970915344) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 981902374027870294) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 1044943972181000228) (lf 53332555816989) (lf 53332555816989)) (lf 3490077)) (node (node (lf 83417800140907063963435012) (lf 117655261069328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308769138242404404) (lf 105014769680426) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16040911015) (lf 7453376421863937851452) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 12550627475) (lf 6862999529118679597084) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 6789167505832317108232) (lf 565315) (lf 565315)) (lf 1990837) (lf 819744752580083736)) (node (node (lf 1335331) (lf 1008905280094470196) (lf 1335331) (lf 1335331)) (node (lf 131405532717255) (lf 846753701665669132) (lf 131405532717255) (lf 131405532717255)) (lf 16980598973) (lf 963870386754863158)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113260637044800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 1116992771199991862) (lf 15503646887) (lf 15503646887)) (node (lf 14698602707) (lf 7231889370199221420052) (lf 14698602707) (lf 14698602707)) (lf 2023663)) (node (node (lf 13624270987) (lf 85769423388688) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 891817738707189768) (lf 29140480991253) (lf 29140480991253)) (node (lf 876645) (lf 8560136020396645777450) (lf 876645) (lf 876645)) (lf 3359023)) (node (node (lf 3691192343) (lf 6715425574329711493144) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 945863686705791044) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040943787) (lf 1062958370959065158) (lf 16040943787) (lf 16040943787)) (lf 3375481)) (node (node (lf 103914386137229) (lf 112160655933468) (lf 103914386137229) (lf 103914386137229)) (node (lf 581701) (lf 7305757404690416893960) (lf 581701) (lf 581701)) (lf 16712130743) (lf 963859940924637212))) (node (node (node (lf 872488965) (lf 13691543664) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 981902372551442496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 65426781003799) (lf 8560172037099036901396) (lf 65426781003799) (lf 65426781003799)) (lf 17249050849)) (node (node (lf 13758603405) (lf 963869282075574288) (lf 13758603405) (lf 13758603405)) (node (lf 31339772796951) (lf 105013293285396) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892515) (lf 1044932977064869938) (lf 1892515) (lf 1892515)) (lf 3391803)) (node (node (lf 31338296188949) (lf 9297996766251510611992) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738221977629) (lf 6789032397843495747592) (lf 35738221977629) (lf 35738221977629)) (lf 16980484301) (lf 3441023)) (node (node (lf 86441664369572614215221262) (lf 1008923970718318638) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 860249) (lf 74772965425160) (lf 860249) (lf 860249)) (lf 16712130745) (lf 117658683621422))) (node (node (node (lf 882786900221427845) (lf 1135026963804553306) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 61026049810447) (lf 1117015866581385312) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526963769369) (lf 846774590507466788) (lf 66526963769369) (lf 66526963769369)) (lf 3244301)) (node (node (lf 3422773267) (lf 7516717072) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 860288695038050342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241477) (lf 909828285704781880) (lf 15638241477) (lf 15638241477)) (lf 3227973)) (node (node (lf 828750302635278472) (lf 9150548914451132366872) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564735) (lf 666607517547266056) (lf 1564735) (lf 1564735)) (lf 2023667) (lf 102265520603152)) (node (node (lf 4362346525) (lf 9297996781644673400884) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871749) (lf 1062926485121433612) (lf 130305886871749) (lf 130305886871749)) (lf 16846315707) (lf 963877534721294388))) (node (node (node (lf 9739988966106397196292) (lf 83567178874896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133602945179827) (lf 1008926170815397978) (lf 133602945179827) (lf 133602945179827)) (node (lf 1826911) (lf 127550328897572) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 10182836931262867980292) (lf 123152819290128) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 882810542271004722) (lf 16711622839) (lf 16711622839)) (node (lf 9076870068535266164902) (lf 8707755018878469062716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457)) (node (node (lf 14698373275) (lf 810733702350274588) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 7231925392399170682888) (lf 1630403) (lf 1630403)) (lf 16711983285) (lf 963859940656201752)) (node (node (lf 417827) (lf 837769590544482358) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 882782498953134092) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1153060609606910140) (lf 100066497790006)))) (node (node (node (node (lf 1335429) (lf 119857706909760) (lf 1335429) (lf 1335429)) (node (lf 1908903) (lf 1135009369000771642) (lf 1908903) (lf 1908903)) (node (lf 14698569875) (lf 7231925398996240449556) (lf 14698569875) (lf 14698569875)) (lf 9445859000902036996286)) (node (node (lf 7453250302387237781643) (lf 4295344144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 860268902083624972) (lf 33538661720085) (lf 33538661720085)) (node (lf 942183) (lf 828760193877082162) (lf 942183) (lf 942183)) (lf 3195187)) (node (node (lf 5838659591) (lf 8264952076524132401176) (lf 5838659591) (lf 5838659591)) (node (lf 7010609527555859234970) (lf 1044942878508122180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 9224444023324234301610) (lf 3506553)) (node (node (lf 846764701413228684) (lf 981870488190664732) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 729159) (lf 7305793433487435923464) (lf 729159) (lf 729159)) (lf 16577781943) (lf 1008895937198424092))) (node (node (node (lf 1409392645) (lf 113260637323342) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1117015860944044096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999917328870719638) (lf 1044916484390453268) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075)) (node (node (lf 3154239495) (lf 1116991671687872528) (lf 3154239495) (lf 3154239495)) (node (lf 65424633258023) (lf 105015977410596) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990851) (lf 7305757431078695960632) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 48932092846089) (lf 1008889885857677336) (lf 48932092846089) (lf 48932092846089)) (node (lf 11658900736126696767540) (lf 7453115184498247565320) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 7449731119) (lf 10939293712)) (node (node (lf 1564833) (lf 1117015860944044078) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 1062924286098636808) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1153058410315186360) (lf 10939662382))) (node (node (node (lf 4765048839) (lf 1117015863829921888) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 8265123242996786741326) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 1044936275599491108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178773)) (node (node (lf 12013707411) (lf 117661435084816) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 891817740720455718) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 1044936275599753272) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 6107144219) (lf 1008889886931681304) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 828737101985251336) (lf 516143) (lf 516143)) (lf 16577880243) (lf 113260637044752)) (node (node (lf 6509830169) (lf 1116991671687970868) (lf 6509830169) (lf 6509830169)) (node (lf 129756131049668) (lf 6936777489418304241676) (lf 129756131049668) (lf 129756131049668)) (lf 9298289549712696230074) (lf 1008913530995081268))) (node (node (node (lf 1138699) (lf 981868287690473488) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 9298276025712291807322) (lf 133602945163411) (lf 133602945163411)) (node (lf 778319) (lf 6936777503711955402790) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 10537312403) (lf 138546787516432) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 1044940128856637490) (lf 16711622809) (lf 16711622809)) (node (lf 16712016103) (lf 1062952873400926268) (lf 16712016103) (lf 16712016103)) (lf 3195235)) (node (node (lf 18143888187405) (lf 8264961085922410414108) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259480481796) (lf 801715506637062152) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1876149) (lf 89620399128600)) (node (node (lf 1315079680977813508) (lf 981884780365217846) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 925775) (lf 1044912086343942156) (lf 925775) (lf 925775)) (lf 1007711) (lf 112162669617210)))) (node (node (node (node (lf 1335431) (lf 10939662400) (lf 1335431) (lf 1335431)) (node (lf 1908873) (lf 9298276008120105762874) (lf 1908873) (lf 1908873)) (node (lf 14161584277) (lf 6936804515414115024916) (lf 14161584277) (lf 14161584277)) (lf 8658067521)) (node (node (lf 9887580933094851559428) (lf 123151745138704) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685058227) (lf 882810539720867852) (lf 12685058227) (lf 12685058227)) (node (lf 1892581) (lf 8560136024794692288562) (lf 1892581) (lf 1892581)) (lf 3375413)) (node (node (lf 12282175639) (lf 819738699360550936) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 1044943978019749958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1639371844329750628) (lf 3375485)) (node (node (lf 270359) (lf 1134992876326748188) (lf 270359) (lf 270359)) (node (lf 5973270537) (lf 8707745983091911983112) (lf 5973270537) (lf 5973270537)) (lf 66527500640313) (lf 1135014318951071772))) (node (node (node (lf 4630683653) (lf 1008923977362178134) (lf 4630683653) (lf 4630683653)) (node (lf 15906201741) (lf 1135043453861691456) (lf 15906201741) (lf 15906201741)) (node (lf 6510288983) (lf 8707908119275567382548) (lf 6510288983) (lf 6510288983)) (lf 3293443)) (node (node (lf 113259295359110) (lf 1008906378532012048) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 111063492804644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 846777891189915704) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 963882480644571160) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 8707493781512778776584) (lf 12685107357) (lf 12685107357)) (lf 62129856946281) (lf 13691543619)) (node (node (lf 1826971) (lf 6863008549512073887796) (lf 1826971) (lf 1826971)) (node (lf 129206509478091) (lf 6936642381429482881036) (lf 129206509478091) (lf 129206509478091)) (lf 8255332411) (lf 819754092724666420))) (node (node (node (lf 13355786375) (lf 136350381572208) (lf 13355786375) (lf 13355786375)) (node (lf 63225878470707) (lf 1008919573745631310) (lf 63225878470707) (lf 63225878470707)) (node (lf 1126021967331868826) (lf 891820483057057828) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326229)) (node (node (lf 7748434236364146507923) (lf 1008919572671741968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 105014501277734) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577798375) (lf 7305793462074738245692) (lf 16577798375) (lf 16577798375)) (lf 3277139)) (node (node (lf 10537361555) (lf 1134990677303492632) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 74772696563720) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16980582643) (lf 10939662352)) (node (node (lf 10805813401) (lf 927840486801653812) (lf 10805813401) (lf 10805813401)) (node (lf 1062962225558880396) (lf 8560117989505461846028) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 14020102025499227553852) (lf 837769597188259894))) (node (node (node (lf 5033271307) (lf 1134990677302771728) (lf 5033271307) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 12818571352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827023) (lf 7453331373773036159014) (lf 1827023) (lf 1827023)) (lf 3326245)) (node (node (lf 10537345173) (lf 7895909108658213191704) (lf 10537345173) (lf 10537345173)) (node (lf 67624059232307) (lf 105015709204536) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315742763) (lf 945863679793578052) (lf 7315742763) (lf 7315742763)) (lf 3178861)) (node (node (lf 51131384569869) (lf 837755300114546716) (lf 51131384569869) (lf 51131384569869)) (node (lf 5839118407) (lf 7231952413996934955016) (lf 5839118407) (lf 5839118407)) (lf 8121147447) (lf 89620667023388)) (node (node (lf 10773348927598900822020) (lf 1135007169977516086) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583948817) (lf 882786895388770324) (lf 7583948817) (lf 7583948817)) (lf 115457138689183988937637950) (lf 981886984287633466))))) (node (node (node (node (node (lf 155655) (lf 1135009371618508858) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 1008906379606097974) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 1062930883167944724) (lf 1728595) (lf 1728595)) (lf 2056439)) (node (node (lf 11476770955) (lf 112160655245328) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 860285394489851912) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101313184) (lf 6936777505910978658346) (lf 15101313184) (lf 15101313184)) (lf 3162411)) (node (node (lf 12147925125) (lf 9297861658262689251352) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558541550665754) (lf 105015977639996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906726091) (lf 909835982286176326) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 103914386186389) (lf 1116978477548437532) (lf 103914386186389) (lf 103914386186389)) (node (lf 963883583311200390) (lf 8560117987306438590472) (lf 963883583311200390) (lf 963883583311200390)) (lf 16712130803) (lf 107212853215260))) (node (node (node (lf 1335443) (lf 138551552344128) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 981897974504865856) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426915254355) (lf 846758099980615700) (lf 65426915254355) (lf 65426915254355)) (lf 8657969217)) (node (node (lf 13758472331) (lf 837768490630152208) (lf 13758472331) (lf 13758472331)) (node (lf 846777897163571348) (lf 860290892853379092) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1925351) (lf 8560172053591711318066) (lf 1925351) (lf 1925351)) (lf 3522871)) (node (node (lf 14429642887) (lf 819738702581776408) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 129755190755416) (lf 33539064504349) (lf 33539064504349)) (lf 15906726093) (lf 3359103)) (node (node (lf 778267) (lf 102262098051118) (lf 778267) (lf 778267)) (node (lf 7047159877) (lf 909801897694150664) (lf 7047159877) (lf 7047159877)) (lf 113643749955258445145505848) (lf 13086752814))) (node (node (node (lf 10000375941) (lf 1008926174237950042) (lf 10000375941) (lf 10000375941)) (node (lf 129754989936780) (lf 1117010369023246422) (lf 129754989936780) (lf 129754989936780)) (node (lf 66526426882073) (lf 93464394285092) (lf 66526426882073) (lf 66526426882073)) (lf 3293449)) (node (node (lf 3422724115) (lf 13690732560) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 129755190755364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778560549) (lf 8560172056890246201400) (lf 6778560549) (lf 6778560549)) (lf 3522881)) (node (node (lf 720660063086346376) (lf 9150512885654113337368) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139100905971869) (lf 7231790284410349322248) (lf 139100905971869) (lf 139100905971869)) (lf 7986896947) (lf 98966985670672)) (node (node (lf 1318945) (lf 837768491032854580) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 846753699786424332) (lf 129206509461643) (lf 129206509461643)) (lf 16980599003) (lf 112162266964020))) (node (node (node (lf 7305658333200028598407) (lf 810731499300257808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319406406267060242) (lf 9150566962934502342742) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725718605853) (lf 6174736420) (lf 68725718605853) (lf 68725718605853)) (lf 3522845)) (node (node (lf 10182728842672787832836) (lf 1008926169741606928) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639157) (lf 860288695843356722) (lf 12416639157) (lf 12416639157)) (node (lf 16577781959) (lf 891816086218522684) (lf 16577781959) (lf 16577781959)) (lf 3490139)) (node (node (lf 14698111123) (lf 810733699129049116) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 6936741458422261956616) (lf 614467) (lf 614467)) (lf 16980582629) (lf 837759151089598488)) (node (node (lf 303139) (lf 9298167918430513791028) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 8560136003903971360780) (lf 113813078204559) (lf 113813078204559)) (lf 17249050861) (lf 963877534855512118)))) (node (node (node (node (lf 1106053) (lf 113262784528448) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 1008908577555349562) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309215443) (lf 765693306419363860) (lf 16309215443) (lf 16309215443)) (lf 2023615)) (node (node (lf 11476885643) (lf 1116978477548142608) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 74773166751752) (lf 33538930286629) (lf 33538930286629)) (node (lf 942181) (lf 882798991359115306) (lf 942181) (lf 942181)) (lf 3457327)) (node (node (lf 5838675991) (lf 810731500105793560) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 107764958036036) (lf 138001394393267) (lf 138001394393267)) (node (lf 16846250187) (lf 1044946171204403274) (lf 16846250187) (lf 16846250187)) (lf 3424633)) (node (node (lf 6936696433977169445004) (lf 8043708243428550230044) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5973270597) (lf 846751502642413576) (lf 5973270597) (lf 5973270597)) (lf 16577880279) (lf 963877533110681628))) (node (node (node (lf 1409359877) (lf 138552156643452) (lf 1409359877) (lf 1409359877)) (node (lf 12550758539) (lf 1008926169741606976) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215052822) (lf 8707745989688981749780) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249018081)) (node (node (lf 918820095354028164) (lf 981883680853491728) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772698647) (lf 1044940126843371540) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990891) (lf 1044932977064902706) (lf 1990891) (lf 1990891)) (lf 3440955)) (node (node (lf 31337759285257) (lf 112160387104792) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311925) (lf 6936606350433440595976) (lf 68723839311925) (lf 68723839311925)) (lf 1135037413930598604) (lf 3473791)) (node (node (lf 1319067) (lf 1008926169741606958) (lf 1319067) (lf 1319067)) (node (lf 729097) (lf 1044909887320686600) (lf 729097) (lf 729097)) (lf 17249018089) (lf 119857706909742))) (node (node (node (lf 2617319431) (lf 1135026965952036954) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 136353133035632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120901657) (lf 97862440861732) (lf 8120901657) (lf 8120901657)) (lf 3293453)) (node (node (lf 5570453523) (lf 136347495432208) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 860290894061338662) (lf 1515577) (lf 1515577)) (node (lf 1941733) (lf 8560199078488010473528) (lf 1941733) (lf 1941733)) (lf 3260741)) (node (node (lf 828750302635262088) (lf 8265123213309972791320) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 532543) (lf 666607517815701512) (lf 532543) (lf 532543)) (lf 2056435) (lf 10939269136)) (node (node (lf 6509830173) (lf 112162266153012) (lf 6509830173) (lf 6509830173)) (node (lf 112713566560397) (lf 6936723446222775697420) (lf 112713566560397) (lf 112713566560397)) (lf 16846250203) (lf 981883685752750132))) (node (node (node (lf 10268778631) (lf 112160386777104) (lf 10268778631) (lf 10268778631)) (node (lf 102816485367955) (lf 9150593986731289870426) (lf 102816485367955) (lf 102816485367955)) (node (lf 794719) (lf 129749620588580) (lf 794719) (lf 794719)) (lf 3490079)) (node (node (lf 10182836931263069331460) (lf 1117015860944044048) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136901614297241) (lf 945860937054306354) (lf 136901614297241) (lf 136901614297241)) (node (lf 1908841) (lf 909830484996472892) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 8043618171440365453450) (lf 9297969746852769595420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 7305712368694143107080) (lf 1663171) (lf 1663171)) (lf 2039989) (lf 963877532842246168)) (node (node (lf 1368227) (lf 9297996782744185028662) (lf 1368227) (lf 1368227)) (node (lf 1071978770998018190) (lf 891789697939456012) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1056887) (lf 1135007172595253302)))) (node (node (node (node (lf 1597573) (lf 119859854393408) (lf 1597573) (lf 1597573)) (node (lf 15637733513) (lf 9150566947541339553850) (lf 15637733513) (lf 15637733513)) (node (lf 133605361377491) (lf 7305712375291212873748) (lf 133605361377491) (lf 133605361377491)) (lf 8658067577)) (node (node (lf 1155085) (lf 13690585104) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608782372) (lf 105012755988492) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 942187) (lf 8560118010396182773810) (lf 942187) (lf 942187)) (lf 3227955)) (node (node (lf 5838921751) (lf 810731503327019032) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 1044942872669577284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1941613) (lf 3539321)) (node (node (lf 846763051944411276) (lf 1008892085954936860) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 860231) (lf 882780299661443080) (lf 860231) (lf 860231)) (lf 16577650871) (lf 1008913529384468508))) (node (node (node (lf 2483134469) (lf 981902377450422358) (lf 2483134469) (lf 2483134469)) (node (lf 1548459) (lf 1135030259721961536) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 1062930883168370708) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3219847)) (node (node (lf 5301985295) (lf 1135006070465789968) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258007) (lf 103360468844580) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990819) (lf 7453331383668640809016) (lf 1990819) (lf 1990819)) (lf 3178813)) (node (node (lf 84628054252200188107210772) (lf 83570400428056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11658900734477227950108) (lf 630578720528236552) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16040943823) (lf 89620667195420)) (node (node (lf 1269911) (lf 1135030259721961518) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 8707908112678497615880) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056315) (lf 136350381572142))) (node (node (node (lf 9597689991) (lf 1117015865977405536) (lf 9597689991) (lf 9597689991)) (node (lf 32439150206995) (lf 981897975981359182) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825608357357895706) (lf 103359999082532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227925)) (node (node (lf 12013723795) (lf 123158993305616) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 909832139229970470) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274535) (lf 1062950674377670712) (lf 7047274535) (lf 7047274535)) (lf 3293515)) (node (node (lf 3959644179) (lf 9150593950447406153752) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 846751500763168776) (lf 1564859) (lf 1564859)) (lf 16846315731) (lf 117658683621392)) (node (node (lf 4362346513) (lf 1135006070465888308) (lf 4362346513) (lf 4362346513)) (node (lf 112713499443340) (lf 6936804511016068513804) (lf 112713499443340) (lf 112713499443340)) (lf 2072701) (lf 98966986162228))) (node (node (node (lf 1006739467) (lf 1008889885857349648) (lf 1006739467) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 1117015860944175200) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843423) (lf 6936804525309719674918) (lf 1843423) (lf 1843423)) (lf 3227941)) (node (node (lf 12147925139) (lf 6715317487938654404632) (lf 12147925139) (lf 12147925139)) (node (lf 1116994424628740248) (lf 846777891391242296) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16712016101) (lf 891820484265033796) (lf 16712016101) (lf 16712016101)) (lf 3309923)) (node (node (lf 33537050976269) (lf 9150404801462079504412) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369609413) (lf 8560090965708674318344) (lf 15369609413) (lf 15369609413)) (lf 1135043461781422260) (lf 1116982327987077144)) (node (node (lf 1315106070263537698) (lf 1008906378532094006) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 647185) (lf 1044912086343974924) (lf 647185) (lf 647185)) (lf 974959) (lf 927843788759089210)))) (node (node (node (node (lf 1597575) (lf 13087146048) (lf 1597575) (lf 1597575)) (node (lf 15637880969) (lf 117661435084864) (lf 15637880969) (lf 15637880969)) (node (lf 1728661) (lf 828743701202665492) (lf 1728661) (lf 1728661)) (lf 8658034801)) (node (node (lf 1206973497100812292) (lf 7516569616) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170901) (lf 105012756414476) (lf 12148170901) (lf 12148170901)) (node (lf 1925349) (lf 8707709977384637136946) (lf 1925349) (lf 1925349)) (lf 3424565)) (node (node (lf 14429659287) (lf 918834389742698520) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 111063492919370) (lf 1548349) (lf 1548349)) (lf 1639378441600868458) (lf 3391869)) (node (node (lf 270351) (lf 9298275991627431346204) (lf 270351) (lf 270351)) (node (lf 7047012361) (lf 7453376393276635529224) (lf 7047012361) (lf 7047012361)) (lf 13872528070710259417176) (lf 98966985670702))) (node (node (node (lf 4630814725) (lf 117658683834454) (lf 4630814725) (lf 4630814725)) (node (lf 1548429) (lf 1008919579919646798) (lf 1548429) (lf 1548429)) (node (lf 66526963769431) (lf 801731996492808228) (lf 66526963769431) (lf 66526963769431)) (lf 3318163)) (node (node (lf 1140957193) (lf 100063074762768) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 115461539381284) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258181) (lf 8560136028093227171896) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 84122774184073) (lf 1008918476918358040) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091067) (lf 666607514057605128) (lf 16980091067) (lf 16980091067)) (lf 70926084186217) (lf 10939662403)) (node (node (lf 1237135) (lf 819754092523339828) (lf 1237135) (lf 1237135)) (node (lf 113813212455051) (lf 7231790286609372577804) (lf 113813212455051) (lf 113813212455051)) (lf 8255266875) (lf 837768497676632116))) (node (node (node (lf 11208351879) (lf 138549404860528) (lf 11208351879) (lf 11208351879)) (node (lf 92484965266054652776169490) (lf 9298167932724164952142) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1126021967331803290) (lf 107758045659172) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3424537)) (node (node (lf 1220629) (lf 113257214492688) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 1044940128051331110) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638257863) (lf 882808886963765308) (lf 15638257863) (lf 15638257863)) (lf 3342675)) (node (node (lf 10537361547) (lf 9298275989428408090648) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 74772964999176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2040051) (lf 136350381572112)) (node (node (lf 15100813469) (lf 8265105214304626065460) (lf 15100813469) (lf 15100813469)) (node (lf 129756131000460) (lf 7231970430594467725324) (lf 129756131000460) (lf 129756131000460)) (lf 14020102025499227422780) (lf 100066497396790))) (node (node (node (lf 2885902347) (lf 85764994203664) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 860264503768612872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843297) (lf 846767995585265702) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 10268876933) (lf 8043483061248158040088) (lf 10268876933) (lf 10268876933)) (node (lf 33539064422427) (lf 101161445818424) (lf 33539064422427) (lf 33539064422427)) (node (lf 8255266859) (lf 107758314258500) (lf 8255266859) (lf 8255266859)) (lf 3244397)) (node (node (lf 85835946946058649289785356) (lf 9150422815860589019164) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 7305739390291907379208) (lf 127008023109831) (lf 127008023109831)) (lf 7986896983) (lf 810737553593761820)) (node (node (lf 1368103) (lf 1117004869988712502) (lf 1368103) (lf 1368103)) (node (lf 925793) (lf 891794094777729044) (lf 925793) (lf 925793)) (lf 2105595) (lf 1008908582051905594))))) (node (node (node (node (node (lf 548871) (lf 13691543616) (lf 548871) (lf 548871)) (node (lf 10847144912192639614982) (lf 9150593966940080570422) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512451469747699730) (lf 7231871355800711905300) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056431)) (node (node (lf 13624254603) (lf 981870486713761808) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 882810539452432392) (lf 33538661834789) (lf 33538661834789)) (node (lf 140752589668512) (lf 6936804527508742930474) (lf 140752589668512) (lf 140752589668512)) (lf 3244331)) (node (node (lf 6641530511650192507012) (lf 1008889885857529880) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558541550600218) (lf 891820484734795844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906726059) (lf 108857825886278) (lf 15906726059) (lf 15906726059)) (lf 3539313)) (node (node (lf 88521223348365) (lf 1134992876326354972) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 8707691939896383438856) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130791) (lf 112161126055964))) (node (node (node (lf 1597587) (lf 117661435715670) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 113257214492736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48934106587159) (lf 8560136008302017871892) (lf 48934106587159) (lf 48934106587159)) (lf 8657838145)) (node (node (lf 10537246853) (lf 98960341893136) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 882786895388991508) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 8560181060790966075442) (lf 1990887) (lf 1990887)) (lf 3277113)) (node (node (lf 14429905047) (lf 9150404799263056248856) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 5460866824533992112136) (lf 68723570860085) (lf 68723570860085)) (lf 16980484325) (lf 3383707)) (node (node (lf 778263) (lf 7516717102) (lf 778263) (lf 778263)) (node (lf 5973254153) (lf 8560199052099731406856) (lf 5973254153) (lf 5973254153)) (lf 13872528070709319761976) (lf 13691543598))) (node (node (node (lf 13221601413) (lf 1008926176385433690) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 1135024767532761174) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967257) (lf 1044928579017981988) (lf 8120967257) (lf 8120967257)) (lf 3178765)) (node (node (lf 5570207763) (lf 113254932676624) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 860280998456541222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906709733) (lf 891813887195267128) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 828750302635278484) (lf 8043744270026546003992) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16980091037) (lf 7305577260705321746440) (lf 16980091037) (lf 16980091037)) (lf 8255332403) (lf 98960543219728)) (node (node (lf 2214830105) (lf 8264979113515059462196) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 76971719819276) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16980598971) (lf 927848737702264884))) (node (node (node (lf 1122313) (lf 819738698689216528) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 9150593984532266614870) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057693) (lf 127550328864804) (lf 68725987057693) (lf 68725987057693)) (lf 3359007)) (node (node (lf 10182836931263069331474) (lf 1117012562409111568) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107974297) (lf 860290894866645042) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577781927) (lf 891816086486958140) (lf 16577781927) (lf 16577781927)) (lf 3244381)) (node (node (lf 12550627467) (lf 918833290499489820) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 765686709618032648) (lf 680003) (lf 680003)) (lf 2072825) (lf 89620398735384)) (node (node (lf 319523) (lf 1116991671688364084) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 7453367388276404027404) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17249050813) (lf 981884785264377910)))) (node (node (node (node (lf 1138821) (lf 117658683621440) (lf 1138821) (lf 1138821)) (node (lf 1515687) (lf 102262098100282) (lf 1515687) (lf 1515687)) (node (lf 14430134419) (lf 765693306687799316) (lf 14430134419) (lf 14430134419)) (lf 1958111)) (node (node (lf 13624369291) (lf 1134992876326060048) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286613) (lf 105012488011784) (lf 33538930286613) (lf 33538930286613)) (node (lf 827459) (lf 1044928579018358826) (lf 827459) (lf 827459)) (lf 3506479)) (node (node (lf 3691175955) (lf 918833290231054360) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 107758515585092) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846250155) (lf 127550328897624) (lf 16846250155) (lf 16846250155)) (lf 3449251)) (node (node (lf 720662262378037388) (lf 8265105201110486532124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7047012421) (lf 846751502910849032) (lf 7047012421) (lf 7047012421)) (lf 16577880247) (lf 981874339434151964))) (node (node (node (lf 2483101701) (lf 1008919577168183374) (lf 2483101701) (lf 2483101701)) (node (lf 15772115115) (lf 1117012562409111616) (lf 15772115115) (lf 15772115115)) (node (lf 135804116066455) (lf 8560199058696801173524) (lf 135804116066455) (lf 135804116066455)) (lf 141304157634784)) (node (node (lf 3154255887) (lf 1008905279020367888) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508519) (lf 105014500835364) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925315) (lf 8707908135768241799218) (lf 1925315) (lf 1925315)) (lf 3473723)) (node (node (lf 48929945329673) (lf 927825091357048856) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311901) (lf 7231754255613330292744) (lf 68723839311901) (lf 68723839311901)) (lf 7584211023) (lf 3506559)) (node (node (lf 1319063) (lf 1117012562409111598) (lf 1319063) (lf 1319063)) (node (lf 860169) (lf 1062924286098604040) (lf 860169) (lf 860169)) (lf 17249018041) (lf 123156241842222))) (node (node (node (lf 2617368583) (lf 123156241973344) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 138552156323952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 846777889042399268) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 10134659219) (lf 138546787123216) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 846767995786592294) (lf 35737953558581) (lf 35737953558581)) (node (lf 15906676933) (lf 945857082723811384) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 1269787) (lf 9150566928849641881624) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 8559955857719852957704) (lf 516155) (lf 516155)) (lf 1990867) (lf 13086752784)) (node (node (lf 2214797329) (lf 1008905279020466228) (lf 2214797329) (lf 2214797329)) (node (lf 130305886871693) (lf 747674509863337996) (lf 130305886871693) (lf 130305886871693)) (lf 16846250171) (lf 981891933230809140))) (node (node (node (lf 10268778629) (lf 927825091356721168) (lf 10268778629) (lf 10268778629)) (node (lf 102816619585683) (lf 1117012562409291866) (lf 102816619585683) (lf 102816619585683)) (node (lf 778331) (lf 1062977062656868388) (lf 778331) (lf 778331)) (lf 3522847)) (node (node (lf 86321931657363) (lf 1135030259721961488) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622745) (lf 105015306551346) (lf 12416622745) (lf 12416622745)) (node (lf 8121098345) (lf 103360267747388) (lf 8121098345) (lf 8121098345)) (lf 3514795)) (node (node (lf 1286173) (lf 6863008536317934354460) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 7453286321284087955464) (lf 1728707) (lf 1728707)) (lf 2072805) (lf 1008895936929988632)) (node (node (lf 1400995) (lf 112162400370742) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 8560181039900245147660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1056863) (lf 102265520652346)))) (node (node (node (node (lf 1138823) (lf 123156241842240) (lf 1138823) (lf 1138823)) (node (lf 1515657) (lf 9298167921729048674362) (lf 1515657) (lf 1515657)) (node (lf 8929206034056095482002) (lf 801722103438393364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658067569)) (node (node (lf 15944059559947) (lf 117653515911184) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363464596172608782356) (lf 860278797688422412) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 942147) (lf 846774592386596914) (lf 942147) (lf 942147)) (lf 3277107)) (node (node (lf 10268893331) (lf 9150395792063801491480) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 1062957277017636932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68727060930661) (lf 3187075)) (node (node (lf 846764701413179532) (lf 9150593952646429409308) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 581641) (lf 882780299929878536) (lf 581641) (lf 581641)) (lf 9150697582724241866934) (lf 89620667564060))) (node (node (node (lf 4630618117) (lf 981902379597906006) (lf 4630618117) (lf 4630618117)) (node (lf 1400973) (lf 136347495825472) (lf 1400973) (lf 1400973)) (node (lf 1108007568553853078) (lf 1044916484390486036) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227907)) (node (node (lf 13892706443) (lf 100059853537296) (lf 13892706443) (lf 13892706443)) (node (lf 65424633159703) (lf 107764957872164) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929278100447367282850) (lf 7748479288848530505784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244349)) (node (node (lf 84628054252196339615170568) (lf 1116976278525181976) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685107381) (lf 630578720796672008) (lf 12685107381) (lf 12685107381)) (lf 16040911055) (lf 100066497421366)) (node (node (lf 1269903) (lf 136347495825454) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 666609713080860684) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8389615707) (lf 138549404860462))) (node (node (node (lf 10134560903) (lf 1135030262339436640) (lf 10134560903) (lf 10134560903)) (node (lf 63225878454323) (lf 9150566958536455831630) (lf 63225878454323) (lf 63225878454323)) (node (lf 1126021967331868874) (lf 103360267517988) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277077)) (node (node (lf 12013756563) (lf 13691125776) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 945860936248999974) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986798631) (lf 1044936275599786040) (lf 7986798631) (lf 7986798631)) (lf 3342667)) (node (node (lf 3959644171) (lf 9298167903037351002136) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 882780298319003656) (lf 1564855) (lf 1564855)) (lf 16846315699) (lf 119857706909712)) (node (node (lf 6509830161) (lf 112162266546228) (lf 6509830161) (lf 6509830161)) (node (lf 1062962225558880396) (lf 828739303156154380) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 68727732019261) (lf 98963563241524))) (node (node (node (lf 1812045835) (lf 83570400100368) (lf 1812045835) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 1135030259722092640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827035) (lf 828753596807315494) (lf 1827035) (lf 1827035)) (lf 3260709)) (node (node (lf 86321931657349) (lf 6862891440528599253016) (lf 86321931657349) (lf 86321931657349)) (node (lf 1531963) (lf 1004406083345154104) (lf 1531963) (lf 1531963)) (node (lf 136355080093924) (lf 8560181070686570725444) (lf 136355080093924) (lf 136355080093924)) (lf 3342691)) (node (node (lf 51129237020685) (lf 837755296893321244) (lf 51129237020685) (lf 51129237020685)) (node (lf 13758931077) (lf 8707664918298619166728) (lf 13758931077) (lf 13758931077)) (lf 2023543) (lf 1116999920173121560)) (node (node (lf 1315106069256880132) (lf 100063074844726) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7584096335) (lf 801722100888141844) (lf 7584096335) (lf 7584096335)) (lf 974943) (lf 963872585778118714)))) (node (node (node (node (lf 1204363) (lf 136350381572160) (lf 1204363) (lf 1204363)) (node (lf 127555698213000) (lf 123158993305664) (lf 127555698213000) (lf 127555698213000)) (node (lf 1613973) (lf 828743701471100948) (lf 1613973) (lf 1613973)) (lf 8658034785)) (node (node (lf 1206980094170578948) (lf 136347495284752) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12685090997) (lf 105013292859412) (lf 12685090997) (lf 12685090997)) (node (lf 1990885) (lf 7305793456577180106802) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 12282159251) (lf 7600878297068635340824) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 115461539430482) (lf 35738222026805) (lf 35738222026805)) (lf 1639378441399517284) (lf 3416479)) (node (node (lf 778273) (lf 819754091852234798) (lf 778273) (lf 778273)) (node (lf 729157) (lf 891787498916200456) (lf 729157) (lf 729157)) (lf 13872528070710259417144) (lf 100066497314862))) (node (node (node (lf 9463472261) (lf 1117010368419266646) (lf 9463472261) (lf 9463472261)) (node (lf 1941693) (lf 113263388786766) (lf 1941693) (lf 1941693)) (node (lf 53332287348761) (lf 846767993437601828) (lf 53332287348761) (lf 53332287348761)) (lf 3326211)) (node (node (lf 10035172900632860393480) (lf 1116992771199516688) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 12818513956) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 8707709980683172020280) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 88520954912905) (lf 112160387498008) (lf 88520954912905) (lf 88520954912905)) (node (lf 139100906021021) (lf 6567707497755597504520) (lf 139100906021021) (lf 139100906021021)) (lf 7584194665) (lf 89620398407696)) (node (node (lf 1564823) (lf 8264961099116549947444) (lf 1564823) (lf 1564823)) (node (lf 129207314784459) (lf 666609716570521612) (lf 129207314784459) (lf 129207314784459)) (lf 8255135803) (lf 837768491234181172))) (node (node (node (lf 13355835527) (lf 1135043456478969976) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 1117005965339525198) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956382669815962) (lf 1044942872669356068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490073)) (node (node (lf 29138736029715) (lf 1117005965339246608) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279119897) (lf 1062954526560845862) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638257831) (lf 882808887232200764) (lf 15638257831) (lf 15638257831)) (lf 3424599)) (node (node (lf 12550643867) (lf 1008892084880785436) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 1044909887320260616) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16712097973) (lf 138549404860432)) (node (node (lf 15100813465) (lf 963869283820683316) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 7305757406889440149516) (lf 1695823) (lf 1695823)) (lf 114852675792889672121417788) (lf 107214598045750))) (node (node (node (lf 5033517067) (lf 810733698323546128) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 860268901815189512) (lf 1482805) (lf 1482805)) (node (lf 6510321753) (lf 8707709970787567370278) (lf 6510321753) (lf 6510321753)) (lf 3211559)) (node (node (lf 12147957909) (lf 8264843990133075312664) (lf 12147957909) (lf 12147957909)) (node (lf 32439015923739) (lf 122607895248952) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181262891) (lf 1044942872669519940) (lf 7181262891) (lf 7181262891)) (lf 3342701)) (node (node (lf 85837127663781805736280084) (lf 9297996768450533867548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 7453313342881852227592) (lf 118211393151111) (lf 118211393151111)) (lf 7986896951) (lf 819744752848519196)) (node (node (lf 30239724199943) (lf 9150512902146787754038) (lf 30239724199943) (lf 30239724199943)) (node (lf 794641) (lf 81369766330388) (lf 794641) (lf 794641)) (lf 2105591) (lf 1008913531397734458))))))
set_option maxRecDepth 524288 in
private def p19867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd861a989d284bb0d346ae41f983ca07e20f5c1eb04b907ce0f281f2849b0d341b0422b86a609320f4c1e9045508a60f4822885770d4415d420783ce081a102c1e70409093e1a9824e876b0d941da422783d2089a0fdc1e503f509960f5826484c707ac131425f83d6097a1aec34d06b90d6e1a6835a86b30d341ac440786ce101a22ac46f08a919ae363866a8d8b1b1c36246b38d8e1aca352c6c70d4906ae37781aa8cc71bbc33146bb8dde1b92328c6ef0ca1197e377865e80171aec005467b8d7619ea327c6bb0c9d1a6635d86988c771ba431d464d8dd21932381c7050e051a36382868c8d3b1c3c34e46df8e1e1b7a380c71f0e391b8e38f86e28d571c7c35546f38e4e1bca31fc7270c7d1b8639386e08d531c9c354469f8e4e1a7a35cc7010d711a9e38086a68dcf1c2437346b78e121ada325c7090c951bc638b86f08c631c5c31846d98e2e1b622fdc72d0bf51ca639885fa8e4b1ca42fd46f78e5e17ea37ac72b0bf51bce39285fa89331bcc24c46f18de21262337c6f7093119b637a8498835719b40d5466b8cde06aa333c66b035518fe33381aa801718fc005463b8c76002a31bc637001518c6318800a9b0b0f741e34305869e0c12183c34f060d114e2378452885b11c421643b786ca0eda1d9c365076510261b38408890311b42404d7786aa35da290c4770a4135ce23a8d729adb11e46b64c0983de30226adc5591ab5355e1b68d569b07130c6a54d8183ba12226a9c34f1aa535361b48d4c9a570da46954d5588ee35521f7c47b07dd0de61b4837888af11dc22b43c986da0f221f4c47b07d10f9e23d83e687db11ec1f642c586ae0b12164c35705910b2e1ab82ca86370d5418d431586aa0c52189c355062508360f6820c84eb07c413a427983e209e220bc36f082d0e261b58388887311e421c443788f210da21ac47908690b0e1ab82c2858f0d5c163427d83e209f213bc1f104ed09ee0f8827a846707bc119438786d60e1a1c1c36b07050e161b58384878f0db41e3443188f210c2219c4790865117e23b845e88b711dc22d445988ee116222ec47708b9121623a8484890711d42414d7b85da35ea69bc4791a6d065e0f881969a8f0d5c6a34d7f899215d232ec70f0cb919a633481aa9afb129c2ba46a38e1e1a8a6bdc3570b16046c1634d1382ce344a6bcc15102fd199636386649aef171c18a4d7586ae046c161470d8e1e1c325c7cb91167205d45a74b2d965a2d365a6817902f62c9a5a6cb4d02ea2cda596cb43165a05dc5c74c7d82ba028c0c64c0986da144425b4bd198122f440ba8c7c890f11d40ef862b090d0c5e1aa83169ae7077c24344e79ae6076c0da819089c7139c271861284c307ac1304d7383b6050a322c6e90c89274e057824e8c83135c2a282b30932081c32086f686330d5418c49c386aa171c18c492782be064a48bc1e900f208aa486c90d19fe0e7467a490d87520e44684490b924e242c48689bd05c2270a486c2d505b2274a485c927122e242c16b890c9ae318142fe85b29adf185c2ee4d6d823a10d26b3c3550a9a154418d469586ca13fc34a8d6686e700dc1b94d6b835a06d40a24d6986aa15342a883149acf07a403f822a86e713041b94633898213ec1b181e900f200dc31946cf8dd21b3a6b2c1ad036a052a6b1cd3101d1196637486588cb71aec32d4d61894a129c2e94d5f8a620d4c057824c9abb186c1ae4691898613ec0f480791a9608a434b8670829b1c5c3484149829206bc0a64d5b81b2105a15cc351057109ce0148d2504e60b1a345c6bd0cc31c9c34545c38e3e19822e0c5c30b8212da6acc5090a71355e04383c69aab1724208845a8ddb1bbc3764d538b7e05641824d4d80920de20cbc55901b209e20cac195035a065a38cc4991a9a147a0fcc4bf03f1190e38c86429aa318f433a4d4f805602f404e4d4d8df61c5c37841f583ca07d26a5c1e5006a07ea6a4c36306e5350e27d851a8dfb076c0a3463d8e121bf225cc38f198507de62884d1198600f40f284b90c7a07da364c6fb0a351a1633c8d148c7b19e431e86cf18a21344661803d1a8518ce11586850c661b241b94d478b2a049c1634d3d810634f26a2c3a119a5350e1b184b906e535061d083a319a634fe10d8b808da71b4c38b86709a7b005c007808100e234ee09f813d038534e606380ea9a6f165409384349a6b07340d584810cce1c9c3754d3381d634c633b86578e02195a697c6d30e2e191a696c5a90b5a184a695c04706f134a60bb80a09a3f1694389c65f0dde1c4a290c5c508b5122623a84888a3b1484245851c8df313e428f40cf81a2033c0e1468383e20a7468f43eb88f60faa320c6410d051b6e38b86d28d2f1c5c34246398c721b6a31ac6350df11a4e31c86968cff19fc38c86928d2b0ed434a86888dab1c6433f46958c7a1b5233ec7170cf91a1e34a87090d0d349e090812500513496091811f0051348e08c8117005134862e2816108b527e635487270e350d7e1a6835e924f249c4fc82df05a6246a4fcc92713f20b4449b492785ba0b3c16d89269a3f034c2a882789a3b06bc0da8192887f2504525843f1489346e0d881b7032534661c783a9074a2e7a68bc3ab19c134560f281f69a27180c2fe822d06312ede65e853f197d2ca65948d13005600bc5db4d1396522cf401a8b26965300b401980391651) (ReplayFast.packedGroup 6 0xd5c71ec55104f92b6e03c807b15c22b6c5844e3b9c7612fc25e8ab69c772c4c2628ac29c7312942964e238c6a13c2389c10d1be61c4c09a4e21895a15d213ac27704ea129c00c820c9c3b0d541ab8e2915d5021604282329be301e404e4d57894a083256fc67b1a292b6e1aa8ad98a220244119443f887e29046f8893a95af084c03944ff89fe0ed256ac94115a32b444fe443f884610fc21e844512792b4616a82d91445219e43382d710d52b3632186731a2907e6062828b03f12b2e31d867895930d5c557c4e900c60832121c5051aad01ce0398ad10486388a54bc4c303f6354437c4073955e00f4262807304fe38ba541c6710cf219d436d864d0c7a0ed404e83fb0a3529a603d86e78cf21956326809e88d3016c1c4424395b62b24557803900e609fc1218a830caa19e432c80eb01d205e409684688cab2abc039827f1c1d11a6566829f1595090e557803900e609fc1218ad1098a11a433c81fa88d32abc26280391c39090e5648aaf007201cc13f81bf0c1206e430684d10ada15c420c8ad915ae116c21a846902f2090c5668adf053e130c56581311c4111a60218ac9155e00e4039827f01d6195432b86e70cee0de454b8ad508a229a42344a97955e01cc13f83cd07962a5c6c18ade9c6f03ac70dc6570cee383a121c17702f22b341218a969593031c0628ad7159215661aa835701b303642ac827c9a6314142964add80860de2563c63d0a310f461e883788d0f000400181e90d0e098a550ca3705b227da4e5c321139525b603c809e92cb0be4488c4fb122d01ce5578e2b159224441458283050e2a845658acd12ca16c456e84bf12da062c54b80351a2a01cc325867492db0d5470d407386aa05bc0c58a97013e01cc03c807b158e2b54288823292cb38ac564891105162a841418acb06ae0bd40a08a8315b225941d38ad092cb38ac56489110516388a488c911043234c24b1c96512c60c8c4b64d319a622a0c56e83b115b134c610b891083f303a469881f8922324447188e3315a138d601c8e209c6706fc0d9841f028d38c6262803d1c5f07ec712c6791c3b1b3c6a44ad389ba0e22488cacb037e0d5c306890b1c4a38bc2798ad912222b4426283a7071a07ec5418ad30cf2016c1c48659086a387420e8aa09c3b387448cc13101d1244656c83571216182430181b30372107c2b3841915422b6c244845b0262244c4888461123138be1ab8acb121638b6301860d0b65389601e80391c4938ae1aa83571c53154413b4e2782de0d22712cad11c47107c5504e2181d2387e32b867703f538761aa83570182031413a8ac89c37159c1a44e19865a097270bc34f0b721bca70ac323022a160c12982cf0572097434f86bc9c271b1439445538aae154a708c5b90bbd383e01c81f29c1b1344695459d8af211042ce4e0b83620faa704c5070a59381e0b585d108b538163168d809c0705442dc83049c03164c1654dff8c5a12226fecd25005209a41634a6784da0c5a4a4ca6712aa11044a44a67888611345334dfb8892111c4814df982f205ec5df4a69888e10ec532846114d1252e224894a9bef049c21c4df588c224124a5c4470876252a6f9c5790b4137c6225843e9bdf0744196861b05b60d7252fc35502be070a46fc8df07ea100452f48df91e20fcc46f4dab80d236aa398c0b70e61373e08a8dce93870cfc4e1472783b21c9a6f6c8d91496100c5264deb859e22fa6f4c1d51abe189433086bd049903f607880fd0051379e20584349bb7376c0b282749bcb13342ba4de3809a081a6f0c4130841376e0cb8ddb04ed377e07081c702fd37762db85de9b8337040bf4ddb8aae116a6ecc04100e1249e055833b124d375608a8dd49baf047421b4dd588e20d3c2c1825305721a943944dcd9b9a102c302845a9ba70dbc1b684589ba3057c0c84dcf8b060ae26e6c40b08b210d41e08d268e2f1c5c0a5814901fa348a38bc06d00de348c38b4dcb8032041a6e3c3b91b8d372608a85830e09371e2fe860108ba37160db83ea9b8719940c04dc18cc61ac2333c65d0ccd36fe0db845c9b7b07742424d878b9e08bc18c49e789ca0e222e2c5c51b0d22ce459840113cd36ee1dc8485090606b42fe845c884f1aec0a985b70356109c2294db98236051a6dbc161032536d620e845a9b670d7c0c086630d8536c631584829b5f18ac6c04d9782a2365a6d6c15b02ba00a26cbc3291b2d36ae08581389387057c4e14da983b603ec0a34da782b603cc0c84da5883e0f6a6d1c5ff0c0a17aa6d0c64f0dfd367e11982449b3b163430945538aa6184a299c5330455366e02d80709b3318ac2444d8d865e36326cbc5b9060d03de38086be81df03dc07780289b2b0d7432f81389b273494164445f8ba2117a334c11b058d170e2e186688ccb19943914d91836206f40a24d8f82360b226c6c61b06bd362e27483889b13054c23284558b6e11526c3c3b908b935762618d359b0634a66a8851e93a7076c07d818e8e630ef4049472f8c1610da396c1cb0e5718941af47278c4e0d7a383c23f047a0f72366c6c50e0d197e32f86c28c7318e4366471f8b6e114a38ec0eb0012027a38bc0290e1f03c40a3470980aa015c0e1470583561bda377c1270b2a34dc20682cb01b209ea374c0d90ab209ea139c35704e51b962368d348c83079c32046c7806634a234ac07f0d29)) (q (ReplayFast.packedGroup 6 0x1774332c66502fd3a560868d949d27007c00c80ba9d23099c6a34127824e0b2a747c05b07d13a360d6845a9a930b8416a8a0a9a3306d41654c5b82163972486c90d1a31199e1d4839d18b5197e01e8d48826b199c09a413783a20384195865f026d3a2e09382c89d1322c41fa89da867f0cfc2f54ac7958e19d2743cc33051632aa73ac0d71ce937c60e586e3865e0972369c6e30d7d1a1601a86851be104ee09d8b4e876f1b4c1db413b85162dd209bc13b033604da742c8b107f2278a741c8b705a6229a740c6211b2939fe49a82df146d36560e88d949cfb010c0384e7b80ae10e273cc16b063539de5ad83af18cd347e2bd8d1f1b5534665d68d19172939d6185827a9ce718542d04e718af6042c3824e6b801e39aa016c02d16ad10b61bd842c9cdf034c13c4e6d819e041a2d2c57b0b4939ae00b80709cd3035413c4e6780b60e1a566c02f1599194e2a48652956700d45594693806a1a4a389c4450e2509ce25982729ab701e46ad4139888204e2050c02b014107e601c81f89b57073c6d54a3d89b228f272bc0351a292a6625d8a989c07048c72b4abb82362aea6dbc3291c0536360e58d8c9a4307746db437386c60dca23bc4771a4139967328e67100a0c843cc4e6786460cbc3c04e658fde208c1948782845301e427d82289cc70ef405b83e89cc3136426d86129cbf132c6954e5d8af60ae272dc40b02c3058422d4b4796b22df41488b4694b712a425084f691d723ac1d1839719e923ae5cf838b172923760da81af031d236e46e88db07ea100452d48db91ba236c1f988ea9cb314241e44a3d8a02131c25b48dd87fe0ff41f888dc80bf017c0e148d59cb223541fa8a3c9cb30ffc1f888d0949329241ff83fd11ad292646a84011491395e10482c8989b313460b828717fd313614982891899395672b8e591caa0e545cc4e599cb2395e1d18e569cb339545c94aa3818a2a8a72bc3af072e33da72ac3a107162e82566cacd00d51db62a9827a8ed71dac3b684b69ca7072c0ea81d110c1187e21e861e9ca30c7c1908968852f094c14b4e4f8a6a12da726c1cd0301392e16b82d512a9187e30f8df29c930a6413c44178a9e105a723c0c71c6939162a88574954700e45514e3f805e2ac2552c03915492466063891881d300e407443d1899e011c1e84e2f85b638ae09a865f8cbe0d72538ca71133537de27d851b897e37dc33a863d0a3529c6538846314ed387e069810684bf053412f420589aa01341024df7806a2ac26fac43b14c9193e069827a81371b5c327809a9a9712fc6a54db388a212f26c5c55101a60a7413d4d5b82f6027a6a8c03f00e10ece27c8451076534ce048851107912c4613f85d506912b262a8827a81ef03dc2ed40e39c3e038a4abc4c31591254616382c904d6082c25b48fd91fa255c4a6846712a1255e231846512ad14ce05a85328c970274325863695e318941ad4ae781ee1772572c36f1ab50e1602d8384827315e4086862105c20934360865d0dbe1c3409c8ac5885a0e742d24ac18ba205ac18c4929865e0ca44944abd80c6362a47ec8fd1bea23fa55dc2e905912ae635583049507130c68a46858c9a1a1236cc07b09f22a0a204c0c702ee11444b684090db2191a559cd331b052ac625f8d14954b0a4c0ba8aa39a6607ea1e3c511078d028605e80a0953f01ec04e4a9989f2146e29f851a952b01ec27c83b48d6f13546f146939ac6360a343c5951bed196e0fd83350d6e19d2329c0cd050e098c32981fa891b1a1c24681f50ce21a5c0a6865a8d0f097c34386930cee07ca549c4c5159118e631c8d4893d71b54339465b84be07ac24a800903d1123e07580530cb627ac2478e31050e0a2c552448f898a00f45518ae7052607ec33c8659091e15b454a8aa30c0606cc0dc80ed0252064457784891bf6265e2268996891f2a541ab80ed152604a4572848f05e92a560bc8af0843b051410e8146952703b40988aee93db131401e81fa93d703ac32d8053047a2a64549828b1c611c56310835d0da3108c2d0465b81d6014c32d823d1535196e5758aa90516383c5818aeb1552031414580391621194e0a686708a0f072c6d944bd819a1524204448f8b622bbc1d28af2889f002413144238d8a1c52075c0eb156d101e151834884870d541ab89eb13da0cbc4b740eb873e2afa042c49304c1014e2838053156e38ac13f829d053634e454f8ab300763524368865b01d5014e283855906aa0d5c55b855104fa09dc14e80c1157a2a7c01d84bd09821234247807303ce0d541ab855104fa09dc00c827f05362acc5618a95158a021455880eb0ca61b6420384090846113c1218abb00fe18c40298ad3157103ae07581791581141e1288507098a387413f829b053a2c0c55480391a72383c588c6790cb22c4407545078a0e00f46a88e2e9c4b129c24f84f69aa30d541ab827f1c5134e60608e3e9637131c27b4adf86aa0d5c2a8829904ed141e56f825115362aa42838b1b047a2c0a58dc0390ab22c2c0fd86790cb234e4588c17916212b7e1ab868295af004400c8070959300f47128d148a0f09fc70e4243879e090a042c3550a0e0212548cd510a352a2e28d8adf0dfd01ce5488395152201cc1088ac9075e2a2a548c07304222b5c5488ad700e62b241cb8b1a8d131a24721c64d12d92a5e2ec8a969c830be45704e3f86aa) (ReplayFast.packedGroup 6 0xb5c490493192620b644f94a8d962a086c54443c388da0f0c241846f1e250f0e1e18a8d08163c62546c4831e45290626884c916290f0e241846d08e220e441d846f14c22a34520841107723c6420c83d3099a393c6e283c29483120c238846d148136fe266852c951b11bc236847114c22a34237846d08e2298478c8dbf0832137458a43c38b9212dc1e1845c9ac7383c01c80c51ac5251e237847114560b844a34b238e461b141af4423849a108c2cf4b199dc228c258acb2316292c3e2ff8f1f1bcd16362e48415077e12da20ac4150b1a04921dfc3bf08ad2c1e5838b0f07162c62583c393073e2c1a546c3b914812a265448b0f07462a32544c3ad073e2a22791c3b91491347e16c8d1e9e4310d478fc1af09093c760d784370bfe120a78dc46f08da3c4a6dfc3e707d2181c6df4f1988ae11643038dc488bf05ac22f45c98b92173425b4f178cf62a0a78acea509ee13741f64f1394d610044724f118c5a120a787c04701593c3627d8d2896470e841cf8b22962b2c541d58b0e9e1300fc7844f0b810e00a2040c081010e0faa784c08701593c1e34b807d03d20554318406b9dfa0d7c0e8806a9e0b1524130425f855207cc2468671092a097a781c3570b16184a68fc44d1a3d0f1e04883c6870f018c1c34e0b9c16121274fc1df0909199e78186671d3d0e1e27483869e072d7c5ab838f16b115562c884368873163430985550871037e03580df1c1d152e2a6854b0c2510462e4841095ff171c18d4afb95fe2bec0e145858b0e161425b4d2f85da363a282ca9f1a5e2a5209bc2db026d0f2628283c89e0313943094eff9cc213da744cd6b031d22a6744840107e622a220bc41708413bf60ea835e81c700e40714ed789ba13da216c579088210b2350c19b03321a8215cc6c10d7a1a8c3548ed705713bee10782ca9de70ba433440ed83be37fa073c0ed0006039a565c1e5009a2b2c0f94ec586d63bca533c09115b2299c014499b8646266a50bca171d893be64c08a3508ca28b277bca6b14ee11944ca4ed5839e3b52756c58d1d59316e16c8c5a8b4f16342d34e8b8b2a3a2a213c46f084d37366e98dcc9cf7016c73d4ef58bd20a92779c4e1096d3bc667883a119b93bbe0da845a8a83150477246cd875e334a2a0c6cd0a8104e60e8813889ff01fc27f491f85ae247a776cd11075e2eba775c4c30976319a6acc3e31ab13ba601c8b449dcf130c0fd4e4b85c224f24f8c2d913e125d6672839519e123d647a89749c571884715824c91eb0b8447a476f83b207443b74a1b9c96286c17089229dcb18941264ee3886e252248ec2d705c22472770ca0505aa254a2a0c6250a8125461728ea712a13b7e1d78b349dbb13bc2a04a17942e0c8c1978978942f285c19089988ccb16e40a886649db716dc0a9846508a5199633285de92eb25d416a89029437392c503499d933a0c8c197897c933b26741908a1a9d47133472248cf8b4e3a8a359c881119d1a960da81bd0126348a350c6a11cb90d3e1a7857b05a6094c39486a50d663b6672e8ed783420c12486c44d121938ae21185a29b5711346d54e19919e0cc44534d9784a61c943558db6941f0cb45074ab982060652460c4451c552206440888306522302350cab90d4127e64fc8d96930f0c94193898691030c8c19788809be718540ea82dd1c32108c6f94ed583a2071c4414ed38a0214b2741c337063137ae60d8c910516313a507c327141d23366f58e83119a0b7c4354e8385b60b7443c4deb9166229c1708864917f22fc74188cc917f22fc16e82d7114522fe6f588b2916f100c5104867917e219c17082d9116d22fe466887905aa22fa768ced1065a0cbc43f4ed1911e0cac45a48e1835a12221f8c3f111c13b3e009802101593b362ec83349d972fb41ce8bf29d9306bc16448f591f20b5c47a4ec797fe00d45df4a83806a2a0a25cccc70972334a1aec62106b93b164c08a0d065228d24c1c55104f1183e30789d1141e0c944c14d49924a0b5c49a4aa19a922a82761c40f08692e7e76183af072a2e7a761cbad072e3422760ce031bf93a1e7438c669d5711c47554ebd866228ea73fce7f13a13a6600d8017001a08246928064947328e44c18329141d252e74c893c9293252c4a442739c0609ca2f6cea10bd925fe18f832b065a25fa715c10d1c553aee75d8ebd10a93aee2238eba9d7f10ec4c84ebd887620fa75dc44110753ae62638ea49d6f0cac196899c8c1f183c4b583211391183e195831f12f5057630886070c1e18040ae4083810602040e14dcf84a6373a0aec4e30419056e0ed80f905de139c0c8806f00da056c0ae802903e20a9275ac4210a9e15d26b3cd670ae939e60f781f1102639e43f74e119d4e1f72562c2e1158927e64fc8e109d67042416546e588c6054c3724eb1835e0b1a6cac0ff05de052229cc4a7095a14e2562c10d0af211340e88621065e09746ca86c10dbe1c345624eaf85b622ca756c40d08693aae2bc8e16882310441dc84569d5301140834ea783da07c41624dc19b6e0ca40a88dc09d4b136427b4e4f8a6e393a751cea1096d38ae0e88e2a8b4b13bc2d24e2b81c20cac7154125886a10c409283869d430dbc1b584308b4b0b5c2d24e9f98c60e4462f45ed9a4e10da2d3c40d1ad9168e2d385ed0b453a7605d81c29d3707344414e99889a292a74bc5b702a6))) (q (q (ReplayFast.packedGroup 6 0x119428341a7864e069a0c9c24103250bf62c585b285f72024403802885c70844745426184c23abc4a0426185ba0b84487425f819a3c12121c4bf03e9089e27984f5096d08760f7824483f30f541e483dc83d712ac25184f682e712c4251852c8257129424e84f6819309a4161406b806a07cc33c864d0ce21a5c11482ff0602091c03582b30562027c27d84c3006a07cc33a863d0cf219346ae809d0392350c0d586170ded01ae27d84c3006a07cc33c864d013e34d4003c03503e619c434b8229048e13ec26186750c7a053433e867b03ce1a146a181c90c2e01ac103800700a21504337406b8926135c13086f7019206aa002c06b160608d4570823f162e13ec11e8a9b15b62adc002827f1b0619c434b81e90cea18f433b86a7029a01cc34882470492130c01a834303ce29e41a5835705360a8c14f8aeb15522be417f8301018a0aa413084970a8a18c402881eb02e604ac07141eb83561b0c37b81eb13f61cac28c41eb8c361854171406b800a09fc55b807306aa01ac5708ad9047208dc5848b17153613e42618d8315b600d469a86790baa193425d809f155205bc19482a1053a090c23a8af880d7001413f8ab706aa0d5c03582f915d603640298b0b006a2b7c6c58af9155207cc33c865912322c32035c35706aa01ac57580d916160d9c55b8053006a2b6c002827f00e6079c0f986710cf21a5c11381eb03fe18ec0608e3c83d7014c002829d012a0c741aa81b303720d5c554818d02ea25ba035c00504fe2adc039806b03d62be415481f5091612320f5c06b156e07ac01781f883d7001413f81f3156d01ae002827f156e01cc338814d03d601ac57c41eb8552097c00181ea80d719c40358697000a245c150848e80d719c40a6800504fe125413180c505422aa2002cab700e6079c53c835506960d5c70e800500d62c0c14389a1137627143df82a905660ac40ff8af90432085c71d8a87114a27240fa802f03aa02bc77285311bd2189433886c30d7a06ac37984fd1e0d01ae0028ab7046a08f411f8ae115362c5c027c9110d2e19c454140059c3a2adc1aa804f153600d40028287160608d411f8ae1162e130c54186790cea193431e806b069217541e1406b846a2b8455b803502de25b2027c237047a14ea002ce1d156e0d5400282f915c22b6411c823716122c5c54d84f90986360c56d8d350cf20ca432a4005809e0d5c1a5807314f22adc70e800515f2079c5818235047a08fc5708a9b162e0c0456d8d830d2219c433c82490c8a087415981ff0c621f0c10c821716262a1c3eb853d1c2601aa10ecab7047a2a6c56d807306ae1eec56581f9842e2a1a027c04f1c3a033420e8b0a800b0aa40f9899f137a19c433e814d114627040ea80af0a6218940fc8261000a05540648207035619ac26b86c30e520bec77e41f9815e075424985bb0a8a081c2fd86f30e52014410e404f9c3a2adc03981e714f20d2c1ab8aa9091e031456d81f915f20aa4707899f137a1eec3388631029a014402788a3138209840ea85310c4a16ec2a286f30bf61ca410ec6bd0d1a19ac77e82fd045507e670e8aa9156e167c10e85b103f22c4a10ece1d1552031455b81bf03660d5c17a821d1c7638d22cfc48f15b6387455480c5156e01cc10b8a87159601a43a345418a8a1c1229dce41160512ee0198175013d11ee2618a91150511d61548aea878713ec28f434f88ea11ec46d42b9899e34c214ac3cd1e1d069e16982530af616e430a83c30d361c2c38d8297052a39cc2cf85db0976069c3568db7060a055401c8d150cf2196422680e4834f16e430a825305a60f0c38d85db0af61c2c2cf8e730572150412e86a318b639740d3834f0a76111c5188e9f126916360ef81468a830b4c12986a087871a7c3548ed8835315a42ae84b6833f13741c140f787862a3407b8485035a10642a040f788e606a423783c3144a17cc0cf85ef1d3e36f42418943131a18b43158a5714aa03dc52c454188b617f4241446b836a3552211c40b1dde379a1e2c03f1e150f0e546846d035211cc5208831105e11c4528846f14a6235420583770b1a37342c881b51bcd0dfe0ed8144842b370c2ee41a9842a29241e18dc703510d764ca8401111108560d48dbb078618ac238821506fe290c50e8a470be6067c2f784711d3e36f449d898901ef0b84197842301ee0d721bfc215035236ec1e1862d08e2291210ac1a9161e0f0a0d4c3c30bfe11bc0d48541059a0dfc1e28e9f08d6248458a8a89042a3a2a1e2ce9f128d0dfe236846f078606a42a08a41108a211c2388a61059a18042ff85a1129a04746eb8d6d06fa0dfc20e840f119e051c0a481b100de0fac1e280288b4311b423782e1145915062a081a908de11b42d08a2d084629aa2d0c1a90b421c4438185410bf211bc2f7846d1dba29aa2d0c5f70bde16841d5859e8a8306a42fc846f033e11c43578a2b14c6108c27785408d5f0f0c0d485990bfe29042358b07162a0df427b446b88323c82211c5f7033e17bc29f842283530f0c78d846b059a239c2fc85f308de06940d4862d0c5629cc5178e9f129e0b6c16a88b31406351c7458e9104a207f450a89af06460c14357868d049d239e237847108da29843168a6488d7239c1e186030c0217f4237846b08da29b469685af16020eac57e48e7878611bc3168a6f0802239a490c93105c2) (ReplayFast.packedGroup 6 0xa8c6508cdd097a152406686dd0d3219ec13181f303ea0be401a84c3191a2fa411d8d0087c30da41b58cfd1a0e0e3c1f08d0e885315642a24427890e03b42ba44259c0a15d21f0c21b03350f2601784c31515066e1b4836b11d502b613382c5058618141e44023833620941f08819084a008c00a84271b5e02b2213c19b104a0f8440c862b084a00741b4836b084e35cc32a87691aa2208452d890c884f02ac212c68903362094295880887c31d3c201881c84a31094229419b83361e141b4836d101202ac1ea419b833607243a7419b83360f8441086150896202421e87a506a618242158819085a1c943558db704a21ca40a8869b06da0dbc33584811022043408a87690fbe109c40a84570c0a3bca213c7a506a60f8441086090c2a112c404843d0856206421687290336054434d866b0902204437b86bb06d6119422984270852341a216c46f08e620546dd880c833716c40e38769033617bc408419b8b62066c22a83e11042185421e87a506a6112c304836f06da1fc422f881508de1bd436f842c8b63112c1b7836d0fe2117c40a815307c2208430a86090f4a0d4c21e846f0e5210ac40c869b0cd61204408810d1d3e1da2240c1090d0d11561b7836d0fe2117c40a846502a6112c1f088210c2a18243d28353087a11bc37b86bb08aa17ec346881d0e9e1a546af444b86da0dbc2dc85b0885710f41f088210c2a18243d2835306da0dbc23681cd08ce10ac24086eb0dda1bdc70b85b0887b1a7c3d2442b887a112c40885ef0ed10f8634d86911032186423383e1102a16dc2fb81530c5220440e6846d0f4a0d4c24086e50dd61b84229842b0de61a7e298881c8d371e94057874e87c31a4440c836b06da0dbc22f84571ba6181c0db83ef101a15b43f8832908ce05bc2ea836b06da0d2467383e119d91a460b786558c5a35cc33746458c8a19543cd468986d20db41ed88088b87042c1a885c31bbd1a1e1b5836f086517ce25984a106d20dbc2f984208cab195442c466f804e0da400a836f084215b4083465588c62132322c64508ca119c42346458f2a11843c846298b123a82304c36b06de15ec2bc87df0d0e20422fbc36f088e112421d88210ed2079c40845f3820615d22f7c36b06de047421945b18fe216dc22f88148b4306d40d781908b3f2b2437480d70a4116561768db88acb076c52f4559865e01aa2a2c06b12fe272a2a0c2c90a7713942ca84688a3334ec0c7450789ca162423445018a02140c30944fd81063a7227ac5290a4a12da24fc3410329127631485b2892f28e424b897b065e286224bc32113350dc624e8e2086970d2c1b882d505a2274224acad9066e299a247c5891d85113e30586010b65101e2ad8565096d0dc648a82cf12690d8e1988a128697270449282db13ed095e2c582ca84ab0be422781e884532f240bb8c0284071ba46a341e7823a162421a41278b2a049a0c0c6891221027e274820f1a8e083203cc58b1a5d014e190872c806f05441948180800f001c582809f157e00dc01a81e715c601e43738abf00a62a0c59241e7800e08d45824053800e014a01bc007160a00dc11f8b24806f001c5828037013f08f454e4037957e130c01b8355000e2c140b78349013e17540c5c51f1e2e1bfa04fc35509f613e45718ad91639001e0d981b9063a001c5558191013e05e4590409f8316027c18e80370c12180c2f5852b12cd062e0038aab05262afa04fc00715560c7401b8355036606e4590819102f201ae4b1897f130e25da01bc03715de01ac14e8aaa80d72afc01b8aef0ab22c7c590806b160a05e4063827f007238da035c03705362bba01bcabf000e2c840d98603091200dc582806b15c60be4128807306aa06e41ab8aab054a06440bc82cd12ee25bc4bc82b303b2189c178824d0da225f2003c007083e0012035c06b006a08dc54e406b86aa2b6458e8239164a00dc582827f152e2c8201bc23f164a08d45718abf04fe08f454e8d830ce21a5c53d8073069601e43488911049201aa003c007164a08fc5828abf006e2bbc1438e3080a708fc582403786e2014c262835506ae362c2a88aab04ee34e414d8aa51609001e1aa8357000e2bbc2a88abf04ee09fc7184007957e001c04a849515c613041b8803d091e00dc0fd86770d72027c0b7818b160a2c8417c8ecc813f125457184c1007a00dc0fd86750c7a001c04a8371091e0f0c2ea809f160a0be424b409f86aa101a01bc007012a0dc4247849515c600f4260835504fe0a1c582818b069217547868d14800f125457184fb09820d8c0398a9d006e01e455f800702de25b4323864d0d2e19e4488822903ce07ea003c49515c62a7455f849f160a01e401b84fb09820d8c53d8073037e0d540e0834b036606e427a8697122208a417f83010492079c6c18d350cf217543268349013e0a7c57d82a9000d079e0f3825704aa1bc4101863089eb0d5433886fb03f62c441e1449f92ca0a1c34b86711b05125624a803d157d125611a8b0506aa2b6458e84c1092a08dc54e8abf00f613e41438d831a6a19e4326809f0652125e20e8653163d125611a8b0506aa2b6458e837115560a2424a8095091d12562608a9d00f605d404f864d0cf207ec55f4493812a14541ec448d84a6324223cc4791b39104e24f852c82cb0594209845888eb2a844ac43c9836a0c5a1b3c61b02a6)) (q (ReplayFast.packedGroup 6 0x40c0f882a501fe0372297c61b1dfa36343a042578fda14bc12b877e81bb02fc0f882a501ba09fc729856d083e12c430d835f0d7e1c042a285df0a5e152429d87648bbf0b5416b87748a8b313c7188cb08a7707c40f681270a921fdc40182e10e2514be3bf87db095210f43f344b1804e21743af88050ef2217c05785490a8a1fb205fc0bf052f2174200875e817f0bdc0f882a5017e040c73242158156201a05fc0bf1036185c01385310e9a02bc2dc81f1054a03741a981ef052e1e0c258843302a2100c40b856d01fe207c3b3852f0a2a091404a821508ca204c2f780f71ce114be30b866508ca204c1fd8dbb101502fe0f882a501ba186c191853b017e1c8c3628efd06be1d040e880f90e7d02fe0f882a501ba14ec191861b0b7207bc2ed8515048a040c3a087970a2e075404a80270646186c3a080f70f2e14c405787350b720d7c36186bd0ca2198435485df017e1e3c127804d1c2e0564182852f060d177e25887410f2e177c6dd83fb0f1114ee191861b0b7207bc0e58d8d02a21b0c35f86630e0205f429d85da8c13009c0f881e303da07bc1298c85189631cc64d830516d208940ff8e3f005e3c1c338429783e20a5a2fbc02f15951236167848c8be712d4251827f0ae907160e2815f065a0cbc3be425d83e207b412e45ef83e207b43ee82e51c220b0c1528605036a36d20e9c76f102e074c3b345df8f2616c63a084030f2d16963c080ab0fe515663ee832f0efd15260f881ed03de0c5418986051a31151630e80270a620d4c0f881ef087a0c54189884b0b6a053c2378e708a77145404a82448a5f089432044b1894612c40f7852d1d9e0912259c109058512be2bb8e1689430c0415882b30e0911ce2bb82ca884b1e4c19087fc869b1d343a583210e810ce61fa84011065087625a84a3084907163e087d906461ef2013c7a3038a1edc013832f06461dec0af87a0804f1ecc0e2821d0f6e1e8c31280270ef6057c1a087a1094216e42ed87230d8a2bc40f882cd052f040c1524027838a1edc3d180270f5a095c25440278f461ecc0e2821d0f6e189421e87a10b72009c19c42578e461b146c64027887a1e842dc87a3039618941a684670f5e1e9c6dd856d0f521ed4239852f004e1e7c2bd82d70de61af437140278f460d340f881ed024e1eac2bc86f30d7a37c401382cd1aea1d8210ec7b70f4612d40f884a303da1e742ba832d052e1ebc3168e050ef6072c10e86bd0d7e1aa438084a90f5a10f43d084891b6e094c0d782570f3d12a6232830884bb0bac11d421d8f460cb40f881ed04ba37bc16682cf0ec235d43cf415f83e207bc19d815e838b1ecc0e2821d0bce1224259421d8a761ecc3a1877b0f4e1e8c25486251dfa1b0c33181f103de35dc3d08151039614ac10e809502fa12bc3b08403090e1eba29dc3470f4e12f629580ab043912a63d181f103de0c746bb84a90f4107163d981c509670a5c3d744a9863e12a214bc4030e8507160f881ef035a2bfc3d081af038a1e8c3d9862503da077c0ee87610ef6054419080530d821b0c34e8663095e05f404a87a70a5609141a1879d05b60a5c3cf812705860bac3d588c10f6912be07084a98ae21e72250c1ef0a2a091405587a6887b05ac21e4481889a169222fc53b1b1d11562c384ea88a723ac1cf8452863708d418d4453875a0e4c5c9445186522752225c1cd03960724464443d83e207bc2e8831a8867072c0e4874c885b009400987c505f6209c3f9882d1c2a1f82213c4670bbd0f861f08b89073a33821f0c391071e2e421c5c39d19810dee5be838f17090dbe1c883a919910db62c582c886d713bc68f436983a23b9219ccae71b19098e19b82670549094619c8dd0804f0b846f84023865235e200ec0ab093d005600e836b06de005475084330bfe06bc244837a802b00541b4842701da21441b48015084e03b42b388590ada1f4c1f080230f2a098c23884b3004e0db41b7838b0c2e094422f84570ffe09ec2da8d7b0fd2160c6cb425186d2005421380ed0ace216430b838b00461e542b687d306620f8413184710c8a211c0a985b71ade1c8438d86bb04a21bca1b4c43b04c7008c00a836906da0dbc3c6842101ba03fc3e582631076073421385671086119c30c83311d2e20dc22f87f91b1637046bd82530fc9109e00a8ebb04c70dbc1b4842101fe12cc2508426804700541b4836f01f6108200ac43d085a20ec00a8daf1c0a17ca00ac43d085a008c25784a9094212cc3b5802706d200541b6836f0f1a10843378107107e15c415082a3053a0b84421832f196232d46488cbb189e098c65b442d885a19bc22184410eed10b6225842d1b5e17ca225ce0508861dc221ec4b3094212bc254843b08921daa216c771088a21521b3c32f06cd10ae0da814687df0eac67b43e186a61ec21c5c5310f610dee314837b0892113442a437b8bde18a43b884470eed05fe0e5815302fd0c262db861b0bb906ee0dd861284c700f426286391b6508ee2c582c482bf057c189419b99ca0e3c67840cd87160e84684401d833612cc00e8369002a0dac1b6836f07c201c411d8cf519f233ec62e84510842033409e81410866330c131828d050633746508e751b16374c17b8309106e32341bd869484c70dac1b6836f0f9e1f2c6e9845706f606dc30383ef0f8d08ee549836b07163182066c27f053a) (q (ReplayFast.packedGroup 6 0x2fc25a84a300fa0bbc179857480fb037430d80bf059a093435e807d020610043b980cb0fd5040e01381f103da1d6c3a48531024e152412e87550e963aac3ae407d81ba186c05f82cd049a01f4360870d0d86040c089875b0e7e055417884810eb9055639986bd0d521b0c33180dd017e086410b81c50e8a18243a5843d02be1d5c3a0811588ca377a089c24d0d7a009c1a980f70bbe1bca081c02706a617e4298875b0ee602bc08581aa80fb1af435486c10d46037405f8219042e0b3401381f103de06840a7831300fa17d429888010eb61cf43b9832302aa055c06587eb057618241248c430bee2d92065c1f103da049c12e82e5107a216c3ea84451be501f60f881ef029e0c4c0d281a30d7e1c0435e866101ba186c05f8219042e009c1a9824f04561bcc26b807d0206160c2bc857d022a032c0cc82ff16d2378c4f5811283331f6c12e8802819707c45aa8c4b1bc619fc06541158646071417287da81970bfc06582648227186c01781f31a2a0cb426185da82071af433081a3004e08ac0f881ef029e0c4c3aa87f7020620f203ec6bd0cc2068c013822b00fa093c0f881ef029e0c4c35481ed024e044c399874b0e920c8c0aa82ff0c12312c2fb8b68822707c40f681270d7a19840d18027049e0d4c30d81a50de607bc0a7831308021fac400877305660c8c0348b6882070c8c17f8b69193602f429f8bd30482327206ec1f103de1d3440d80dd029e0c4c3f7815102b21e0c40982151a42040a06ec0bf01ba206c30b80270a621d34057825706a607c40f681130fba049c12e82e9101e207c3b384710af204343824113817e206c30b874d02261f0417782f10ece0dac40f4113817e037440d80270e9a02bc10c821703e207bc0898783066204543f7843d062a204c2fe846f08ca170c20187671ae6205a08ac2570e72009c1a981f1034e094c304881f15d21ac417981ab02161d9a089c1f102be08543f7832704a62da405e8bd281bb1d3421981cf0f061d9c0af82e905de0bcc3f787dd0f82069c40f40bf804e0d4c0f881ed017e037425481130e9a206c3e0880f015e14c430b85f308e208ec3ee8583022a066412b87050866075c3c1821d102d095e2da85b70b7239e20ccc617004e14c40f881ef029e0c4c3f785b902a237543c182d1042a274c3b341138952037405f802703e207b40f7861b038a044c3a287c90faa075477e84710a621b0c35e86610332053c1578313058a12bc3de4199804e1d14057835303e207b42ac84b30355044e05f84a9038a186c06e81f103da17cc11d84b10332044c167848d06b62bdc36186bd0b4a116c0e581d503a206d40db87410e96159439f41138c36009c1a987490e6e1fac3f180af03aa3bf429886c30d7a1afc0d586610e02044c6af8361060a095c0af87da860b1aa429885b9060a385c11285db0a2e19020ccc0bf03da07c42f9823b096212a40e2861b01ba006c01081ef0332053c1af83130d7a1afc380845b0fb616e40a885db0efe145412280ab0859116e0f881ef0626186c013835303da0b3c2468c9118ea321c6f582490566107437985b50b6e116c3fd44a981ba02fc013835303e207b40f788230fb221743af88410be602bc0ea847104761fb416781151dca1b0436186a30356373c0a783131009037605f81f103da07bc09380dd096212a40a783130a761f643f68805063e123229dc1f103de02fc0f6812701ba12c4254814f06260664013861b038a0d7c35e8661055e17cc29d87490fb61fac6af82ff02b232443f382db0816079c3b1453b83e2186c0138353004a07b40f78013059e324463a8c871bd60924159841d0de6079c29d8106855f19840f881ef029e0c4c01383530e8a1ee43ea87bd1abe14c42dc82ff0de60d841578c90896307c40f684b1038a2ba45678af5156a0aa414187b8896311bc23687d90fda215c42582cf043a10f47328af4895303740f881ed024e02fc013835303de12a43ec885d0ebe1fb4298862503aa0b3c77286c30d7a177c2d286f3063e16d418a8804895303740f881ed024e02fc0138353038a12c40e58d8d0d861af435f86610e0215642f98589095216943a487e7015e379c08481aa8b4b009c1a981f103da07bc1678c9118ea321c158824703551566013835303e21d143dc87d5015e14c40d5824f05620ab464844b1817e037425881c5865a0712258c0dd03e207b409380bf004e0d4c258877d0e821dfc29780af03aa0b3c36181ab19220ac463a44b18c3607c40f6812703de057c10e84b10d7a1afc35487010a76176c28a82450156169418287c504a61f8229dc5b50b6e16e472d87fa89631c9c77e875881bb02fc411874d10361f042f9858901ba1e0c10e81038806205a06ec1f103da049c3ee87c1004a004c0b7833101ba04743b3810705a237aa06ec33103e2379c21a8813083a11946f58c99050a309205fc02706a607c40f782a5017e0374411874d10361fbc05785310c2e10f418a83130a92057c409841d0c0a16d40a781b50fba1e0c23784331b9210d440740dd817e07c4152802703de03740818e65087a0c541898549083a18142da814f036a17bc29886250ada03fc7298435096214ec1978559004e0d4c3a0878b015e07546e445ef8f2e0cbc42e45df8d7a19843618353015e07541b082b7856e06aa29dc47108de20d206ec1f1054a) (ReplayFast.packedGroup 6 0x2c0ea872b0d861af4362866106c200dc3c7846f02b206ac37982ad021215dc165877e806f009c2988053063a075439586bd0cc20d8436286c30b72185c0578151006e03dc013835303e207b40d586f3055a04242bb82cb0fcd00de029831d0e561afc38085b90c2e008e23285dc8017185c01380af00a60c741a981f103c607b439c87830196204c0e4846f08ca0ad433186bb035600dc0118d890e3e030c04b8099056e1b5c34c867b001607cc028811104be30f215bc4ff152a27e215ac5b90c2e009c29883530d1e1ac437b83611b6e15dc15987dd05ca384212ec01300a6096c1dc823f047a0f6200dc027015e0f7c029831d0faa1f04298861703aa1cac36186bd0d8a1aec3308d5f06c2006c19d87bd0b7200943e68dbb08061f42012c02706a607c40f6846f02b21bcc0d582ad0aee042416587b88037175402983490efa0bdc21e86951b121f32009c265004e02bc029831d004a006c01080130f8a20ac1a083370a62185c3c382fb0fe6072439681510d861af4362866106c203dc2dc802706a607c40f68e1703560ab412e42af8d2a3622156c2b70e5104360868e2e85570e6c6314153873a318208ac15302290aa62228e94852f076c4e980fb0855093e232824e84cb0a5c7888264852f09fc25a84a30aea36c4132c265109e0ffc3ad42958c5a0fac139c1b10911099620083fd0eb1096e19c825a84bb15dc75987e084b71d6c20083f30ea509660ab814480bf018402f4257817200a2129c2e71b71093e0a9871f0da637c2126c4cb0497011c1e6837880cb12ac26f84dd00ca00a2115c489035e379a113c347032908962708f00802b005424a4223802a101a10ec01509e9085600a8226835300540d44201802a0f120ffc0150b91074e00a8dac839f00542c241cd802a364a0e2c0150d4906ee00a8950834f005474c41a5802a3b020adc01502b5068e00a8e4e8343005451e419d802a37f2077c01501dd03f600a80fc8333005438b417d802a17020afc0151a49055e00a8d2282ab00546934029802a00a20a7c015096d049e277859c82270054696850f0351043e11f8052820714841a4409f837206ea031c063013d03762538414816712d405940c9810e0a5205fc11f019102d61e582b88167163c13940b185c23a0204ac31f130d01f616c8daa80a702c43a880b1105602c4029807d08060252058c053097a01f204acdaf1051014e03e8db100a6025440b4053812a206c02981f103de01f46bb80b0812b014c0f881ef00fa35dc21280950f2e02c6201834c812b07c40f7807d1aee014c190832b0ae21ef2029c0b1017e014c3f584030e91014e05f805303e207bc03e8d77100207c40f7807d1aee100c3a54053817e049c2368053004e0d4c0f881ed01ba31cc17f8253012a14c4125881b0e4e1b0c0d5810b055631d43ea82ef0ee502560f881ed01ba31cc129805306020bfc0138225017e049c2368353012a02cc12781130d1e1a340d582b50bf502ce03e80b30a56201a059c1ed004e014c05a8c3f00fa175401081ef048a31fc261851f0df61bfc36d867b09fe27b463d829518f102560f881ed01ba31cc12c825b00a60c0417f80270446089405f846d06a6189c39381030d861af405780b30cc61bcc2c0810f18fe07b461f84c3017e049c029807d0baa078c38c8735012a1cea087c1ed187e01f40f1852b04822f3401a873b0c95040e393868b049d037602980270446089405f812708da01f42ea835303e2078c12482470402053c62580dd0c4e1c9c35e810f02060544181852b0e6a1bcc64e857f09861c62087c7270d8607c4625802703fe049c236807d06a6078c0d5810b021e0ab464881550a5609045e98219042e00d464d8b691c7e19c439d863082ab07c46258c9d0986085c5b48acd08060f220a7c027048e0924236835305fe044c250412783b207343c141138c4e188c40d40bf8eb2100442740b18162205c3c9882903e207b4093883908e2072c0f7807d1aee1ff40a880270a561d6405780bf0d863bf41ac8621059a08ec42940bf80fa009c1a981f103da06ac08480be816307c40f7807d1aee02c40a7810302261e043a0815907f21e3c2e287888227053c0f881ef00fa35dc0a881530e961fec1fc85c50fe9040e0f881ef00fa35dc3f981510f0d032e3f781510f0502c601380cb015e1d3401380cb015e1d04013805301961c9c3618663048e02c405980af033a025401380af0ea102560f68c3f03e231cc03e85d503c607bc295824518fe025427d84c302fa1ccc28f80c5007218f431b40cb80fa032c295882b08061d42065c25d08da07c40f6812700fa009c1a98da305960b1455d8109059a074c31f86bd0e161c9c407861f103d02fe6d182ca80a7032c05f88170f26009c3ac884f1abe1a2c02940bf819602fc06ec74d0806206a05fc5b100fa009c0f881ed03de0c840a88c71190a1c9c35e86610d520c1c2f885bd0b7608ac05780b301621ccc05f8c870ea20aa429587491b460b12065c1f103de01f46bb87fd0e96100c40040bf83de310c0f88c8503da31c40f18219042e322c5b284d5097e00bc33684990c761b5412c8de280fb0a5c05f80dd00fa072c0ea81d10e821cfc0af82e905de0bcc3a587490e8a069c3ae407d83e207bc03e85b50b6e16e418a87fb10021d2c1fd84030fe61fd46dd87fc80fb))))) (q (q (q (ReplayFast.packedGroup 6 0x16f45f58179177916fe4ce89848b7b05ec0ba8c288b63358411243578bca17841ab4557836a155a249c60b092514e624d8d7c84bb09ec29c825c8a9703542a542fd8c5a0bf225cc5b1035111ce23984b88b773084629828b1929143606b80d50a1a09da0b0c161069114262b38dbe888b142422245b786e236fa2dac2e11d5d16c6287850b08791696436893f080624f22cec49b1c7115f62d7857c84bf1cbc12f447388e633141c68cc888e70e641d28cc086af0d5c239459397e205d4618458983460fb22c2c6050c0e13aa2c1c4cf07962b72154c6210551160622b81cc882712b4209457f9d8e00cc5e3457d8b5609940d44557835e0632230c47d08c1037625380dc846307bc11842a985c20aa2247c4c30785049e30e8126861b155c18642e78b9a0b9a18dc5511c9105a60b4831a82430484247456b801600a20a8c1fd02a1070e0ed8e88833b3a9c0ce40d981b22b04572408d811202340e145658aca15ac196832f12d112d625a81ed058515de75e89848ad7273c19889808acb266451a832b13c9156616182c903e2115a0e6cea70399154e19e86e908410c1650d8304815f02bc2a98913059e248a2a9c2d505b626fa2a5c0d7020d0c962a58553139e0c9450645539ca20cac4e3454b930239444bc454984da0c4a29dcc4d184631541458c9688a323fc221898e86c711444e24095812a0d8a297c155086912de22484b688df11bc084430d861a09da28fcc551c62337228ec6070bd514665c683af19e10fbe56381fa82a301cc0a8415f836a024c0af43598632058c1ac8314819b0fbc0668cf5072a33fa1f7c39f07260fba12fc25f0aaa053a28bc39f1a8914562c884ea8a27133c56e450d86aa041a280c501075e0e8c662450196f60e845c244fd8536391227ac3d906f1033e0ab8029019e051a271c4d106f1135e0118904897b24cc2268a3285ff2b5417f891d12590bfe17f8ad0896f111c49b44b588ae0b1a259c4570cd10b2e22b82ca896306cc0df8142895f0eec28944a98992178c12d446194e2119c23089928947172c2e78214894318340df8436893303d401444938c0a124a24ac60d037e3b8c00344938a26115a246c587041912060f18de488f30ef41f54203840634da23ac05f071111ce22b8108815f273c057893288e3140c2e5814e88df11e42c8814e880f101c519446d8756317a22dcecb16690c164fa830514650bfe17f82d913dd115e2c9858f029d11162868108887b16ac2d78108855b076c156443987620e6459844338aae174a182c2d9126501860308304884b1094670839919b510961c683a519d10f861f0842519b510be45e82d5119510b60fe807303060b04132814e832306dc0d88190884f109c5ab83af18bd109e1d083a316bd109667483a91715074e0e98106882b0154747411f959209dc08f83828813055c37e423184de08c4014440785a627d21fcc2d711650fc60bb83c50cf107fe0ff8456878b00cc32c864d0e390efe5508d4908e90ede51482d513fd0e0e1b682c909b613da1b5c6d915050d8613f827886bf381c56c435b9e22236a18fc035153d0c3e18f88b2811f13e41db408b811e022c0e1430b86160c3c1224359830609e21a7c34f07e63a121a7c9db07fa27621a6c5d90a390ce619c8a5d07ea23ba19cc3ff07e10c9e0198408863f111c22089dc86370f0422c430785160a44649416782ce058c0144305885e279a181cb8d07223392180cf1d09090bfe16a82e113f90bee1ab811b020d03761c180dd1a650b9e20583be85a3077c08e81468577131432f42b9811a041a15bc2f30291069617281a4856b16242d941f5898607d202fc34f00bd08961a7822482270d3c08942af869e13f2156c34f0a3109961a7850084c30d3c2b2425f869e10e212ec34f0ed9096e1a78efe81070d3c04141e3869e152a0e8c34f1e05070e1a78d3a83570d3c7304183869e154a0acc34f0e1105461a784e282230d3c696410d869e34f2067c34f019d04261a78612820f0d3c0e1409d869e060c73640038012000c04e40e9818a38d2065c00d1b95030e70d80e8815f0b444fa40998082041a04bc31b0691014612083d4806f223c44384611111009e0e8810c804b0984511892d05be2732011c92911ee0c8c47c401b8ad6157c0a74013816e02e407e400b84ca014c00580130ebe0d0c3a240138016096c029801b06820cdc1a18013100a1e6442e815103aa009c0578053063a0d4c0f881ed0a62189439686c30d7a20b433086a906c2357c011884b08de354c2df81ab09421bcc08484730fd9008e6dd840310ad006e132800b004e02bc12d8053063a1f641a3833d0f821df43de81d50faa14c4312872d0d861af436287c50cc214ac1b0823d00361f341dc83d8803716fc012401380a60d0c411400b84ca014c18e800b0e8a1d6c3a68341066e1d04297874b0d7e16e438087511ade096c23384650eb236ec3ab400b8026099412d8053063a006c1a083370016206c3cb880103aa186c1af81510b721b0c35f86630e02008c42483b91b76213c2338e4d0926109a011c61b06be1afc38085b90045002e029825b04ca004c00d833706820f7c18e802700161e043f7872d08061b0c35e87fd0d7619846dd8d5f055e1fea005c617004e14c4029825b04ca004c00d8337068202bc1ef831d06a607c40f685b904ba) (ReplayFast.packedGroup 6 0x12ac2ef819912920b7c3594501808613d21abc3570d5912462fe809688f714dc705418b80863a7c038408f80f62a0c04784f90daa11940c5446f91b221b4462813911a508a61148c6a88cf06dc0d8818e885b351c2168e8a88c3118477b443f88ce1732091c1230585103e30181b309110d9620f80048667185c3128332858f133431c40ef801603ba113c4a509360d5c29c41e5883e0a920c3c46f086105f60d881bd028d056617b8ad881bf05e407340a386ca00e40f2807b063e191c324864d0c62190c33c80de80c7018c55e409d81960154006809d030e056204fca8308f619cc2488e22804b156c01280a31986027c6a240a3813e089c0be80a3014e009436b855b068e014c6d185ed0a5e103c014805b0a01089e36b83471b4605f4055809f1b5e127421f417d8dae027c1a38daf1b4634740ca849d083a187a012c571004a159c48540258ae21b5c1a380530ade368c2b38e030bde082c0be85eb044e02ac0124227868e1b5c6d18053044e347408082c70caa362a2f7c5ef1a3a0b2236bcdaf0c39156e268855b015634aa30fc4351291181611b89c28ab7107c113409f8ace132427b84dd09be136c095809f068e36bc2ad82271a3a15c430f841f1dc6014c10c85df121618122adc0ab1cbe149e26484f709ba064e10d8452813f0d1c02985270a4617942f0855b16363ae412d84db013e06cc0c9455b8ab6085219fc5c7067d069e0d382f48dab00d45348e568da325b46d083c28d8b065c7038dda81d713ec0f44005800a2a4c07546b39a82330a302ccd51986255c628451d8c021472115c40b045612243028e8c8d63110c4c846a5836e1a922a9c37d0aa5194e5b9865317510aae0a982ab16bd164e3588df90b251ac66118be302ee33ba2e9cb5f025e300a270c4e11ab113565518b508307060c2e98108840f1354103418b8986062a357c27f0691168e27785a28d5b17842f2859688e3014c23846ab858a2b4c22942cf859e0b7450543f987f227022a5c0c515490c6e0dc81b70a960c6a2c8ccd7184205dc5ed4385870a399c2c88d6c8207381c08146a98d520b3c77c46a9941225cc2328a0082a7054c1d8839916b11a9e0628ab2888f111c6fa84631d7d1a960de80db04ad1a8e72988f88d3f247c49746198bfe186222cc41908b1023604680fc8cab09bc32a442f885e21da1dbc69f076d02760dc809c8aa716c446740918a22024215ac62d0569047e2a8811e802b07bc00a43438686154a254c5e7095110b60f8842c813b06b404e40b38166082c10e41bb88ae06ea350c15f0bbd1a7e17089f0812706d40de809282f71a6c0bd817917711a760558ab881e704040798028897b09e425e82768d37306c65d817717a91a66054804a84c3193c737811b04c106ee0af81ba8b6317fc2d841d783ae3a6a238c47106311a5622b81ba8d23084c745468f84160b22345c20b043d1a264e882e112290c8624b84010d6622044618321111d1a1e4ad8901065e24d2139c3e707d218041394685835a121233fc1c10c220faa337c51907560eb45c8466d916e2312335c3eb07d214dc1c44669882a01c2332c1df0a95197e12b81a307d501761f383e900ba0572127c405049d195668980288ca30bd4212cd371291066e212819b19b9192e27784968c8b06240c281588c83095c1f6463f8c7e22c41ff89e28c7f10041fe88ae8893252c2238449128111e6014825708f10346068806a871f0e3c5b6402380461134194463b817a1a1231cc5e10bca096a31bc17702f6309a315c1dd124d00c6018803b167918a60518627814e00a2077c0a3014e076c077825881a301147548e1f01a20c4a2bbcabd1a6e2aba165c37105960bd2228c5a7043911066b48de48853113422088fa86c711342208870812b3adc2bb406b86c601ac214809488771144224843b11f50d8e214836300d5188e10b860984320b1630482c484af02dc12b46219b62187230fc0fb044d14560d185148c3b14ac52446198c0213aa30ac175180514561be85148c2716c421a4609875a0e7c1d58b988127024c0aa45f9926e257419789028be70c5418985fd11c111be2ff86050c1611ba2d8c6050c161834237450d8a1a09e2119cc5717f205dc5e2409181220c44119456598ae0a44612416d8b62005c00c816c880f0e2c45989cf05ae26fa044c1770301017e02f8107011200a21c5c407059e0b74503437b8aca0ffc2f942b981120ae21b7c38b06de0dea05dc0190176152a2fac3eb0b9602e41c445d38622174a2f9ced11c32220a16cc8f512e223e416c8984871733141c58b7a85bf219c1ff830482bf06f40af42db8bea0b6c2f9893285b70b7c16d8a328bef287c7258a4a8beb22cc4e782e1122517ce16e89548be315842b7814e8bdf029c05181cc86070c0c66e44d787760faa011c02309ae24e4190892a8653267419445d38a1e174a089c1ef0225177e22b82c8858b0b145d683a117290b161d783a319fd018616280610585054e0a98b5a8bbb3b7c5f94597821208942cb45db88ae0b122e7c50b0a1e044213ec54b04f905b60b6805e8933041424c45cd88ca239225ec0d7063112de25b84bc8b97068c1f345bf979605d460243298b7e28441948a3a8b8716bc0f185c282c3381c0b045c999fe38c463345b18b620e222e2cef1073e345a1e2c1770789170e2e9843c8b83)) (q (ReplayFast.packedGroup 6 0xcf413d801103e2068c2cf801f1cb213d2012c347004903e60f8845707760de421040258ade159c2a880f91a36065414e86831b16098420e841f08ee00940ca810113860cfc0ce80171a36098428e8da31b5e07c4107821704320644117814f1b0a0e041ed88d4833b07c432a419183e2069c2758231029d03e63028d8b01f21ba42ad842081f3154414c802501f2076c1a28da30b42064412884e7010609f401f819d00b20b220e1c4e70b4206440e140f781ee1c1209ac0f70269108e07b8e16858f03dc2fd41b78bce178c084418f91ba076c0a2818f036e070a0d0c0571bb105ce2648ed6822305cc2f4811100a606820b9c1730b3a0c1a088c2c70bc20442183c1a109922c6c183814e845708ac2ff842288bb0d940d444238bfa108a22cc5070b650dfe1498d4a860f140c08840df825e037a12cc1db001631f412c41d385060c1c60b41c3801601bc03681d2831b03ec0e140ef81f20dfc08c8d6b03b60d04077818c888b076c242443d8516358a21dc4c31a523452214c4290d62240a207c211157601c21accbc90c2a3162002c00506b109f6002827c858f0014163408b800a022a1f3c0050c890ae600282b8830f00140c34183800a060a1efc00509710236002808c80bf001402f43a7800a165a1c6c0050b85044e002811286fb00142e74365800a11121a7c0050af9033e00280ce864b00142544313800a11d2181c00509010abe002843c844b001411242ad800a0aba143c00505590996002826484b7001412d4083800a020a0f1c00503c506ae00281aa822300140884109800a0422083c005020d09761418291183102ee002825d003e02ea079c0b701e507760ee8c7d1b4e189c0ca41d3800a076c0e9428183be0662111c40107e6234210ac341157107b626681ed0aa23a8c0a785e10bca05420f4c2f9050e130c2ec84fb066a1ad435c86970cee07a400081fa83fb0a4c01c865a8383157410a41bf860606fc1cd838d171106fe66d83a7171506ce0df81b3184d06fe1d58c228367086c0d98b4283730c9405a41b3875a308a0b3cbbb178a0a445ea4143851a0a041478bf6818f01b40a14073800a199456b400780da01bc0b3400580e6001c719800480e7031c1118007000a01cc0fe86030366122424a831b043d031e00382231c59001e1b28adf000a107c26881bf0c22070430181b30c1a031c20c8435000e12240dc824b07d6085c53f8a85028a0a2c4a482f1069d06e6063837d000a06cc20f81b9031e18340df8419086a031c10b86030366122400381bf14fe2a3c0a28312818f2b7c002841f0446106400383b1155a2bcc09780c70516030a1b2c21704462b0c54083b1000d031e06280c715d90d566fd899711fd088e30181b3091229241ef81b306ca06e40c786030912002c00284cb06aa18440e088db07da0fac78a83bb09ba2b641e58223048a006c1a443df800a0704308824d07d6103c46d43b7876e1a7c4a243d7838e3b5435143b580da01bc014437d842e29f2194c64b06510dce262803d1a2a19e4367837286b306ac2d943578b6214ba03fc2f900fe03aa192c5230a56014c2638d4d0a2614242f88325043213740d984b11b321252192c509058d0c7614d8ac8811f130c047409d86ca0272130c0f904c104361b2810c8637010c6cd416382c615220ecc1ad0635075e0ec81d68597391416540d1863a034218fc1a30be9047e264811e80bf07bc02f425f86aa0d620e5c4a104bd05ae0b585d11d05072631685b305fa12320e3c1c70392072c435417b82f633241cb8b8482f70e541d78b7c82db05ec34d8bd902ea307a04dc0bd17e501ee29b83eb036205b46ff8051037a05140db83e706fa0e0426e86ab00f60eb41d58b5f169e026c1e88b39031e2ec4189c1770875026e01c853707ce13741d683ab174e0df41f581b11bfe0f7c5da8a4909860eac1d6809b167202ac11e8bb1087605e4337409b89f22a5428286db08021b2203dc53707ce13740288e7707020df4355816d07be089c01c8313063e122c77584bf1dda2eb41e88d0f0bba05dc03d80bd01360ed218fc53707ce137402883131cee00e41c0837d0d5616641ef84d31a2a19c433c86750ce61b6c326863d0c6a0c7c2ee83d11dda13fc54c8237191d0c7e18f8401017a13c45d6416d8a6e0fac0d8848502d90c4e5d183af1a19089e5a583af186505b60b6823d047e089a0b6c16d046e08e4113c3d9149105b6028849b0a6e0f9c26e838106fa0fac0d881bd028a0f5c22e85190d5602dc0db867f0956129c252816d05ea0c4c1138244862714dc1f384e907d606f470080b7070212ac24d8d2b008e02ac014826f0c1e0ff4192416d862609146958047015615c4014862f0a9205940b6431387a2063414c8357062618bc22c816c88bb12144a443d780a214dc1f384dd09d2087a028c53707d602dc0de81b107ce0e042558051008600a403882170e1d014623d83d70c461174028859c88bb14dc1f384e509ba12721ebc53707d602dc0de81b107ce0e0410b83d708ba35421ebc53707ce0e041f581b1042e06f405b83d708bb051c25580fc87af14dc1f3838107d6085c1eb847b06fa376456b849b15ba13746b881b708ba105a280c2ef1aa10f5e24d850107ad11ee23d853707d602dc0de81b107ce0df41c08217095614e4021819900e114e627484a50936) (q (ReplayFast.packedGroup 6 0xc1c25284db09ba13cc26f83950482085402583cb083e10641bb8431047e08e4350806507b605b2032c2d908520002025c265021e0c1c1ca84dd009639ac229404b84820994087830709ba136c26c84a5068a13240258187081606740fc404b84ca043c18380650842086c1208265021e0c1c26f84a50432132411f804b04720a942c080d880cb137426c810501ea190446d8485043606bc0d88064872b099410c80ff06eb086c0a443079636157c1834265847e09920e1c0fb038509961ba80290b5a16a4132805303810dd62958344826b042c09a42d588020fcc463886f05aa22e217fc24313da383c61542e385c60bfa1afc867077e0fec1db435b86820ffc2008952868321dc1fe887481332b5c6ec83e701310c8e18c858508e100ee01d80ca8593137458d425984321a420edcd8d0da636220adc34102b505161af83c68233283c08c40a781f6076c0a28259014e155a0fdc1fb059104664e88323139104561988114818f046406340058b0e0012193c4ab064d040600884fc807b00f408041a7834e116a193c49b0a2905960f783de806f00dc20084608153002c46d83b901520dd429483d281530ee40b284110cbe0ddc05483d4861f0d0434e430990da100449f4305813e188a169c12f067d0b3e2d28ded05c219b42fb42b99e22292213bc277155d027e04f8db11491027e2678ed3016a027c7058a4885530e4c6644285847a0092126c8bb07fa22f2119c3ff1461088e73f85b5122a0b744ac41fb9aea163c32741cd839a27dc4e882d3146d073616783f8838b288420088c4834304f40d0418981720f940288388824306240e681c5075604820e6c21b16510716594821b007200d41d58bc283133b1c01c857e825314d429b81a88243300c0198bc88227162c0e640db9292000204fc223147e0fd446b4081860a0edc1fb83be804f110c01340718c362c8c18440299c4a35fa012c217004a0d6c01280430052016c20c838500e100a6012821b008600a403888db090617fc70183db197a0e54659402980da00940c588da804b00a40c4804300a6107c20c84d11c1a092c20a818500a211a4012860b07d602040388501002500966b680248103014c04084790a5e0d5c0908da306e100a6268804306f207141de818900a6107c0d981fb025201b401480c1013e33cc5f18c550d260a4410b8000813f010c1bc81c5077a014c0fd806d0052030420f81571d3e04a41dd841906ae06540d983b90312084410d82171b3e044c2c082310066036c136809f061e08cc07286570cee03e46278a83197d027e20f85990ace18fc1268c4f197e32f45db84c3013d08ce0d9823305221a6a126c56508fe1aa20fdc05300860de40e283bd077610641ab807115ae0c6c02a86410b121804303855d0906096c4a4897483ef01b404541c580860de41ec81898086014c26783d10b06062420a8239042e01c40dcc013038a0fac3358ead0345062611c821b0a2614942c183d1099e010c02988db1e223a7c241821704220c6c30c86a1043a0f6c20f84190a860cfc65d8cb717aa32d41938c86830b172c1f4854f0aa21a920b3c8b3122a274415489de829f0ae41224131889e1152089c21b17ca044c5ee83a517c5044e5f1821b17ca2f545e284bf083e10640d9816717c204c472340fd836637ac14882851895004e009817c81d7065459682508117022c07e40e3823639a2051c0a316320ffc21740a388020ff445d88c905aa21d2046c1d708962602004c0010a2e0eac662400199a2002411e8cb9046e32241208cd518a2176424786fb0d2e0234000803901d60cfc17b82f91b16324a046cc51001208dc644824119aa123c37f867b0d66130c11e8cb9030a07ea004c14f022608d465c823917ae334c6288cd5098607bc01a80a317022ac433c864d01c6016c0c4807102520024046833e8313028c5c080430d65038e6698395198d0026149817509760024071411397ae32240a78cd3031208fc65c8c51006a2ac433c864d02250626628814f19a632245eb8df719a9053e0518d3e81bb03b446d40a3814606246698c51005e1acc12683d11996335466884f9098634541e486710db6106466783f30765028e06e823f0312334c1098c7701460e8c0dc8cc28227356c66840dd98a22f5c015818919a607dc66a84c3150618ec36c83971912332c66381ef0a2213740a784f701ba0f8c08940a397ae31441d18cc3017a013466580a3020d062627686cc830b0a4c083c41f067d00ee0c28189020d00c601e8030805b00ec01c802c835735840d5442b96a205e45d9440780720a4c54b43db90ce10041df40858cfa05340428de28703389c4b6434789861b521a2c1110ac2104a19fc33f068a086c5a04345875a30721a1c02f09f6176421d433f98420eac60e42779d16082c2164261894635c2128c98b08022212118c1ad085502c64e880b1122907c61ad88de836f222c47988cb10ee2b1447141a788722fbc1cd8b38833b0fb40de8436831f03ec0c74191825e10f2080c02f1dd100de01b843f11d2118c47740f9917e0ffc20340bb966a2e8c5ad8baf011e2eaa012ce7b1aa100462f48011067a362c1a14011804a154414d833d04ee04040db84d103e209ec00886e91b1608d407c8492804b009424388da804b0a6c19e85e7004a02ec6d881e0820308f426885510536) (ReplayFast.packedGroup 6 0x9de005862883bb002c0ee427380160a02003c00b000d09c6005835684d7002c2a940938016024a132c00b0bb5096e005869484b3002c3204257801611e2127c00b04ad093600582ca843b002c3094203801616c2100c00b093107e6005858883e3002c2c041cb8016072a0f7c00b096507ae00584088037002c00d41e7801608720d4c00b0351073e00582008383002c0e741bf80163b120d2c00b0349068e00581a28333002c0cc41578016055a0aac00b02a906ee1bb8698836f093c21a41b1853239120a2c1450489066e012819a8357003c337406580ca329464f839d16d505ee11e89d282bf003c15a413580f6087a087c35102690406080836d130503ce00780eb81d61712067c06f03be01b406740b589a20402059c3c103ee37841da409f80162524735815503950146310805080bb09341ff8401140901460288377013d014611f84cf0472014474f80f300ba086c18d8211004a0c84342832280bb133c11c837900ba07c40288f111d3e149407983d1016a01ec05983010362043c025817a821f002c1ed82dd037622a2059c07b070e0b2410f405d80a2133c1bc8f111d3e0f4405a800b00f609cc07a810f0472087c2748aaf157a08740af8eac80a3236c05a8051099e02d4524837711b6002c02e80b30aba172a059ca49001602cc03d804b043d02ce03d84e9155e2af4031821d04d609c4101405d91b62924005807b021e087c317805d157a018c13b88db001615440d1405d9cc602cc02e40f387a202d400584cf00f636f452488db0a4a03cc0d583e90a6e06dc07d841b01ea06a42bb810f043d06de00584cf1b7a236c05a83d10356068c2a880fc835703cc1f540fd81fa01ec0d58ef51b6218fa0d5c1ab0472003c1e8807b047e0a940ca844100d6011433741ab81fa051e2b681179e2218fa07ec41f00f6045c11f80fc828703f408bc143067e0a4c1448c4881bb0bcc06e80490086052206ec0dd083e086c15b40dd8016113c268841f06f2051c0a48057022e11e406e418f8156063a0cfc34900d606ca0b9c2eb0d1d05a655e8e54816701ec059415397da3414683808f18c104ae00782fc823f054c1558c6681d7009433740d18b4e154c0d184d68103120c24285ff1d6101161a481f8804303f42a2400f843602040cf802101d6002c10d800f0992011410982190ae20ddc095858112160342075c0211b6208640758001008a067c22440eb804236c4022819f059d008610d8021008a132410c81eb0426040409585db033e0f6c068c219069d020602284c91dae114a029ce4506e206da010c081004206fc0238053001e01140cf8219099204ac109858107b500860108081083e086c0cf8219032a0c24075825102da04cc2c94081808a149a010c21902e613240228021060e0654029800f033e086410d821301020ddc095858105b2164c1d68b2c8043020420f80208103012c1ee4021808a08641528028801f06fc0cf80d10042007c0078045043213241098ea50c820204057835e8103011408f862f008a047c01480d1003e008400784c91d4a190410984f7025606fc0cf821b043202042ed82670356114c007841902d20de208fc01f004213240228e25042604ac0df819f043215c408f825b0b8e09ec0db411f833e06fc2b88045064a1324109812b0042086448585db1a26047a0dfc21902e7000410d834481a301140b940af890612142ff8ec8808b16b424181ef0ada002c0578a49083a0112057c56d04360c4c06885a90b5a067c0df8365038202bc1a541c18b5a16a41b284ad001613cc1098219099209641c1831f035e37fc46d40af815e0b5429a8294815f0ff405741bf80160702068c21903cd01162d685a909e6159c10d804b033e107c132823d014a02ac02280cb01a214bc1c481be83df13cc0f7831686d711f41ad43139e220c4a1a7c001068b0eb40c34313833e0d6a0f3c18705a600020cfc21909920c4c26e84f7043605242d485ad001606a42ae841d06ca079c18f819e862708641ba821b06250c5e1be81a885470a8c04b4313883e114a183c29d1c890c162ba806b0a9a0c5a132c1a906ca36920ffc4c307dd06de2ed890a836306c41f983f5036d06c64638401144d00b60168bfa830f0004264818709ee13741c98b7c830f0ae40ff818700960f620c3c1b100020e4c5be84dd030e16b42d4800b08b907fe0d884c9079a02ac0008b83001610641c98b7d09ba061c0ff8f110ace00da0d8c26516562dec02581b1170d0aee01a836a84cb099412083d284cb0f3c5c38b7b09822e0c5a982bb0d9618f43838b790bb20f0c11b8b62842b2a4c5a941b186e62d4a0bbc1770da103ce05c80f308cd01ee0d8861d042e01ec311841f05e60bbc6b583d1031e012c2668e450aea153411f831700d619ba03dc623083e002c0d882150ace0d3c05a807b11b5085610a8623083206c4328841f099a292431f852b1c8a08fc29d42158c46107c00581b10ae2158c05a88db149201ec10e41f980d60092028c043099a144c20f800b082a014407a818508a20e220d8cdbd060a14ac02584cd03620a6414f8217047217cc190866e83633c4474f84850906391417a81af0bfe3bea0cec0a9006d061e2658ed6821f389416485ca81eb010c33440d988d23594189406580ca0e3c5ba406587220ea4653404b84ca08642648345021e)))) (q (q (ReplayFast.packedGroup 6 0x21d46d8807110f503c6035887301622184231846510ea36c443d406b86b602c443080f110f601ac0468331045621c4788886b07ae233443c857906c61c52035c35b01e221ec058886110d6363435e866110c601ac434816b044214cc4378dbb061101ae078887b016221844358d8d10ee218c298806b1e2221e2078cdb1068101ae35e88770c2e108c2bc806a816336f41ad408d811a03c407e863f1b6227a408b88b3020a245403480b113be059c562810712d502c648a844d01fa01a4058896b1b7a18fa083c63f1b6227a408c862b13ad02c648a86890c7e36c44f4832f1be202c4361822b02161aec4f089c11db6101469b41059d3e18fa07ec0f1116103d60078d7081e318fc0788f11116503c6200863f01e222ac74f886502720232078c4010c7e36c445a85991d3e08ac04688cd1b7a22b4241848510fe17fc0d781b680cb019433340db8346396206cc3d3039e0f7206ac21700250166268824a80830bb403c811b0b16052c2ca80590082103a069c0d307fe100453b40d391e60ff447740d188020ff447640cb98ba0e8463340b782f207a2043c3eb0ac2068a035c22b10e100e61d88c688047002410d804a80130024009c04b0072004c04383cd1e1236f452440138086138c009805107b1004e01188db01ea02a400983e8804716640008e9f1b7a36c42428483035a17f411b823d004a0c640114039809602dc01c8001043601ac1d58ccc80d7012c03580878002086c1d5839319920c6c14b8e9f083e1644010406b816e012c000804304360f34784808700d60c6c065853f0551032e1e682b9149900e6000821b00720eac6294039843600041d580cb17b6130c01c86f919ae176414240cb89860aea01cc4c30dfe19ec01c40b984fe260a05bc04b0436014466c80ad87560002054c31b00b6010c20f841909a2138c0be838501a219aa01ccd150072041a025c04b046a02a2025c04b165608f4054404b80962d4c10a8b7b00a22e1c5b184fb0a362e12054c21516f601445c380a916fe2e0c0d580ad067e101c5a940a981520cfc056c215083e2dea054c0a900962e12054c1ab170605e410a8b7b00a22e1c2ec853f01520f34595834d0dfe19ec1bf8b52815309442ad8a4e80cb0a0c032409f81b2137427285b2812708f40c6408d93a21004453408b83a2042412f822f0381020603d824480d703ec0f5404b8432061a022c27f000900f60548a48806311140c78a4880430d741fe81d4801700140188a490472090429285290016080c01e804503ce10347568021024901160058241000a003c09a8a49007a00c411c84e90aaa024c1e580cc80630014007800b149200f401888da807b04140dd403180f6002c10f8a490a52149411f82390c3a00c401e81bd016e02e4127825b0402058c10682a5086615b43178150807b01ec005821f157a2924294856303f100a62258028806300142b6800f001601ec10f8a49000a14a42928031129202b412d846b008900c6002800b1b2900a60eb8031011900860da873102a9006e01e840107fa232200bc22308022332006c01704e6381406540058c42001426685751c4a0084006800b01160b12006c005099a15d471280211b7a12140d6823f060a01442e24005801e01ec00d8005001602cc55780510199001603d844f1ae20034316800503c6079a006ca491c0a133429685030042382411f831500d601ec2098111056a167400d800d016611a40cd400d955e0834108800d06f20f8200dc07b0036292420985b702220bf200dc02100f6351c266852504ca12d40f78abd035e06f402580810052006c0b4808b883e03f2025c07b1bfe003c22783ed11b50086010898300f60084025808b0032083413a815d094e08e4295823f097a17f413083028117012c1098a4900960064010807b039200646ab81ec8097034c03d80d5016601ec005858d15ad0086010807b00960bf42a88db11bc9011610581e68043002c524807b001e154434581e68017292403d800f0036002c227806d00de236c12b80f1001e01ec0058d71047e006c0e18a490a5608e41188319064203aa005c01b149214ac31785290a4a236c005811d04d6072a005c8db00a2006c037806d00f608fc0e1800f149214ac2948241047206e4045800b082e03ac75a81630641006e0078a490a56090411f807b0422008400d82a50aa2079c0228ab9013e02b407584b706aa25241978327067102b603d82df0001027e010823f04822924295852900f6011455c827f042239ac00785251d1607c405689490086147c19485c8808b15b4010401b804208440078a490a4a01ec6ec805b008a04c400d40458042292429485250342096c295807b0c5e107410e80da804308440078a490a5614a4292807b0042376402d80450c5e027a022c1310351008656b8a49047208fc12085290a560844010800f00f635c40228ac9046501162948525038235a418a831903ce09e40da8172804301ec2208e4500a60654022806b0041027e0d080411bb2156402d890b013e000206dc2df01b508ce03d81430c7d07561ff888a8167003c10f403d8466232a018c1d5111100b6018803d0059002e00580b2819f002c06740538016014a068c00b01a109ee00583b483ef002c0fb4185801606120dcc00b037104a600581288027002c009426180160982045c00b0115) (ReplayFast.packedGroup 6 0x4c2a88005002213441228593032a083c20c800f1b62159c6d1851d00760a9c15e82e9008e078456c8c09028a09bc18584eb0376017a01dc0410033004c00e802905e9004600e8041083e2ca40098419011a003c11f8011016a08d415b8099043e35c40b080b1017602fc08c806b0032082401d831d069203040b780c90522039466c8bdb0cae19dc54140c9801e02f45e14019813201040078013011a107c00880b1017602fc08c8419016a35c40b082351c52260c00c803a817f00740258291169d00ee007808d047e007410f82b705ee072401d833b052223f466b40bb80020a4461940b18082107c11f82350026023404c800f0022007410f841916522ac40588399076215dc5a340b18cf219343388697011a0074594800101620a4417b8c0d07022efa058c001052230345df8911186902660098041016a154420f801d056e0bac7148983061a0abc0948e930a1a0cec78881e080af007405d839d02a6342a027c01d034e0ec41cc86d51739011e00e80bb1c7e19c433e86b7190632041a38bce804300841ad403b978630440278c3a80270a640208051053a011c00080410026003c00e821f053600ec55783b10736332201dc04100260464007801d043e00ec020833f04fe004c01781f30cf219640b680e6808f0a6c2b6829d003a05241ed801d001e087c133820900ae36c40ee80988077011c01d80a509c5026600e83210355015e020800f003a087c15f84d104b60b04104826902920264023827700ae00ea04cc2450a16143c08485710c5d0126024825911b5020e1ad801b05c2034203ecc2b180e1adc5a2405783c2020a02ac01d0c11010600e803f801e0b1201dc2c10349009620182da803b00740468067007e00ec11e8025051a035201dc03f083e085c01f800f003a0234033801305060a44057803b016a01cc1d58c16807700fc00e808d00ce004c02184e3015e00ec118817b046a0a44002856701da0d2417b819d178230e40278c0e807f00ec01f8141027e01040868198808300ec01f801d000a07dc6d28e9f1491001e10d813f0282068400285671ae20104341800700fa04fc0a08198800f03ec1518007069100fe02a823d042e007404680af007d015610b803b04360074002808d007e0a0c14880af046a032400e808d007e02bc148855101c600446d4819f05ee02c201dc01d011a019c10d821715ae084404c831b002639f414682830522015c02a8025007613440808073182e0e6460a4099842e086c00e80bf0132376402d8473003a0234146819a801b376404e805b000a113c00685690aba11546048da5149102fe00e808d042e00fc1468291036608f4141821b017e03260398c13074a305a05fcad7003a2b2417b8005011a0a3414881b3046a02c65498bbd185a013c60540af851a02c2039c25d0b75007600e80ff00e501f6086814e80e7007420f821b003a03246ec401d842e01f474f801d0ada019c00983db00fa0844057401d803a3a7c03e401d803a15b418481c500ce008c17182e108de1004526403f80ce008a00ec01d043601f43838071017e00fc05280cd00b635442b581df05a2055c03980d703120ab2064c05b019902fe03e8e9f0e0e09fc10d82ff0cf201f46d88067017e2a4c01183db04c60c840d98bdd078a337a05fcf1100fb01f45244091892e0ff450b407d842202fc03e401587b209140488014817f019c009804311b6006c2b680d105c20b5c1ad805d00da2aec05f80c880fb01f456b800b0436033402d80d880fb15b4108821b0036019c06880cd08be017416b8022806707940464027804e269c2008892804f045408b80270ae2050a013c117022a009c0a58033023601f409a895f1b1a1afc38086c10e1a26a419785d50c5e03cc19b813301c211944d681270ae626ac08e840b05ce087209ac11502b600ce08b80330236241a08bc0331d3e045a019c033026e36c403e8401114100ce08d807d026a0544013889f05c201f41b486c30d7e198c380815510fa00cc56281388067055443e832f00fa189423281db06ce05fc6ee803307e614120aac115061e225208ac151004e04542da807d06d21b04386889f089a168a08ac07d022a3a7c09b4151880201f20a5c11b1365050e08d89b4826f01f408d81358802226a08bc07d022b1004035402780fa0ff403e8401004d03862dc8d6e804f051c44d81350ace045c076806b026e37bc361866300fa18940708115113208ac01388968273225c1158898826f381443e41358ace3c444da407d913a04e44b081351b6226e46c686c10cba186c78889b71d3e2424034807d089a0b844d18137011a0b9400041399b7a04d608d89b08267224420089a4826315c4046411b87fe046a092c15b0119046e1fe889c823304cc169402181c2008208bc8a1065a224a032c06506dd03263058256810f06c41824031969a0ec42c940298356107c2688d95029236440188e9f059a00a406488db010e0dea014c0290756164c01040298052045c068801b075a38aa08bcb2d0041023e6758ce317be023c6734111833a2922085c0ff0119041e00583dc820b0a2c5b840fd861e0232078c2ef011903460688a7507fe23c2058c291036501c61528143011901ae07e857110f621ac05883d701e201ac4398861065e01c207ec86b01620f5c078806b10e62184046832b06d6)) (q (ReplayFast.packedGroup 6 0xbe0008bc8805b0004622402b80022f1a014c00118c900960008bfc80430004601401d800231a2009c00118d900460008c00800b233401282228007085c00180051b7a0004213855b002203cc00e85d901a5000e00080050006381411e833b023e159c2d585af14920f641b284e1007a0e32001c013000a05bc001827f05ea083c010823d046a0cec00082a70dde25245ad8c6718822f1c622804d040e00ac7218680804336f400240138026029c00240138126001600980050ace000c13f80f31e220dea002c005000600a46d88001004e09fc21384190ca200845ff402980060014009820f0051009e000802680530004079827f084e134404381b50499004e0008013004f107c21340138026159c01381110039004e0138005000609fc17a820f047a08d4009833d00021754594827f0dde00444a48bff178e3114775817718c9004e0008427046a09fc1078012804f0004002800304fe083c0148426803f00045e48c4704520602009c4d1002500160008427003e0004213841f000900760008c6516ba0ec4635401180022d8401c8c6e800b000421382f3016a35ac17482f3000609fc11e8011046a134420c8d911ad600142b085e70bc629241bb837911b61cc40fc81a3095e09c41d34019800231bc3198c46802709340da80059ace0d22001c217011a0a8400180011ced000e009808d000603bc24f80ab0611000e000808d01e2000c11e8005002639da002c1ab0ae201ac2008686800703c404682f1000a000c00980010356319c5ad8bff178e05d4034888d09de222a001c2450442009c17282f1059a000c079401380020eac2e94005853e0232001c57100020d4c03580030bf21a1c1ac85bf0a7a14c46f48d5f1272246c34685d70af60b1a001c06b11f237a44804001801e000c002801d0002018c10f4001803a00045cf839307562e82000c041083e004c1d78003003a0524000800500e201ac007823d075a026a000c119025a0002009c3af001e0062001c01304fe38c403d8003003a00b45cd82191a060ec4680402d80260a84009827f1c6200bc009827f003a000c0168ee70cea18f410c829f173214fc00e81ab069a2e5a017ca93043200d4009827f0006130c002802f025e00c40748ca480630ec4017c005006200d4017800319ba328411b8c8d016e33f201ac003006206cc0098005043230ac5538c13005e09fc00e802d1dce19dc35c8671029a19f434b82ef041e01f460382b10566081411b8c0b185207a427d82f904aa092412385d9038e05c40ff83330a8e03da018c23d005f2a4c0178003003a2cbc5a2800516d60314009827f007606ac0ba8ab2805f00c40018219005e00ec0018035002609fc0028cdf194616f43534035802609fc00e8003005a0fc477340318006004c13f801d005a3b9c01d8219005e19dc35c8bdd01022fac2e085d9080e0cd40ac8be6805f0ebc6154003802601ec01d8003005e0a8400e81ab001e016401a8bb51762130c0184035802609fc002801d097e00d45bb842b09a900d625f801304fe001400e81f50ce21a5c0188b73174a01fc11b8b668063004c13f81f50cea18f4002801d0bb21be45a4803116dd00be00982a1001e00ec002801300060ebc075807b04fe01640178caf1a2230ec062812f018500be017800f002609fc0028ee70cea18f401a8047195a064461b40478986004c13f80050bb21be46178031195100d6261800f002609fc0028cab1866343c018c1791545000e00982a1000600c401d800f003a01ec5da8b8f167200145ba8b4f018a004c13f8ab28063004c1508005003a000c03d803116ee2cec01d84bf0356152c5a8403180260a840098005007600c401a801d000609fc12186770d7212fc0d58b2d068e011c04082f715b22d243538b6e806300ec001801d002609fc12186750c7a12fc0d58b370bb21be459982a10061011e002801d066a176420c8652806300740d58b27165a07f40ac80808007004c150800f00760ebc075802f002609fc0f986790cb200c410783ad000500c613f8bf317ea0a8406f8bc28007004c177819507ae00bc13f81f30cf2193433880eb059a02f40188d4f0142000c035807700ea18dc5e88175021e021201dc29f002500c600283af017a30643638cac802702340098031003a003c0598005003a018c0324031811a001400780130062107c039403180260234002801d0062012c1418291083e2cfa018c41f000a004c04683b103a602b2009c01300a900a67888db109a23c7c126401380260864046841f00520eac002801d027500a6002801d020a2d2a009c41f0432023400283af075a3a1a008cdb1092235ca002c013003a01040028011083e0904046800f046e00a4149803107562d3c61b8c3b06863042018c01d044d00a600e866e803f0bcc0144011847a00160098041003a107c0468011015e001419f82930355001600880130082107c046800f003a00140758293169e00661d68c32800b01042688011002600ec00c8e4505d638a44c181d90d8a007c02084d11c8a16ac2d784bf0aa2001400e841f001e0e641228d870306036c0df808f0062013a00cc03b008210646d8856700320ba421240198ace01040088018807701042688011002615440028245007639140b285af05d638a43628311045a022c11280db00ad00ee00e8041083e) (q (ReplayFast.packedGroup 5 0xc0098001001e00340a3800f00ce084473e800907b600ec0914013800a00040018013007e019c10d8009019a005400b4013800a00040018013007e36c4033821b04220024066805b002a35446ec83db01d601c402085410aae0c82009c001000600fc10d8211002500563168458802703340338009028e0f6c01d8060800f087c0038076801b00ec00a400b843e2abc03b4005800a000c007821f00ee0b14003c4190aed00160038005000239ac108821b15ae002c001814700223764006806504890046033800900e203ac05c828f022600d40108043074a00e2002c005000f000410d80670006020c0044005828e00040018067000e001410d8008800f0844000821b15ae019c0018009000e0cec025823b0145001e00180010436159c0338009046a08f400586af05ee028c2c58e031cfa0062000c0110006000431681df02be027c06e81930199000600880010006006c108821b0ace001c00981c300ae03aa009c00302fa08c411e8287002208f40908235000608c42b3807901ea0004022805f0d5e011c17b8059002600d4016801d0056022401440138242159c00f80370025007e1d5801e80330064016801d006218cc015401980aa0e9400c802e800f004400380008023006c10d80670002000c011801103be08c40be800905f601ac200804c8023008c00d82110436019c0008045000608c4004802701d6070c147803500420e642cd83a5004a025401c845f083214846d18011071635b422340278006006c033821b00120844000802700d202d46ba402780ce0024066845f00d1008e74f801b0422086c03380010006009c0018022804f04f41618abb0a8201cc137860b00920332011c0690045006e007802700a100060858000802b087c0318076800304c4028801500060004007807101d6013c092801b012200f413d80a51491013e001800100a205f4038855103be033c027827d1a2635ca028c00302910056001800100e2134403a806f00da014456e823100ba0054268824b0152061446d405d80da062a000c1470001006e0838a488003000c00081490436084401d8d7500ce0024068801b05ae0172000c00303be031c0a4821b031600041cf8054800701ec10c8002800b09fc002400784fe001a006c27f0019005600a808c8003000406540778002047a03acd950119005e13f801680e709fc0fd405384fe014a035c27f039901a613f80f880cb09fc04e405f84fe025a02cc27f0205015e13f837a80ab0004236404f84a60232026c27f117d012e13f8ac8808f09fc0cb404184ce023201ec26d011900ee14d808c807300045fd403580022ffa018c00118b9) (ReplayFast.packedGroup 2 0xc009800f000e000c00080051b62004c006800b0422003c033800909a2014a005c00f1b6218b409580f5089e002c108841f03c62b5c73583611b0237fc00881ad00bd0036009800f0006001c009800d000600140a3800f0002019c021800901e600cc6d883db09c603f40208320801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19867 : (runProg 6 (evenMask 217) (s19867,get4 s19867 0) p19867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h40 h82 h84 h86 h88 h106 h108 h110 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u36 Z1818 36)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19867 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4502 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,Z5643,Z935,Z935⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z7049 u82 82) u110 110),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z221 65),(R Z4756 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R Z5962 u82 82),Z1289,Z1289⟩,⟨Z2477,(R Z7372 u108 108),Z2477,Z2477⟩,Z3505⟩,⟨⟨(R u106 Z503 106),(R Z4918 u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1465,Z6483,Z1465,Z1465⟩,⟨(R u113 Z2727 113),(R Z7761 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3823⟩,⟨⟨Z695,(R Z5144 u96 96),Z695,Z695⟩,⟨Z1810,(R Z6824 u108 108),Z1810,Z1810⟩,(R u63 Z3036 63),Z4142⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4548 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1023,Z1023⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z7115,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4812 u72 72) u87 87),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u122 Z1330 122),Z6106,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u113 Z2528 113),(R Z7592 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3574⟩,⟨⟨(R u79 Z551 79),Z4986,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R (R Z6674 u108 108) u110 110),Z1503,Z1503⟩,(R (R Z2779 u22 22) u38 38),Z3878⟩,⟨⟨(R u15 Z731 15),(R Z5419 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6853,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R Z3094 u58 58),(R Z4322 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5803 u38 38),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u36 Z2250 36),(R (R Z7183 u82 82) u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3328⟩,⟨⟨Z406,(R (R Z4838 u72 72) u96 96),Z406,Z406⟩,⟨Z1382,(R (R Z6218 u82 82) u110 110),Z1382,Z1382⟩,⟨(R u49 Z2547 49),Z7643,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616⟩,⟨⟨Z605,(R Z5027 u38 38),Z605,Z605⟩,⟨(R u86 Z1543 86),Z6736,(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R Z2881 u24 24),(R Z3978 u72 72)⟩,⟨⟨(R u79 Z754 79),(R Z5518 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1906,(R Z6897 u110 110),Z1906,Z1906⟩,(R u127 Z3151 127),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4733 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1259,Z5853,Z1259,Z1259⟩,⟨Z2351,(R (R Z7260 u82 82) u108 108),Z2351,Z2351⟩,Z3452⟩,⟨⟨Z471,(R Z4882 u72 72),Z471,Z471⟩,⟨Z1413,Z6310,Z1413,Z1413⟩,⟨(R u113 Z2632 113),Z7694,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3733⟩,⟨⟨(R u79 Z648 79),(R (R Z5099 u87 87) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R Z6762 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u122 (R u106 Z2997 106) 122),(R Z4062 u87 87)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5578 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u40 Z1978 40),Z6986,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u122 Z3208 122),(R Z4434 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4520 u38 38) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z951 84),Z5649,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2108 u42 42),(R Z7064 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z232 65),(R Z4764 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,Z5991,Z1294,Z1294⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7429 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3524⟩,⟨⟨Z512,(R (R Z4963 u87 87) u120 120),Z512,Z512⟩,⟨Z1478,Z6538,Z1478,Z1478⟩,⟨(R u113 Z2738 113),(R Z7788 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3854⟩,⟨⟨Z709,(R Z5159 u38 38),Z709,Z709⟩,⟨(R Z1815 u100 100),Z6829,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3050 127),Z4158⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4606 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u22 22),(R Z5730 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2204,(R Z7133 u110 110),Z2204,Z2204⟩,(R u127 Z3291 127)⟩,⟨⟨(R u86 Z292 86),(R Z4818 u72 72),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1343,Z6130,Z1343,Z1343⟩,⟨(R u113 Z2532 113),Z7609,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3589⟩,⟨⟨Z565,(R Z4991 u96 96),Z565,Z565⟩,⟨Z1510,(R Z6714 u82 82),Z1510,Z1510⟩,(R u86 Z2798 86),Z3882⟩,⟨⟨(R u15 Z739 15),(R (R Z5477 u38 38) u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1834 36),(R Z6870 u110 110),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u122 Z3099 122),(R Z4338 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4698 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,(R (R Z5811 u38 38) u120 120),Z1142,Z1142⟩,⟨(R u36 Z2260 36),(R Z7215 u82 82),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3373⟩,⟨⟨(R u1 Z420 1),(R (R Z4855 u72 72) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1392,Z6242,Z1392,Z1392⟩,⟨(R u122 (R u113 Z2569 113) 122),Z7657,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3632⟩,⟨⟨(R Z615 u108 108),Z5043,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1549 u96 96),Z6740,(R Z1549 u96 96),(R Z1549 u96 96)⟩,(R u49 Z2932 49),(R Z3998 u72 72)⟩,⟨⟨(R u15 Z760 15),(R Z5529 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R Z6914 u82 82),Z1923,Z1923⟩,(R u127 Z3162 127),Z4398⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4739 u72 72),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1264,Z5862,Z1264,Z1264⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z7285 u82 82) u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3462⟩,⟨⟨(R Z483 u42 42),(R Z4897 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1428 84),Z6407,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2636 113),Z7702,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3756⟩,⟨⟨(R u79 Z659 79),Z5111,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6807,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u122 (R u106 Z3005 106) 122),(R Z4080 u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5585 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),(R Z6996 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u122 Z3221 122),Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4532 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5661 u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2115 106),Z7079,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4801 u72 72) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1302,Z6018,Z1302,Z1302⟩,⟨(R u49 Z2514 49),Z7567,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3553⟩,⟨⟨(R u15 Z529 15),Z4974,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1491,(R Z6554 u110 110),Z1491,Z1491⟩,⟨(R u113 Z2745 113),(R Z7846 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3862⟩,⟨⟨(R Z720 u110 110),Z5181,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u36 Z1822 36),Z6836,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 Z3061 127),Z4172⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4636,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1069,(R (R Z5747 u96 96) u120 120),Z1069,Z1069⟩,⟨(R Z2236 u108 108),(R (R Z7163 u108 108) u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3317⟩,⟨⟨(R u15 Z314 15),(R (R Z4823 u72 72) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1355,(R Z6174 u82 82),Z1355,Z1355⟩,⟨(R u113 Z2536 113),Z7633,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3595⟩,⟨⟨Z581,(R Z5007 u96 96),Z581,Z581⟩,⟨Z1519,Z6722,Z1519,Z1519⟩,(R u63 Z2815 63),Z3886⟩,⟨⟨(R u79 Z744 79),(R (R Z5503 u87 87) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1838 36),(R Z6878 u110 110),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u122 Z3112 122),(R Z4356 u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4712 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1235,Z5824,Z1235,Z1235⟩,⟨Z2300,(R (R Z7233 u82 82) u108 108),Z2300,Z2300⟩,Z3397⟩,⟨⟨(R u65 Z437 65),(R (R Z4868 u38 38) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,Z6254,Z1397,Z1397⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z7678 u108 108) u110 110),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3641⟩,⟨⟨(R u15 Z621 15),Z5050,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6746,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u122 (R u113 Z2947 113) 122),(R (R Z4014 u38 38) u72 72)⟩,⟨⟨(R u15 Z764 15),(R (R Z5539 u96 96) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1969,(R Z6928 u110 110),Z1969,Z1969⟩,(R u127 Z3166 127),Z4406⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z4745 u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1274,(R Z5867 u120 120),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7296,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3488⟩,⟨⟨(R u106 Z489 106),(R (R Z4901 u72 72) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u84 Z1435 84),(R Z6434 u110 110),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2669 u20 20),(R Z7724 u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3765⟩,⟨⟨Z681,(R Z5116 u96 96),Z681,Z681⟩,⟨Z1712,(R Z6813 u108 108),Z1712,Z1712⟩,(R u122 (R u106 Z3010 106) 122),Z4108⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5600 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z7027 u108 108) u110 110),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u63 Z3238 63),(R Z4472 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4540 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5706 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u122 (R u106 Z2170 106) 122),Z7104,(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,(R u63 Z3267 63)⟩,⟨⟨Z258,(R (R Z4808 u72 72) u87 87),Z258,Z258⟩,⟨(R u122 Z1318 122),Z6050,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u49 Z2524 49),(R Z7584 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3561⟩,⟨⟨(R u79 Z543 79),Z4978,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1497,(R Z6583 u108 108),Z1497,Z1497⟩,(R Z2775 u22 22),Z3868⟩,⟨⟨(R u15 Z726 15),Z5189,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1826 36),Z6845,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z3071,Z4186⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4678,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5751 u96 96) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2241,(R Z7168 u110 110),Z2241,Z2241⟩,Z3324⟩,⟨⟨(R u79 Z344 79),(R Z4830 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R Z6198 u82 82),Z1364,Z1364⟩,⟨Z2541,(R Z7638 u108 108),Z2541,Z2541⟩,Z3602⟩,⟨⟨Z590,(R Z5011 u96 96),Z590,Z590⟩,⟨Z1532,Z6728,Z1532,Z1532⟩,(R (R Z2855 u87 87) u120 120),(R Z3931 u96 96)⟩,⟨⟨(R u79 Z749 79),(R (R Z5507 u87 87) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,Z6889,Z1899,Z1899⟩,(R u63 Z3128 63),Z4370⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4720,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1247,Z5831,Z1247,Z1247⟩,⟨(R Z2343 u110 110),(R Z7245 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3418⟩,⟨⟨(R u65 Z452 65),(R (R Z4874 u38 38) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z6274 u108 108),Z1404,Z1404⟩,⟨(R u113 Z2621 113),Z7685,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3697⟩,⟨⟨(R u15 Z634 15),(R Z5054 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R Z6755 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2958 113),(R Z4034 u72 72)⟩,⟨⟨(R u15 Z768 15),Z5562,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6978 u110 110),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3197,Z4418⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4749 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1285,Z5915,Z1285,Z1285⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7343,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3495⟩,⟨⟨Z497,(R Z4910 u96 96),Z497,Z497⟩,⟨Z1452,Z6454,Z1452,Z1452⟩,⟨(R u49 Z2706 49),(R Z7743 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3794⟩,⟨⟨Z690,Z5134,Z690,Z690⟩,⟨(R Z1761 u100 100),Z6818,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u63 Z3024 63),Z4118⟩,⟨⟨(R Z888 u20 20),(R Z5606 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z2039 40),(R Z7042 u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u63 Z3244 63),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z5645,Z936,Z936⟩,⟨(R u40 Z2050 40),(R Z7050 u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z4757 u72 72) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,Z5966,Z1290,Z1290⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z7390 u108 108),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,Z3506⟩,⟨⟨(R u106 Z504 106),Z4919,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1467,Z6494,Z1467,Z1467⟩,⟨(R u113 Z2731 113),Z7766,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3829⟩,⟨⟨Z702,(R (R Z5145 u96 96) u120 120),Z702,Z702⟩,⟨(R Z1812 u100 100),(R Z6825 u110 110),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3037 63),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4550 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,(R (R Z5723 u38 38) u96 96),Z1037,Z1037⟩,⟨Z2189,(R Z7123 u108 108),Z2189,Z2189⟩,(R u63 Z3272 63)⟩,⟨⟨(R u86 Z281 86),(R Z4813 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u122 Z1333 122),Z6118,(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨(R u113 Z2529 113),(R Z7593 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3575⟩,⟨⟨(R u79 Z555 79),Z4987,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,(R Z6679 u108 108),Z1504,Z1504⟩,(R u86 Z2788 86),Z3879⟩,⟨⟨(R u15 Z732 15),(R (R Z5440 u87 87) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6858 u108 108),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R Z3095 u58 58),(R (R Z4326 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1122 86),(R (R Z5804 u38 38) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u36 Z2251 36),(R Z7191 u82 82),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3352⟩,⟨⟨(R u1 Z408 1),(R Z4848 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R Z6222 u82 82),Z1388,Z1388⟩,⟨(R u49 Z2548 49),(R Z7647 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3618⟩,⟨⟨Z612,Z5031,Z612,Z612⟩,⟨(R u86 Z1544 86),Z6737,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2912,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z757 79),Z5519,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z6898,Z1911,Z1911⟩,(R u127 Z3152 127),(R Z4379 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4736 u72 72) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1260,(R Z5854 u120 120),Z1260,Z1260⟩,⟨Z2352,(R Z7262 u82 82),Z2352,Z2352⟩,Z3456⟩,⟨⟨Z480,(R (R Z4891 u72 72) u120 120),Z480,Z480⟩,⟨(R Z1416 u20 20),(R Z6330 u108 108),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2633 113),Z7697,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3735⟩,⟨⟨(R u79 Z656 79),Z5103,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6781,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u122 (R u106 Z3001 106) 122),Z4070⟩,⟨⟨Z811,(R Z5581 u120 120),Z811,Z811⟩,⟨Z2015,(R Z6987 u108 108),Z2015,Z2015⟩,(R u122 Z3210 122),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4522 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R Z5650 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2110 106),Z7072,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4765 u72 72) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1296,Z5994,Z1296,Z1296⟩,⟨(R u49 Z2510 49),Z7441,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3536⟩,⟨⟨(R u15 Z518 15),Z4966,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,Z6546,Z1479,Z1479⟩,⟨(R u113 Z2739 113),(R Z7789 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3858⟩,⟨⟨Z714,(R (R Z5162 u38 38) u120 120),Z714,Z714⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6830,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u127 Z3051 127),Z4166⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4610 u38 38) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),(R Z5738 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2205,Z7134,Z2205,Z2205⟩,(R u127 Z3293 127)⟩,⟨⟨(R u86 Z293 86),(R Z4820 u72 72),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1344,(R Z6150 u108 108),Z1344,Z1344⟩,⟨(R u113 Z2533 113),(R Z7624 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3591⟩,⟨⟨Z577,Z5001,Z577,Z577⟩,⟨Z1512,Z6719,Z1512,Z1512⟩,(R u86 Z2799 86),Z3883⟩,⟨⟨(R u15 Z741 15),(R Z5495 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R (R Z6874 u108 108) u110 110),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,(R u122 Z3101 122),(R Z4346 u87 87)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4706,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1145,(R Z5812 u38 38),Z1145,Z1145⟩,⟨Z2261,(R Z7216 u82 82),Z2261,Z2261⟩,Z3375⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1393,Z6246,Z1393,Z1393⟩,⟨(R u113 Z2570 113),(R Z7662 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3635⟩,⟨⟨(R Z616 u108 108),Z5045,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1553,(R Z6743 u108 108),Z1553,Z1553⟩,(R u122 (R u113 Z2940 113) 122),(R Z4002 u72 72)⟩,⟨⟨(R u15 Z761 15),Z5531,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1956,(R Z6915 u82 82),Z1956,Z1956⟩,(R u127 Z3163 127),Z4400⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4740 u72 72) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1265,(R Z5863 u120 120),Z1265,Z1265⟩,⟨Z2401,(R (R Z7287 u82 82) u110 110),Z2401,Z2401⟩,Z3463⟩,⟨⟨(R Z484 u42 42),(R (R Z4898 u72 72) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u84 Z1429 84),Z6410,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2645,Z7703,Z2645,Z2645⟩,Z3758⟩,⟨⟨(R u79 Z660 79),(R Z5112 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6808,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u122 Z3006 122),Z4098⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5587 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6997 u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z3227 u110 110),(R Z4458 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4534 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5662 u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2116 106),Z7097,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z244,(R (R (R Z4802 u72 72) u87 87) u96 96),Z244,Z244⟩,⟨Z1305,Z6030,Z1305,Z1305⟩,⟨(R u49 Z2515 49),(R Z7573 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3555⟩,⟨⟨(R u15 Z530 15),Z4975,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1494,Z6558,Z1494,Z1494⟩,Z2750,Z3863⟩,⟨⟨(R Z721 u110 110),(R Z5184 u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6839,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,(R u127 Z3062 127),Z4174⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4638 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u87 87),(R Z5748 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2237 u108 108),(R Z7164 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318⟩,⟨⟨(R u15 Z317 15),(R Z4824 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1356,(R Z6190 u82 82),Z1356,Z1356⟩,⟨(R u113 Z2537 113),Z7634,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3596⟩,⟨⟨Z585,(R Z5008 u96 96),Z585,Z585⟩,⟨(R Z1522 u22 22),Z6723,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u63 Z2826 63),(R Z3895 u72 72)⟩,⟨⟨(R u79 Z745 79),(R Z5504 u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),(R Z6879 u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z3122 u108 108),(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4714,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,Z5828,Z1236,Z1236⟩,⟨Z2318,(R Z7235 u82 82),Z2318,Z2318⟩,Z3412⟩,⟨⟨(R u65 Z440 65),(R (R Z4870 u38 38) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,Z6258,Z1398,Z1398⟩,⟨Z2594,(R Z7679 u108 108),Z2594,Z2594⟩,Z3661⟩,⟨⟨(R u15 Z622 15),(R Z5051 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2953 113),(R Z4018 u72 72)⟩,⟨⟨(R u15 Z765 15),(R Z5540 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6960,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3175,Z4408⟩⟩,⟨⟨⟨Z194,(R Z4746 u72 72),Z194,Z194⟩,⟨Z1277,Z5868,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7321,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3489⟩,⟨⟨(R u106 Z492 106),(R (R Z4902 u72 72) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1440 84),Z6438,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u84 Z2682 84),(R Z7725 u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3767⟩,⟨⟨Z682,Z5123,Z682,Z682⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6814 u110 110),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u122 (R u106 Z3011 106) 122),(R Z4110 u120 120)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5603 u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z7028 u108 108),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u63 Z3239 63),(R Z4478 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4542 u96 96) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5707,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2171 106),Z7107,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z269 u38 38),(R (R Z4809 u72 72) u87 87),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u122 Z1321 122),Z6062,(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨(R u113 Z2525 113),Z7585,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3563⟩,⟨⟨(R u79 Z544 79),(R Z4980 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,Z6590,Z1499,Z1499⟩,(R (R Z2776 u22 22) u38 38),Z3873⟩,⟨⟨(R u15 Z727 15),(R Z5191 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1827 36),Z6846,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z3091,Z4188⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1112 86),(R Z5752 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u36 Z2247 36),Z7170,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3325⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4834 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1366,(R Z6202 u82 82),Z1366,Z1366⟩,⟨(R u49 Z2542 49),(R Z7639 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3613⟩,⟨⟨Z591,(R Z5023 u38 38),Z591,Z591⟩,⟨(R u86 Z1534 86),Z6729,(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2860,(R Z3939 u38 38)⟩,⟨⟨(R u79 Z750 79),Z5509,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1900,Z6890,Z1900,Z1900⟩,(R u63 Z3137 63),Z4371⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4722 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1248,(R Z5832 u120 120),Z1248,Z1248⟩,⟨(R Z2344 u110 110),(R Z7248 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3420⟩,⟨⟨Z455,(R Z4879 u72 72),Z455,Z455⟩,⟨Z1406,(R Z6278 u110 110),Z1406,Z1406⟩,⟨(R u113 Z2622 113),Z7688,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3703⟩,⟨⟨(R u79 Z645 79),(R Z5055 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),(R (R Z6759 u82 82) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u122 Z2992 122),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z785 79),(R Z5563 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1975 u110 110),Z6979,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3199 u58 58),Z4422⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4750 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1286,(R Z5935 u108 108),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7345,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3496⟩,⟨⟨(R u106 Z498 106),Z4915,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1454,(R Z6474 u108 108),Z1454,Z1454⟩,⟨(R u49 Z2707 49),(R Z7754 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3810⟩,⟨⟨Z691,(R Z5135 u120 120),Z691,Z691⟩,⟨(R u36 Z1770 36),Z6819,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u63 Z3025 63),(R Z4130 u87 87)⟩,⟨⟨(R Z889 u22 22),(R Z5607 u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2040 40),(R Z7043 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3247 63),Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),(R Z5647 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R Z7051 u82 82),Z2083,Z2083⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z4759 u38 38) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,Z5978,Z1291,Z1291⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z7412,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3517⟩,⟨⟨(R u106 Z505 106),Z4920,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1470,(R Z6514 u108 108),Z1470,Z1470⟩,⟨(R u113 Z2732 113),(R Z7771 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3830⟩,⟨⟨Z703,(R Z5146 u96 96),Z703,Z703⟩,⟨(R Z1813 u100 100),Z6826,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z3045 127),(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4552 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5727 u96 96),Z1038,Z1038⟩,⟨Z2192,(R Z7124 u110 110),Z2192,Z2192⟩,(R u63 Z3273 63)⟩,⟨⟨(R u86 Z283 86),(R Z4814 u72 72),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1335 u82 82),Z6126,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u113 Z2530 113),Z7594,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3579⟩,⟨⟨(R u79 Z556 79),(R Z4988 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,(R Z6682 u108 108),Z1506,Z1506⟩,(R u86 Z2789 86),Z3880⟩,⟨⟨(R u15 Z734 15),(R (R Z5451 u87 87) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1832 36),(R Z6859 u110 110),(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z3096,(R (R Z4328 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5805 u38 38),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2252,(R (R Z7197 u82 82) u108 108),Z2252,Z2252⟩,Z3357⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z6226 u82 82),Z1389,Z1389⟩,⟨(R u49 Z2551 49),Z7649,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3619⟩,⟨⟨(R Z613 u108 108),Z5034,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1545,Z6738,Z1545,Z1545⟩,(R u49 Z2927 49),(R Z3994 u72 72)⟩,⟨⟨Z758,(R Z5521 u96 96),Z758,Z758⟩,⟨Z1913,(R Z6906 u82 82),Z1913,Z1913⟩,(R u127 Z3153 127),(R Z4386 u38 38)⟩⟩,⟨⟨⟨Z139,(R Z4737 u72 72),Z139,Z139⟩,⟨Z1261,Z5855,Z1261,Z1261⟩,⟨Z2358,(R (R (R Z7283 u82 82) u108 108) u110 110),Z2358,Z2358⟩,Z3458⟩,⟨⟨(R Z481 u42 42),(R Z4894 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u84 Z1422 84),Z6402,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2634 113),(R Z7700 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3739⟩,⟨⟨(R u79 Z657 79),(R Z5104 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6782,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u122 Z3002 122),Z4074⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5583,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z6989,Z2016,Z2016⟩,(R u122 Z3214 122),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4524 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u87 87),(R Z5659 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u106 Z2112 106),(R Z7077 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z237 65),(R Z4766 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1299,(R Z6011 u108 108),Z1299,Z1299⟩,⟨(R u49 Z2511 49),(R Z7448 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3540⟩,⟨⟨(R u15 Z519 15),(R Z4968 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,(R Z6550 u108 108),Z1480,Z1480⟩,⟨(R u113 Z2743 113),(R Z7809 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3860⟩,⟨⟨Z718,Z5167,Z718,Z718⟩,⟨(R u36 Z1820 36),(R Z6834 u108 108),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u127 Z3056 127),Z4168⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4618 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),(R Z5743 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2214,Z7135,Z2214,Z2214⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z295 u72 72),(R Z4821 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1349,Z6158,Z1349,Z1349⟩,⟨(R u113 Z2534 113),(R Z7627 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3593⟩,⟨⟨Z579,(R (R Z5003 u38 38) u96 96),Z579,Z579⟩,⟨Z1513,Z6720,Z1513,Z1513⟩,(R Z2800 u120 120),Z3884⟩,⟨⟨(R u79 Z742 79),(R Z5499 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6875 u108 108),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,(R u122 Z3108 122),(R Z4350 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R (R Z5814 u38 38) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2262 36),(R (R Z7222 u82 82) u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3378⟩,⟨⟨(R u1 Z426 1),(R (R Z4857 u72 72) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z6250,Z1394,Z1394⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7664,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3637⟩,⟨⟨(R Z617 u108 108),Z5047,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6744 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u122 (R u113 Z2943 113) 122),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u15 Z762 15),(R (R Z5533 u38 38) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1957,Z6921,Z1957,Z1957⟩,(R u127 Z3164 127),Z4402⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4742 u38 38) u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1267,Z5864,Z1267,Z1267⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7288 u82 82) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3465⟩,⟨⟨(R Z485 u42 42),(R Z4899 u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1430,Z6426,Z1430,Z1430⟩,⟨Z2647,(R Z7708 u110 110),Z2647,Z2647⟩,Z3762⟩,⟨⟨Z669,Z5114,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6809,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u122 (R u106 Z3007 106) 122),Z4100⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5597,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u104 104),(R Z7004 u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3233 63),Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4536 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1006 84),Z5700,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2121,Z7098,Z2121,Z2121⟩,(R u63 Z3265 63)⟩,⟨⟨Z247,(R (R (R Z4804 u38 38) u72 72) u87 87),Z247,Z247⟩,⟨(R Z1310 u58 58),(R Z6034 u82 82),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u49 Z2518 49),Z7575,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3557⟩,⟨⟨(R u15 Z531 15),(R Z4976 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,Z6559,Z1495,Z1495⟩,Z2753,Z3864⟩,⟨⟨(R Z722 u110 110),(R Z5187 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z6843 u108 108),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u127 Z3063 127),Z4176⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4674,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5749 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2238 u108 108),(R Z7165 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3320⟩,⟨⟨(R u15 Z320 15),(R Z4825 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1357,(R Z6191 u82 82),Z1357,Z1357⟩,⟨(R u113 Z2538 113),Z7635,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3598⟩,⟨⟨Z588,(R (R Z5009 u96 96) u120 120),Z588,Z588⟩,⟨(R Z1525 u22 22),(R Z6726 u108 108),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u127 Z2846 127),Z3903⟩,⟨⟨(R u79 Z747 79),(R Z5505 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),Z6881,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3124,(R Z4362 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1241,(R Z5829 u120 120),Z1241,Z1241⟩,⟨Z2319,(R (R Z7243 u82 82) u108 108),Z2319,Z2319⟩,Z3415⟩,⟨⟨(R u65 Z446 65),(R (R Z4872 u38 38) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z6262,Z1400,Z1400⟩,⟨(R u49 Z2598 49),(R Z7680 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3668⟩,⟨⟨(R u15 Z630 15),Z5052,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6753 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2955 113),(R Z4026 u72 72)⟩,⟨⟨(R u15 Z766 15),(R Z5541 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6971,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3177,(R Z4410 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4747 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1282,(R Z5869 u120 120),Z1282,Z1282⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7332,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3491⟩,⟨⟨(R u106 Z495 106),Z4908,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1443 u96 96),Z6451,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u84 Z2688 84),(R Z7736 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3773⟩,⟨⟨Z688,Z5125,Z688,Z688⟩,⟨(R u106 Z1755 106),Z6815,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u122 Z3013 122),Z4114⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z5604 u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z7031 u110 110),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u63 Z3241 63),Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4544 u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),(R (R Z5719 u38 38) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u122 (R u106 Z2172 106) 122),(R Z7113 u108 108),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u122 Z1324 122),(R Z6082 u108 108),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u113 Z2526 113),Z7586,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3566⟩,⟨⟨(R u79 Z545 79),(R Z4982 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,(R Z6610 u108 108),Z1500,Z1500⟩,(R (R Z2777 u22 22) u38 38),Z3874⟩,⟨⟨(R u15 Z728 15),Z5192,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1828 36),Z6848,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z3092 u58 58),(R Z4314 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4682 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5792 u38 38),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2248,(R Z7175 u82 82),Z2248,Z2248⟩,Z3326⟩,⟨⟨(R u40 Z366 40),(R (R Z4835 u72 72) u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1370,(R Z6210 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2544 49),Z7640,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3614⟩,⟨⟨Z593,(R Z5025 u38 38),Z593,Z593⟩,⟨(R u86 Z1535 86),(R Z6731 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2870,(R Z3963 u120 120)⟩,⟨⟨(R u79 Z751 79),(R Z5510 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1901,Z6891,Z1901,Z1901⟩,(R u63 Z3139 63),Z4374⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4726 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1256,Z5834,Z1256,Z1256⟩,⟨(R Z2345 u110 110),(R (R Z7252 u82 82) u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3434⟩,⟨⟨Z459,(R (R Z4880 u72 72) u120 120),Z459,Z459⟩,⟨Z1407,Z6282,Z1407,Z1407⟩,⟨(R u113 Z2623 113),(R Z7692 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3706⟩,⟨⟨(R u79 Z646 79),Z5056,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R (R Z6760 u82 82) u110 110),Z1629,Z1629⟩,(R u122 (R u106 Z2994 106) 122),(R Z4042 u72 72)⟩,⟨⟨(R u79 Z788 79),Z5573,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6982,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R Z3200 u58 58),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4753 u72 72) u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1287,Z5954,Z1287,Z1287⟩,⟨Z2454,(R Z7349 u110 110),Z2454,Z2454⟩,Z3498⟩,⟨⟨(R u106 Z500 106),Z4916,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1455,(R Z6475 u108 108),Z1455,Z1455⟩,⟨(R u49 Z2718 49),(R (R Z7759 u108 108) u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3813⟩,⟨⟨Z692,Z5136,Z692,Z692⟩,⟨Z1808,Z6820,Z1808,Z1808⟩,(R u63 Z3030 63),Z4134⟩,⟨⟨Z917,(R Z5623 u38 38),Z917,Z917⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z7044 u82 82),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R u127 Z3248 127),Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4518 u38 38) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z941 u20 20),Z5648,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2107 u42 42),Z7058,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z227 65),(R Z4763 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,Z5990,Z1293,Z1293⟩,⟨(R (R Z2503 u108 108) u110 110),Z7423,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3521⟩,⟨⟨Z506,(R Z4962 u87 87),Z506,Z506⟩,⟨Z1471,Z6535,Z1471,Z1471⟩,⟨(R u113 Z2733 113),(R (R Z7787 u108 108) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3832⟩,⟨⟨Z708,(R Z5147 u96 96),Z708,Z708⟩,⟨(R Z1814 u100 100),Z6827,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3049 127),(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4598 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u22 22),(R (R Z5729 u96 96) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2193,Z7125,Z2193,Z2193⟩,(R u63 Z3274 63)⟩,⟨⟨(R u86 Z290 86),(R (R Z4815 u72 72) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1341,Z6129,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z7602,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3585⟩,⟨⟨(R u79 Z557 79),Z4989,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,Z6713,Z1507,Z1507⟩,(R u86 Z2797 86),Z3881⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1833 36),Z6860,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z3097 u58 58),(R (R Z4334 u38 38) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,(R Z5806 u38 38),Z1141,Z1141⟩,⟨(R u36 Z2259 36),(R Z7199 u82 82),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3372⟩,⟨⟨(R u1 Z415 1),(R (R Z4851 u72 72) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z6234,Z1390,Z1390⟩,⟨(R u113 Z2568 113),(R Z7655 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3620⟩,⟨⟨(R Z614 u108 108),Z5042,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u86 Z1546 86),Z6739,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u49 Z2930 49),(R Z3995 u72 72)⟩,⟨⟨(R u15 Z759 15),Z5528,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,(R (R Z6912 u82 82) u108 108),Z1922,Z1922⟩,(R u127 Z3154 127),Z4392⟩⟩,⟨⟨⟨Z141,(R Z4738 u72 72),Z141,Z141⟩,⟨Z1262,Z5858,Z1262,Z1262⟩,⟨Z2364,(R (R Z7284 u82 82) u108 108),Z2364,Z2364⟩,Z3460⟩,⟨⟨(R Z482 u42 42),(R Z4896 u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1423,Z6406,Z1423,Z1423⟩,⟨(R u113 Z2635 113),(R Z7701 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3745⟩,⟨⟨(R u79 Z658 79),(R Z5106 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6789 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u122 (R u106 Z3003 106) 122),(R Z4078 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5584 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),Z6993,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u122 Z3216 122),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4530 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5660 u96 96) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 Z2113 106),(R Z7078 u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z238 65),(R Z4767 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1300,(R Z6014 u110 110),Z1300,Z1300⟩,⟨(R u49 Z2512 49),(R Z7480 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3542⟩,⟨⟨(R u15 Z524 15),(R Z4970 u38 38),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,(R Z6551 u108 108),Z1490,Z1490⟩,⟨(R u113 Z2744 113),(R (R Z7843 u108 108) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3861⟩,⟨⟨(R Z719 u110 110),Z5179,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u36 Z1821 36),(R Z6835 u110 110),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3057 127),Z4170⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4634,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1058 86),(R Z5745 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2235,Z7149,Z2235,Z2235⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u15 Z308 15),(R Z4822 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1350,(R Z6170 u82 82),Z1350,Z1350⟩,⟨(R u113 Z2535 113),Z7630,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3594⟩,⟨⟨Z580,(R Z5004 u96 96),Z580,Z580⟩,⟨Z1516,Z6721,Z1516,Z1516⟩,(R u63 Z2814 63),Z3885⟩,⟨⟨(R u79 Z743 79),(R Z5501 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6876 u108 108),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u122 Z3110 122),(R Z4354 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4710 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1154 u24 24),(R (R Z5815 u38 38) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,(R Z7227 u82 82),Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u65 Z434 65),(R (R Z4858 u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z6251,Z1395,Z1395⟩,⟨(R u113 Z2573 113),(R Z7673 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3639⟩,⟨⟨Z618,Z5049,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6745,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u122 (R u113 Z2946 113) 122),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u15 Z763 15),(R Z5538 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1960,(R Z6927 u108 108),Z1960,Z1960⟩,(R u127 Z3165 127),Z4404⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4743 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1273,(R Z5866 u120 120),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7290 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3467⟩,⟨⟨Z486,(R Z4900 u72 72),Z486,Z486⟩,⟨(R u84 Z1434 84),(R Z6430 u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u36 Z2664 36),(R (R Z7723 u108 108) u110 110),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3763⟩,⟨⟨Z671,Z5115,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6810,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u122 (R u106 Z3008 106) 122),Z4106⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5599 u38 38) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,Z7006,Z2029,Z2029⟩,(R u63 Z3235 63),(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4538 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5704,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2135,(R Z7102 u108 108),Z2135,Z2135⟩,(R u63 Z3266 63)⟩,⟨⟨Z249,(R (R Z4807 u72 72) u87 87),Z249,Z249⟩,⟨(R Z1311 u58 58),Z6038,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u49 Z2521 49),(R Z7583 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3559⟩,⟨⟨(R u79 Z539 79),Z4977,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1496,Z6562,Z1496,Z1496⟩,Z2764,Z3866⟩,⟨⟨(R Z723 u110 110),Z5188,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6844 u110 110),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,Z3068,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4676,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5750 u96 96) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2240 u108 108),(R Z7167 u110 110),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3321⟩,⟨⟨(R u79 Z341 79),(R (R Z4827 u72 72) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1361,(R Z6194 u82 82),Z1361,Z1361⟩,⟨(R u113 Z2540 113),Z7637,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3601⟩,⟨⟨Z589,(R Z5010 u96 96),Z589,Z589⟩,⟨(R u86 Z1531 86),(R Z6727 u110 110),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u127 Z2849 127),Z3923⟩,⟨⟨(R u79 Z748 79),(R (R Z5506 u87 87) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),(R Z6884 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3127 63),(R Z4366 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1242,Z5830,Z1242,Z1242⟩,⟨(R Z2342 u110 110),(R (R Z7244 u82 82) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3417⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4873 u38 38) u72 72) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z6270,Z1401,Z1401⟩,⟨(R u49 Z2609 49),(R Z7682 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3670⟩,⟨⟨(R u15 Z632 15),Z5053,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6754 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2956 113),(R Z4030 u72 72)⟩,⟨⟨(R u15 Z767 15),(R (R Z5556 u38 38) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1973 u104 104),(R Z6977 u108 108),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3186,(R Z4411 u120 120)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4748 u72 72) u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1283,(R Z5870 u120 120),Z1283,Z1283⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7338 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3493⟩,⟨⟨Z496,Z4909,Z496,Z496⟩,⟨Z1447,Z6452,Z1447,Z1447⟩,⟨(R (R Z2694 u100 100) u120 120),Z7738,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3774⟩,⟨⟨Z689,(R Z5127 u96 96),Z689,Z689⟩,⟨(R u106 Z1756 106),Z6816,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z3018,Z4116⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5605 u96 96) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z2038 40),(R Z7040 u82 82),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u63 Z3242 63),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4546 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5721 u38 38) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u122 (R u106 Z2182 106) 122),(R Z7114 u110 110),(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4811 u72 72) u87 87),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u122 Z1327 122),(R Z6102 u82 82),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨(R u113 Z2527 113),Z7588,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3572⟩,⟨⟨(R u79 Z550 79),Z4983,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,(R Z6654 u108 108),Z1501,Z1501⟩,(R (R Z2778 u22 22) u38 38),Z3875⟩,⟨⟨(R u15 Z730 15),(R Z5418 u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6851 u108 108),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,(R Z3093 u58 58),(R Z4318 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5793 u38 38) u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2249,(R Z7177 u82 82),Z2249,Z2249⟩,Z3327⟩,⟨⟨(R Z374 u24 24),(R Z4836 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1381,(R (R Z6214 u82 82) u108 108),Z1381,Z1381⟩,⟨(R u49 Z2545 49),Z7641,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3615⟩,⟨⟨Z602,(R (R Z5026 u38 38) u120 120),Z602,Z602⟩,⟨Z1536,Z6735,Z1536,Z1536⟩,(R u40 Z2871 40),(R Z3974 u72 72)⟩,⟨⟨(R u79 Z752 79),Z5517,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1905,(R Z6896 u108 108),Z1905,Z1905⟩,(R u63 Z3140 63),Z4375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4730,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1257,(R Z5835 u120 120),Z1257,Z1257⟩,⟨Z2347,(R Z7254 u82 82),Z2347,Z2347⟩,Z3437⟩,⟨⟨Z462,(R Z4881 u72 72),Z462,Z462⟩,⟨Z1410,Z6286,Z1410,Z1410⟩,⟨(R u113 Z2624 113),(R Z7693 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3719⟩,⟨⟨(R u79 Z647 79),(R Z5098 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),(R Z6761 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u122 Z2995 122),(R Z4046 u72 72)⟩,⟨⟨(R u79 Z791 79),(R Z5574 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z6983,Z1977,Z1977⟩,Z3201,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4754 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,Z5958,Z1288,Z1288⟩,⟨(R u40 Z2465 40),Z7351,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3500⟩,⟨⟨(R u106 Z501 106),Z4917,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1464,(R Z6476 u108 108),Z1464,Z1464⟩,⟨(R u49 Z2719 49),(R Z7760 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3817⟩,⟨⟨Z694,Z5137,Z694,Z694⟩,⟨Z1809,Z6821,Z1809,Z1809⟩,(R u63 Z3031 63),Z4138⟩,⟨⟨Z934,Z5630,Z934,Z934⟩,⟨(R u40 (R u36 Z2048 36) 40),(R (R Z7048 u82 82) u108 108),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,(R u127 Z3249 127),Z4500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19867 ok19867)
