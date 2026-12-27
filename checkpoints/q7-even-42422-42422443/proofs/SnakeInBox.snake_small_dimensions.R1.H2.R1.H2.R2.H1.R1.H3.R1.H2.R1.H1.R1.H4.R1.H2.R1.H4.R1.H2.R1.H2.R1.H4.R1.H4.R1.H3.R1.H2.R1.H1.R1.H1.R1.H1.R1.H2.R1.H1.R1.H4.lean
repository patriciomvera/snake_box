import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277107) (lf 134154378182736) (lf 90117)) (node (lf 1826977) (lf 9150593946049359642640) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 1116992771199598646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 909801896485978120) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 92918464454789) (lf 3473761) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 1008923970718318616) (lf 11342766217) (lf 11342766217)) (node (lf 113813078204559) (lf 9150539933640156676168) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 9932505108) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 107214061076526) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286613) (lf 9150593952646429409308) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 1004410478438940684) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599019) (lf 891813885987192880) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 92368640737296) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 116559910174766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1098983324787834936) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 108863999754296) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 11677319192) (lf 2214797329) (lf 2214797329)) (node (lf 1646665) (lf 12482773050) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 103363220307976) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3195245) (lf 9597722763) (lf 9597722763)) (node (lf 1548459) (lf 9297942725255005323292) (lf 1548459) (lf 1548459)) (node (lf 1008921229322158224) (lf 136353669906516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104933028069) (lf 111060607123476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155233928) (lf 524323) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957911) (lf 8264979106917989695528) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 1004410480183771174) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 1098981670956531760) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 1134986279256490000) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 837769590141796404) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450596896) (lf 1004418178778546244) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178761) (lf 9003074058645175894072) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 900819985864507416) (lf 1368103) (lf 1368103)) (node (lf 114362699792580) (lf 1008916274136809536) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941733) (lf 7231790286609372577804) (lf 1941733) (lf 1941733))) (node (node (lf 1206980094371930122) (lf 3391869) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 91277957943849737030778894) (lf 7896044218846057807900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133604958691475) (lf 9298276022413756923988) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130803) (lf 11140464678) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 9150593959243499175976) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675210) (lf 105015977410608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 990906273405468720) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 963849490866372624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241712) (lf 117653516058676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 14966980688) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 134153036005436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 138546787123224) (lf 127005338427527) (lf 127005338427527)) (node (lf 1053962173196812426) (lf 1008923970718318656) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753462198480) (lf 8117414146134136815628) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9731956875) (lf 1008913528579162128) (lf 9731956875) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 9298059818845317169180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 1004410478170505224) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 846770192460939306) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 116558232961156) (lf 1116971880478343184) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 837765192497971246) (lf 16644513974) (lf 16644513974)) (node (lf 123709890978005) (lf 891817741525762098) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056383) (lf 9002857882564526833714) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 123154966773776) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940559313576148996) (lf 16912449588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941733) (lf 6789032397843495747592) (lf 1941733) (lf 1941733)) (node (lf 3211559) (lf 1098986069003403332) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 14764802140) (lf 155655)) (node (lf 1826971) (lf 85766202163224) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 8265042165009354391606) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004648) (lf 74773770403848) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 756683911430455428) (lf 3162467) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 756690503600504860) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 8265123239698251857992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 6936777493816350752788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 1135014320159031342) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11363464596172608782356) (lf 95668786282536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1098995421161226388) (lf 14966423564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315707) (lf 101162049536048) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 95667175669776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1004411581171810364) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 9002920936257845018680) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 1116988373152940056) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874311) (lf 109963645616186) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 15906349227) (lf 900805692213329948) (lf 15906349227) (lf 15906349227)) (node (lf 50033483997203) (lf 138552827412566) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135043461982863588) (lf 9002956945263654748180) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 119859854393408) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 1116985074618204200) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 860290894329774122) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 13153894448) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 7822239221555506102288) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 1116992771199516724) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 1062957277017636932) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 882808888037507132) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 56628540137479) (lf 102258876825624) (lf 56628540137479) (lf 56628540137479)) (node (lf 114362699776136) (lf 14227767360) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449731119) (lf 93467883945996) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 3359103) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664260750) (lf 10469507100) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361344659) (lf 9298276029010826690656) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 828753597881057318) (lf 16577880279) (lf 16577880279))) (node (node (lf 29138736029701) (lf 1008923977362178134) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953542169) (lf 95661807009838) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956382669815962) (lf 122609103093808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 1098993765584617520) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 1134986279256588304) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 13422362676) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 14765514844) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 108864805060676) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3391829) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035923583082487942) (lf 1117002666804314136) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 43435743043599) (lf 1135026961187029056) (lf 43435743043599) (lf 43435743043599)) (node (lf 17181819088) (lf 108861046964236) (lf 17181819088) (lf 17181819088))) (node (node (lf 11745222795) (lf 13086654488) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 119857237147676) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 12818907144) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200477940) (lf 101166478721066) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1677910035) (lf 6715317483540607893520) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 9297996778346138517550) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 105015306682418) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 7453331383668640809016) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939724) (lf 7896134284241535614992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111478853765) (lf 1008919572671742004) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 120959567364166) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 134156257230956) (lf 1138821)) (node (lf 1564815) (lf 819747494782369816) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 119858981978166) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196222757233557544) (lf 7674674271766769500168) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 900812294115631236) (lf 3309923) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 10994736881380117200906) (lf 783712101364776988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412305) (lf 116562057658446) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528305913909) (lf 9002839851673342902292) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88520417976457) (lf 109964249595956) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966136852) (lf 1008898681950601256) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12618104422856248672326) (lf 1099000914021089292) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298289549712696230074) (lf 891816085010481200) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 837748699420852240) (lf 1946378259) (lf 1946378259)) (node (lf 33539064504349) (lf 9150539919346505515054) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 14966816828) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 120958627840056) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 15100813457) (lf 109955995041816) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 136351925076026) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517284) (lf 114358336749576) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 1941645) (lf 1134992876326256668) (lf 1941645) (lf 1941645)) (node (lf 102157552558725185994768402) (lf 136354475212896) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982748884) (lf 9003001981259928535060) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10403094675) (lf 13423370312) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 9298059825442386935848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 891817740988891178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 1098986069003108400) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025429) (lf 837748699823554576) (lf 33537051025429) (lf 33537051025429)) (node (lf 516143) (lf 12482723892) (lf 516143) (lf 516143)) (node (lf 876647) (lf 108864469794886) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 8117477222917199183932) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 100617059377319) (lf 109955995140120) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328513094792527882) (lf 16643981376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1958063) (lf 9395634188) (lf 1958063) (lf 1958063))) (node (node (lf 10537279629) (lf 107212047581200) (lf 10537279629) (lf 10537279629)) (node (lf 35737416622097) (lf 1008892084880932892) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206032956583854226) (lf 1004384089891045384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 846767996390572070) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980732527781374738436) (lf 819734300642705424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953443865) (lf 954858784151732270) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555816989) (lf 1826864) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 16375513136) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 7896107262643771342864) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 1008916274136809524) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 15839256684) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 115461874925636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 14362001432) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 113263120072776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 9396092940) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 1597464) (lf 13892968591) (lf 13892968591)) (node (lf 133053390676114) (lf 8265069172313467502620) (lf 133053390676114) (lf 133053390676114)) (node (lf 134705007206611) (lf 1099000913752653832) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754200477880) (lf 120957688315946) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5838659603) (lf 85771570872336) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 954858784151830574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 882810542673657912) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 846777891995222072) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 9150539902853831098384) (lf 221207) (lf 221207)) (node (lf 1026937276495052932) (lf 1135023662652096564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 8707529810309797806088) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 1098987168515031110) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 1116985074618007576) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 8265105215404137693238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 9002839845076273135624) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3228009) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 7822203199355556839452) (lf 12550758539) (lf 12550758539)) (node (lf 14027448465) (lf 138552290541646) (lf 14027448465) (lf 14027448465)) (node (lf 112434676543674628493180980) (lf 107762072190996) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 720655664502898824) (lf 1008913531129298998) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 9150404808059149271080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 12819005460) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 12616958000) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 927820693310439440) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 8265123225404600696878) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695248) (lf 1099000917242314812) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326211) (lf 990893080071340088) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 123151745187864) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 13422362688) (lf 114912455614661) (lf 114912455614661)) (node (lf 200119438647396) (lf 9127657480) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189349415) (lf 837755296893321244) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092925651) (lf 9298167932724164952142) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 882796790993518630) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 14227767331) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 119858042454056) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139083) (lf 14966669354) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131228) (lf 108858631045168) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 900799095143661584) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222010417) (lf 109955995140148) (lf 35738222010417) (lf 35738222010417)) (node (lf 942115) (lf 14966931530) (lf 942115) (lf 942115)) (node (lf 3490065) (lf 115461338054716) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 117653516058648) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768011) (lf 1135020364117164096) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 7674674273965792755724) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 107212047908880) (lf 3154255887) (lf 3154255887)) (node (lf 1369129474381381648) (lf 7822320292945868685340) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 64327672045651) (lf 1004400582565707784) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621024313) (lf 11140923430) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 117108525670533) (lf 927820693310210064) (lf 117108525670533) (lf 117108525670533)) (node (lf 94298575369917379513745432) (lf 6863008546213539004462) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 68725987057749) (lf 846774592856358962) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 1099008059235991600) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 113259361976336) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 14362001460) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 129755190755432) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 13154189380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 16912449560) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 123158724870216) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 93468420816916) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 783712101566103580) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864371) (lf 9298113862040845713436) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319253) (lf 860288693293219852) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615707) (lf 97863514603568) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 9150287701274697891856) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 109962840309806) (lf 102816351084699) (lf 102816351084699)) (node (lf 9298167940976811344028) (lf 12348809272) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034753) (lf 107764488110136) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 9150548910053085855760) (lf 1319067) (lf 1319067)) (node (lf 47833655336967) (lf 900819985864589366) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911015) (lf 93467615510536) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 134153975529546) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 14093713490) (lf 155653)) (node (lf 1269911) (lf 9298167898639304491024) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 1135007169977516086) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 936823494652854280) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168335497) (lf 1135024762163740696) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297862) (lf 9298113886230101524552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 990873288056373268) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398537) (lf 900827139535339566) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325524332597) (lf 9298167905236374257692) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653364932) (lf 945860934504169484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599003) (lf 936849882931986480) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 783705503489703952) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 119858445107246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 882810542942093372) (lf 794719) (lf 794719)) (node (lf 2105593) (lf 891813888269008952) (lf 2105593) (lf 2105593)))) (node (node (node (lf 873778601320824964) (lf 3408193) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362346521) (lf 927837185984806936) (lf 4362346521) (lf 4362346521)) (node (lf 44535120453701) (lf 954865381221597242) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 8117414143935113560072) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 1400973) (lf 819740897712701468) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 138552693194836) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 114359142055956) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 936836693155217544) (lf 548928) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669491) (lf 900812289283194920) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 12819152934) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419804) (lf 891820483057057840) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 6863008529720864587792) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 100059853537332) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890896033) (lf 14966882372) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 7674728343549600366652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199943) (lf 12214255640) (lf 30239724199943) (lf 30239724199943)) (node (lf 936859236700815496) (lf 1117002666804314176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2072813) (lf 7748299120674179547148) (lf 2072813) (lf 2072813))) (node (node (lf 1206980094170578948) (lf 3416479) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 96218744414351) (lf 8264979100320919928860) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 8265123247394833252438) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 1098969576328527910) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 9298167911833444024360) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 122608163455024) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872510601273245884) (lf 114356189265968) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736230924) (lf 981863889644290064) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 123151745286196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 14094426194) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 990895279094595644) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 13422362648) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 1117010363385823296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181819116) (lf 7748515293456293724172) (lf 17181819116) (lf 17181819116))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 9731956871) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 113260167282716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 891817738707189768) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125199416) (lf 11408900138) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 954848892909928580) (lf 1134986279256260624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 7822257252446690033710) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218715) (lf 1004418177570586674) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 107764085456946) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 136349106503696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115941660810297348) (lf 954876376337989684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 6936606350433440595976) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 111063962566726) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 134155183489116) (lf 155659)) (node (lf 1237135) (lf 900805692213133336) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 9150485880549023481910) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 6936804508817045258248) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900799099506311300) (lf 3195235) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994520702000933650442) (lf 92369446043676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 4295393315) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950966136882) (lf 92363272126504) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1098999269653250196) (lf 105012756545548) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846250203) (lf 1062950674377408560) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 9150368766067990708240) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026805) (lf 8265069182209072152622) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 1004413780195098684) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 114361557975096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 6510092321) (lf 1135002771930857496) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453641) (lf 8265042167208377647162) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 9002893888271801679880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 15906201741) (lf 10469408796) (lf 15906201741) (lf 15906201741)) (node (lf 63228026216531) (lf 123159932829786) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863572) (lf 120956211920916) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5570256915) (lf 123158389325888) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 1134999473396121640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694859) (lf 1004406082405629994) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 990899676335603760) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 8264961079325340647440) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 1135007169977434164) (lf 532543) (lf 532543)) (node (lf 1153045214564843680) (lf 1098986074036666436) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178765) (lf 108864268189756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 12482723864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 14362001472) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 828739301008605196) (lf 1958123) (lf 1958123))) (node (node (lf 10537246859) (lf 3383707) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664227982) (lf 927827290380304412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056162730178) (lf 1826879) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 7231970444888118886438) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801155093) (lf 1117010368419266646) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 900815587817979950) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 122609640030256) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 14764703792) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 109960827043856) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 954873077803057204) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 14967079004) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 9002902928456405270596) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209157) (lf 3359063) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035927981128999046) (lf 1135017065582231576) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929465414) (lf 1117015860944044096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17181802704) (lf 114358605185036) (lf 17181802704) (lf 17181802704))) (node (node (lf 13892706443) (lf 4295254040) (lf 13892706443) (lf 13892706443)) (node (lf 102266796662930) (lf 123155772080156) (lf 102266796662930) (lf 102266796662930)) (node (lf 12544308434414017740820) (lf 14966390792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153058410315284664) (lf 103365502009386) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910023) (lf 6862891436130552741904) (lf 1677910023) (lf 1677910023)) (node (lf 67623924949035) (lf 900815587818078254) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 1062972119552196658) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 7674692312553558081592) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 9150512881256066826256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 963886874261880884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 7453151213295266594824) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 13288407110) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 92363272028184) (lf 1826959) (lf 1826959)) (node (lf 127007486173319) (lf 123157516910646) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 101164197019656) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 7379481341585722294300) (lf 12550791339) (lf 12550791339)) (node (lf 53331750363153) (lf 119860592590926) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 103364025614356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 1597492) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 819747495453573160) (lf 1499191) (lf 1499191)) (node (lf 12617996332616565440534) (lf 1004400583371014164) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072701) (lf 909830483788398640) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 79169132593168) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860085) (lf 9298113871936450363438) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 105015977771068) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 12348883000) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 123156108116112) (lf 426008) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729259970569) (lf 138550948364346) (lf 57729259970569) (lf 57729259970569)) (node (lf 200118431989860) (lf 8117504215927661133832) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906349197) (lf 819740898383806492) (lf 15906349197) (lf 15906349197)) (node (lf 102158438002440724053245970) (lf 138553498501216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 801731996492890150) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 113260972589096) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1004413778987139114) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 909835981346619440) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537050976269) (lf 102264245534736) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 954865381221548084) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 1099000917913403462) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 114361826410556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 10134560903) (lf 10134560903)) (node (lf 96218610196615) (lf 524312) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519691862294538) (lf 16912449600) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 990868890009862156) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246853) (lf 878287698908119056) (lf 10537246853) (lf 10537246853)) (node (lf 35737416572945) (lf 1116978477548437532) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056095482002) (lf 860280996443275272) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 107763280150566) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 79169132363792) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023593) (lf 963865983540690990) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605909) (lf 129755190755376) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 1062970465587003440) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 8265042144118633463824) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 1135017065582231604) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 15839518828) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 8117513256112264724548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 14630469656) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644899552838074382) (lf 116561655005256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255332403) (lf 134149814779916) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 136352529055768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 9150512887853136592924) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510330785941) (lf 860268902083624972) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200461496) (lf 134151828045866) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 5838921751) (lf 7600761199080276983824) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 1008901980485582894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053717661) (lf 1004410481391730744) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 8707709980683172020280) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 9298113855443775946768) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 1008923970718318644) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 9002677715489687502856) (lf 7449927719) (lf 7449927719)) (node (lf 3506479) (lf 114362765934666) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 95661001654296) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 9298122883533751631926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 7231970428395444469768) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3309929) (lf 2885804043) (lf 2885804043)) (node (lf 15772115115) (lf 7895990175650529263644) (lf 15772115115) (lf 15772115115)) (node (lf 15101206729) (lf 117661971955796) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028083) (lf 8117450179329202356244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7674566190327676371080) (lf 1116999922186387510) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407855638) (lf 837761893963087912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 14966489108) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 990895278289027120) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 954842291477315600) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 9150593962542034059310) (lf 68723839311901) (lf 68723839311901)) (node (lf 12986944728738600452128) (lf 891820491177246788) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 8707854095871248138296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 1384581) (lf 136347495333912) (lf 1384581) (lf 1384581)) (node (lf 110514274869385) (lf 927851479636181056) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 134149546344456) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91276186993368266130636814) (lf 7379535384781250838556) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 118211795902611) (lf 9298276019115222040654) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896951) (lf 891803990382477350) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 14227767363) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 123156577386536) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139035) (lf 105014769811498) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345131196) (lf 13556596784) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85835946946058649289785356) (lf 9664200720) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 70922862567473) (lf 524340) (lf 70922862567473) (lf 70922862567473)) (node (lf 106994141370981130044981282) (lf 1004423676739420234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 8117513251714218213436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 13355835527) (lf 13355835527)) (node (lf 127004935774343) (lf 119852807749656) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053962173398212802) (lf 1008922871206674496) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 101164465455116) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 860290892048072712) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515496) (lf 129753513033766) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85771907383428) (lf 954842291477086224) (lf 85771907383428) (lf 85771907383428)) (node (lf 136901614297257) (lf 100067235512366) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555767837) (lf 1004406082942500914) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 6936804531906789441586) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 116557896908816) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 14630469684) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1099008064269221996) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 129755526299716) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 1008919572671741976) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967751) (lf 136352864600136) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 828743699055116308) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898505) (lf 878297595318222876) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661834773) (lf 8265105201110486532124) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 860290892316508172) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 1062947375842476080) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 9297861653864642740240) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 8265042160611307880494) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520860) (lf 14966784056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 8117450199120411656248) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 9298122862643030704144) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 12214337590) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 828737101985349640) (lf 16577781959) (lf 16577781959)) (node (lf 3309873) (lf 115462680232016) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 134154512400466) (lf 286725)) (node (lf 1269903) (lf 9298275985030361579536) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 109963377180726) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 9127198728) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524425) (lf 1117015860944044056) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125297806) (lf 8265105225299742343240) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 81370840170516) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 1008913530592428078) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325255864341) (lf 9298275991627431346204) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 1004418175020449804) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598971) (lf 12348489776) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 783705504295010320) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150619963546) (lf 123156980039726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 1004410481660166204) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 9002902921859335503928) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 963865983540641816) (lf 6509830169) (lf 6509830169)) (node (lf 57729259987013) (lf 1008908577555349562) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 846751503716155400) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 1941675) (lf 837755296490618908) (lf 1941675) (lf 1941675)) (node (lf 50033618231379) (lf 119861129461846) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 115458653700116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 1597504) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 11274813480) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 14966636582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 936856480001851440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 819734301314039824) (lf 14698111123) (lf 14698111123)) (node (lf 16980091037) (lf 963870381587218484) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 1004423676336767044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260681) (lf 107764756545596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 1116992771199516696) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514207752328) (lf 1135017065582231616) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 9002677717688710758412) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930116) (lf 3506557) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 9297996768450533867548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 9298167937122211463254) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 6936804525309719674918) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004497941) (lf 1008919579315667022) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 819750793317351470) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 107764957872176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 14093533232) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 1008885487811166224) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288176160) (lf 136347495432244) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 14966997074) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 8707854098070271393852) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3293523) (lf 1122313) (lf 1122313)) (node (lf 819750800968704134) (lf 954873077803057176) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1695823) (lf 1135024762163740736) (lf 1695823) (lf 1695823)) (node (lf 15973843152) (lf 107761535320076) (lf 15973843152) (lf 15973843152))) (node (node (lf 11745239183) (lf 1135014318145765392) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 116558702215196) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1004413776705437704) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554745) (lf 990885382684278826) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558702747780) (lf 6420169578360718196752) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513960) (lf 8043618181331607306286) (lf 16644513960) (lf 16644513960)) (node (lf 123709890977949) (lf 12819251250) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 134152364916786) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 138548129792016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940565910645915652) (lf 963883575726948404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007269) (lf 76974940848136) (lf 2007269) (lf 2007269)) (node (lf 3309863) (lf 114362497499206) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 15838576744) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 10469212184) (lf 1564823) (lf 1564823)) (node (lf 127007083520135) (lf 9298059833138968330294) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807751456828358694338600) (lf 7231952413996934955016) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 900812293645844612) (lf 3228003) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 10994736881380318601250) (lf 783712100559470620) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53331750412361) (lf 9298167929425630068808) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867093) (lf 6936804515414115024916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 4496818228) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 900812289283096616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1062954524816015372) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 1098979471933243440) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 9297942718657935556624) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026781) (lf 9150512897748741242926) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 1004418178241675324) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 115461069619256) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 100059182432280) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 116560715481146) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 1548429) (lf 954848888547082268) (lf 1548429) (lf 1548429)) (node (lf 50033618214931) (lf 136354072559706) (lf 50033618214931) (lf 50033618214931)) (node (lf 1117027414004498644) (lf 9932963860) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5570453523) (lf 136352529055808) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 109962437656616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 882810541734133802) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245805) (lf 107759119401008) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 9150404794865009737744) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 102258876825652) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1099000917779185732) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 8117459208518689669180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 1008908577555300376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 14630469696) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958119) (lf 846753699786522636) (lf 1958119) (lf 1958119))) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622121) (lf 954848888547180572) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 1564767) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 103365233573926) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 702640708586242064) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 11677368366) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555817045) (lf 1564720) (lf 53332555817045) (lf 53332555817045)) (node (lf 974959) (lf 852016) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 7600959357463881646096) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 963880277192015924) (lf 581699) (lf 581699)) (node (lf 1089999768121016514) (lf 1564776) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3391773) (lf 111063828348996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 13825064984) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100948774286038799349235726) (lf 1135030259721961536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 8117504218126684389388) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 4496818200) (lf 11745222791) (lf 11745222791)) (node (lf 133053390700723) (lf 136349911810076) (lf 133053390700723) (lf 133053390700723)) (node (lf 12544308438262509764628) (lf 105012488110088) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153058410315284664) (lf 8117414162626811232298) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691192343) (lf 702640711002193936) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 11677466670) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218709) (lf 1099000916571226162) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445859000902036996286) (lf 103366441533496) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615890572) (lf 7896161305839299887120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 954873085387358340) (lf 981901273039798324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986815079) (lf 7748299118475156291592) (lf 7986815079) (lf 7986815079)) (node (lf 3309867) (lf 129755660517446) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 8191210140627507527822) (lf 900812289282998296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023044231) (lf 136351656640566) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 8117396129536604045320) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3178857) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 14027448521) (lf 123159127523406) (lf 14027448521) (lf 14027448521)) (node (lf 112434676557187077582389332) (lf 9002857866071852417044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114909770817677) (lf 107214598045750) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772796967) (lf 100066832859176) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672278) (lf 882810540257738772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084845) (lf 936852081955274800) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 900799095143563280) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 8265105211006091182126) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 1062954528037240892) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293443) (lf 129754720993336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 113254932578328) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 9298113878533520130106) (lf 57729796874249) (lf 57729796874249)) (node (lf 200119438647402) (lf 9002956938666584981512) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 129754989936780) (lf 7379517370382741323804) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438020455122562727954) (lf 138555109113976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 828753594659766310) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1117002671837872200) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 116559507521576) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139091) (lf 1004418177033715754) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 936857579513495600) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237020685) (lf 9150422809263519252496) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 1008908577555300404) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 1004418179181199434) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 8117504244514963456060) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 127005338443943) (lf 113254932676632) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 1008919572671742016) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 1062926485121531916) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 107212047810576) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369129474381430824) (lf 1134992876326354972) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1744981) (lf 1004396184519131144) (lf 1744981) (lf 1744981)) (node (lf 70926621122665) (lf 114360350015526) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980840616371454885892) (lf 900799095143333904) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023577) (lf 1008901980485484590) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 134155384815664) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 1098999263142838320) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 9150485859658302554128) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 13825065012) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 16376127604) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 9002956971651933814852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 15033171992) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 117661166649416) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 747678905225494548) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 756690501989851164) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 9298086840443081441308) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319301) (lf 860280996711710732) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 846774590507466800) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 7822122127965194256400) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 1116988373153087534) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520916) (lf 12348547128) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067521) (lf 9002857885863061717048) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 8043744265628499492880) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 1008926169741606964) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 6789149491433807593480) (lf 6912794663) (lf 6912794663)) (node (lf 3522863) (lf 115462277578826) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 4362346525) (lf 95661806960664) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 9298167919530025418806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 7305757404690416893960) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033385995) (lf 3342697) (lf 5033385995) (lf 5033385995)) (node (lf 15771984011) (lf 8264925057125391384604) (lf 15771984011) (lf 15771984011)) (node (lf 14027399313) (lf 119860995244116) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320661) (lf 9002893894868871446548) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936828446616682632) (lf 107214866481210) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 7379535391378320605224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 1062954525352886292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 103361072824368) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 963849490866274320) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 9298167915131978907694) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695200) (lf 1004411581708681284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3449251) (lf 9003002001051137835064) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155205) (lf 3211591) (lf 1155205) (lf 1155205)) (node (lf 1876137) (lf 138546787024920) (lf 1876137) (lf 1876137)) (node (lf 114912455614601) (lf 954873077803057216) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941739) (lf 1098953083654569992) (lf 1941739) (lf 1941739))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 102265050841116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361361107) (lf 9150566961834990714964) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986798647) (lf 909818389160394790) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 136350717116456) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855819) (lf 1062954526829281322) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 1098989367538040880) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 927820693310537744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953509409) (lf 113254932676660) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892581) (lf 1062972121162809418) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 120958896275516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 123151745286168) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 1117009263874179136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960209) (lf 9002839847275296391180) (lf 16040960209) (lf 16040960209))) (node (node (lf 3154239499) (lf 927848735286345744) (lf 3154239499) (lf 3154239499)) (node (lf 32439284441139) (lf 8265042150715703230492) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 1004406080123928584) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 134151559610406) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 954848892909928580) (lf 981863889643962384) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630952) (lf 8264961095818015064110) (lf 12416630952) (lf 12416630952)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 101167015591986) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 117657408552976) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565910847266882) (lf 15033172020) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443613413) (lf 1099008066416705644) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 134153572876356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110510650499207) (lf 3408225) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 1135020364117164056) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858267791) (lf 138551887888456) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 846758097833033748) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 107212853215260) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299827) (lf 9150548916650155622428) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330671253) (lf 1004406080392364044) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255266907) (lf 846777889042399280) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429905047) (lf 756683905725431824) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 9150485876150976970798) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763703452) (lf 105015709335608) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 882806689014251576) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 9150566924451595370512) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 963870381587300406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 846751500763267080) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 120960238452816) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 9003002015344788996178) (lf 90119)) (node (lf 1564827) (lf 783712100156669976) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 7896107283534492270646) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004680) (lf 990866690986606600) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 110512261177481) (lf 3539297) (lf 110512261177481) (lf 110512261177481)) (node (lf 101166412513416) (lf 1135030259721961496) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125265038) (lf 9298122893429356281928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 1098959680723877908) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 1116999921649516590) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64325524299797) (lf 7379481348182792060968) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269653364884) (lf 12818939916) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315739) (lf 990893079265738800) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 7379481334988652527632) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 136351119769646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 891817742196850748) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 111063023042616) (lf 2105569) (lf 2105569)))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 1008901980485435416) (lf 4362346513) (lf 4362346513)) (node (lf 40136939708425) (lf 1116994970222854202) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 7748515291257270468616) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (node (lf 12684976269) (lf 85766202359836) (lf 12684976269) (lf 12684976269)) (node (lf 63228026200147) (lf 123159664394326) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664461525) (lf 8117513229723985657876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422724115) (lf 117660831105088) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 1008898681950699560) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 945863679390810160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 100065222246416) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198940) (lf 1008906378532012084) (lf 138551150198940) (lf 138551150198940)) (node (lf 1013431976714698912) (lf 107764958167108) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 8117450201319434911804) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 56628003266567) (lf 1135007169977434136) (lf 56628003266567) (lf 56628003266567)) (node (lf 114362699792520) (lf 13825065024) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449927727) (lf 91268860657676) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 900805692213428252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 9298276023513268551766) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 101166210285606) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 1117005970372755534) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542185) (lf 837765192095268910) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029609626) (lf 122608700391472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 990907372917112880) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186389) (lf 1116971880478670864) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268019740704) (lf 138546787123252) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990887) (lf 1099000918718709842) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 9003002003250161090620) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035927981531660455) (lf 1008916274136809496) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535523139655) (lf 1008926169741606976) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753462198480) (lf 9002893890470824935436) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 13892722831) (lf 107214061027352) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 117658213859356) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 1004418174752014344) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283577) (lf 6936804527508742930474) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 702640710196887568) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8264979110216524578862) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 14966734898) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 7231970454783723536440) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 7822347307946563190800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377215173) (lf 981897974504865844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876165) (lf 8117197971152999383048) (lf 1876165) (lf 1876165)) (node (lf 3326247) (lf 115462009143366) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 16375513192) (lf 1106053)) (node (lf 1826967) (lf 1008892084880637976) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 116560447045686) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757367775272) (lf 7305739390291907379208) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 900812294115631238) (lf 3260771) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 10994736874783047434250) (lf 6862972507520915324956) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535523123217) (lf 9298276015816687157320) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867061) (lf 101165002326036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059465) (lf 13086752820) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716797751741530132) (lf 11274715176) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 65426780905495) (lf 1098983321835044876) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846119099) (lf 882808885621522480) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 819734300642934800) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 8265096203806836424750) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 12819333180) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 9002956965054864048184) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 4295393304) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874309) (lf 123157785346106) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639378441399517284) (lf 9002902895471056437256) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624369291) (lf 3309941) (lf 13624369291) (lf 13624369291)) (node (lf 1941693) (lf 1008892084880834588) (lf 1941693) (lf 1941693)) (node (lf 102158438020456222141603906) (lf 138553095848026) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980628) (lf 134150351650836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 138551552344128) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 8265042157312772997160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1004410480452206634) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 1062957271447273520) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944730714125) (lf 9297978747454954586128) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 900822184887795764) (lf 516151) (lf 516151)) (node (lf 876645) (lf 14966898758) (lf 876645) (lf 876645)) (node (lf 3260685) (lf 111063291478076) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1135009369000722456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519692063694914) (lf 15033172032) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1958095) (lf 882782497342357516) (lf 1958095) (lf 1958095))) (node (node (lf 9731940485) (lf 3506559) (lf 9731940485) (lf 9731940485)) (node (lf 26941189333009) (lf 963856087936139292) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929188018558074372242) (lf 860264503768612872) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 8117414160427787976742) (lf 16577781943) (lf 16577781943))) (node (node (lf 83417800140907063963435012) (lf 79168327057424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 927837185984856110) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057755) (lf 778288) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 15838576688) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730843) (lf 7822320286348798918672) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 981894675969933364) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1826920) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 114362363281476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 14227767320) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 1135043453861691456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 9002956940865608237068) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 13086752792) (lf 13892706439) (lf 13892706439)) (node (lf 133053122240658) (lf 138548935098396) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510330785989) (lf 1062954524547579912) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437688) (lf 107763548586026) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838675991) (lf 7379400270195359711248) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 927837185984954414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 860290895269298232) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105473) (lf 8117414170323392626744) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 8043735258429244735504) (lf 270359) (lf 270359)) (node (lf 1026930679425286276) (lf 1008922871206674484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 81372987424776) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 134153707094086) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 11274616856) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 138550679928886) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 828737105206640648) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 7600842270470639566876) (lf 15772016811) (lf 15772016811)) (node (lf 15101206735) (lf 136353267253326) (lf 15101206735) (lf 15101206735)) (node (lf 112434528969722038816768052) (lf 7748515297854340235284) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114909770817673) (lf 13087719478) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772698647) (lf 8264961092519480180776) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248573974) (lf 1004410478975811604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084797) (lf 945859281344233520) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 9664102416) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 9298122879135705120814) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555735073) (lf 1062972120223285308) (lf 53332555735073) (lf 53332555735073)) (node (lf 3318163) (lf 134152767569976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3293509) (lf 1122437) (lf 1122437)) (node (lf 352291) (lf 117653515960344) (lf 352291) (lf 352291)) (node (lf 12101424440460528091144) (lf 9298167921729048674362) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1639378441399517284) (lf 120955406614536) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 15944059559947) (lf 3449251) (lf 15944059559947) (lf 15944059559947)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 8265123242996786741326) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 846767993437683750) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 117659019165736) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439131) (lf 12819185706) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 13288128560) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 9297996761853464100880) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 1135009369000722484) (lf 1564847) (lf 1564847)) (node (lf 942147) (lf 13557555274) (lf 942147) (lf 942147)) (node (lf 3457297) (lf 936852083566051388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 100616656707719) (lf 116553870213144) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410416439435) (lf 1117005965339246656) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 6936804511016068513804) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 878304191582781456) (lf 1171471) (lf 1171471)) (node (lf 1369121227842846736) (lf 109961632350236) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51132995625029) (lf 860285394489851912) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 120957419880486) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108525670547) (lf 9663873040) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279021593) (lf 1135002771930906670) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 860288695843356722) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 134148204068912) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 9298059812248247402512) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 14227767348) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 16376389748) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 120959433146436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 16643981336) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 119860189937736) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 91269397528596) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 783712100156727324) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579221) (lf 9150539909450900865052) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 105012756086796) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615731) (lf 11945787440) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 8264843985735028801552) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 1135002771931004974) (lf 138001394393267) (lf 138001394393267)) (node (lf 1008927827197329564) (lf 12819300408) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034785) (lf 7305793459875714990136) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 8265105194513416765456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630151028807) (lf 1135030259721961524) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 91268592222216) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 13556842570) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 6509830173) (lf 900815587817930776) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 900822184887844922) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 7674692286165279014920) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422538) (lf 9150368772665060474908) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15101206673) (lf 123159530176596) (lf 15101206673) (lf 15101206673)) (node (lf 139104664576213) (lf 108861583835156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936836693155233932) (lf 109964249595968) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957927) (lf 102265856147496) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 1099000914557960212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 1062952873400696880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 1008885487811067920) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 9298276001523035996206) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095471648) (lf 1004413780731969604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3383707) (lf 1098979471933636664) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 15302197380) (lf 100059853537304) (lf 15302197380) (lf 15302197380)) (node (lf 114912455598217) (lf 963880277192015936) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484325) (lf 666609713886167052) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943850287122137102) (lf 7600896313666168111132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 9150593983432754987092) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 945847186716229670) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 16643981347) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 138549740404776) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 1099000916034355242) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 13959299120) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 954842291477413904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96716463925156082222497824) (lf 116553870213172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925349) (lf 1099000918181838922) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 12617318460) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 136347495432216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 1135023662652096576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248919761) (lf 7674692288364302270476) (lf 17248919761) (lf 17248919761))) (node (node (lf 5301985295) (lf 954870333050617872) (lf 5301985295) (lf 5301985295)) (node (lf 63225878454323) (lf 9150485866255372320796) (lf 63225878454323) (lf 63225878454323)) (node (lf 46734814781461) (lf 882810539452432392) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164280) (lf 828755793683021866) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 116558702747794) (lf 1008885487810838544) (lf 116558702747794) (lf 116558702747794)) (node (lf 136351858475176) (lf 9297978763947629002798) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 1004410480989077554) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 103366038880306) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 119856431841296) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953868501719538221060) (lf 16643981364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676933) (lf 5460866824533992112136) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 9003002007648207601732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524455) (lf 1008922871206674456) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967695) (lf 8265096218100487585864) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880275) (lf 882786895388868628) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 900827138327379996) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 9298122869240100470812) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 882810539720867852) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 882806686598234160) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143619751945) (lf 7379454313390888255504) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010609527555859234970) (lf 113261375242286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232471708) (lf 1062954527768805432) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105597) (lf 9002893914660080746552) (lf 2105597) (lf 2105597))) (node (node (lf 1564833) (lf 9298140877041540218896) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 1008906378532094006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 882780298319101960) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 13959495760) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p31106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc25a84af001205c4095845f20fe3e2c224854b18e615a42b3856115ae31f463c821f0ee61674832887f01f61e7403a87c5030d1fa62d985c30b7e11823d6c4e909c613747478f911f1a04d483b45b78b9e170c2df83e309c6137483d84608b670dd470985e51f2e173c2f38f790866211483788330f221eb4417878b111220ec3f483751c26179c7bc84330796029c72d802701623ba411b8093003a17947cb86150b6616dc7c58f5d20fe412a318c71b0c6d16ce01380ff017d0dd61ba90868a37418441943758c6216cc72d80a51dd217947cb85cf0a362114417878b0fd217947cb83750ce23d742dc85b50c62024c00e85b78b8242322d9c5e51f2e0dd43388f5d0b7216dc2da85b30c62024c00e85cf0b82146c422882f0f161fa48418ee9211b0a441b382f0a10700bc84650778b86170426a84dd21050dd61ba906f8bc23e521bac6310bca3e5c2e785e71ef2146c422882f10661e2c3c8837511463e1c058908f1dd121161e583dd09aa41ba1bad0930c2618c42f38f790796024c00e80170bca3e5c2e788451112114423290951f0217bc21285bb20ee0dd47b690978e3a18da84ac5c30b7a10f420d4375846e08e477483751eb9424e30986310bce3de42f28f970b9e3e2c217863320ef0f2c049801d0b9e170c2e0889f11461e2c3c888451066114c1ee852709aa137483b50918b761f7e44f88bd111118c63ef85e51f2e170c01b80230bce3de42f08f950b9e424c72d82ad05463db4774871d0c2a18c444f88a30f161e443fe8833079641b48488e8f000604cc7ae5093805e42444198791114616bc319871d0c2a3db41508ee8a1230f2c83683e51d1e137409a8f8ca11f18543195085883a3e023efd0850bc23e543ef8f6d0bce3de401782ad1cb51f7e02a8ec70fbe09cc78247df8b9e17947cb804700aa3b1c02b8f810bde0064842908f1dd2179c7bc84250fbe1e2c44a860a8fbf185400082350b821f7c3f487fd049e0a44001831306ce0bcc7ae508fa10a179c7bc802f0546396a842d0851dd2015476385e71ef2015c7c084250bde0f3402380190b9e0f84417878b10760ff423285e11f2a08d42f28f970b8616fc846861308be3e1a846c5cf07c220bc3c588890bc23e542dd908d0ce21c747ae83751ed9421602a8ec70bce3de42f08f9500ae3e0421282350bde0f3402385e51f2e173c30a90850c2a08d41568f6d1e0a1c7413982b90c620934821889ea11b0f8431b908b9066422645888a2a10b396c04b83e1105e1e2c3f49085051d421e2f38f78a10b0ae478250818bde182a83ed07d0fd1146e210851aa0ff119423a8f810bde012c1fe507b9f2214cc7c647938f2622b434c504b85b608e42e785c30b7a35dc33885bb0bde17c47c08ec700c2107c825826b20e31b440be832ca0970a047098f0501fa02fa1bac5c106ea0bc228dc51b21023e1a28dd04b0a36173c83d504b805e00ac72d8e1320e241fa28dc3cb0b9e16f4049801f002e146c7cb85dd1f2a3e4c30984251f02106c232904a8a370f2c2e783e509aa41b427184dd1d1e3e447c69085003e170400e84d10352133c2de8017002235dc6bd841b0a3603ac10a81d502c5420684090859f0210947c950839f1a14cc26850818b7a007c00b841b08ea41fe7c5842f1f2541f645e882ea0f720cc3c888a30bc241d47ca50799c2603f4782504b8c66412c228507789a23e3283ac6130c6541ce00b8011011541c600b80110226022a837c3cb20da3a3c00e801107ba0f84271802f1f22396c0ee815ca0db176c01884e907c941ae342870f05e141a6270812902a9419e368817d0a41419610f81f70b3a1f54465887aa0c7149c2998f8d07a219bc09484b48f7b22a43de50618f22228c319505f908a22f43d5505d807e0fba82cc7c9110a22e20b2c64f0ccd057e32882ca81230594009815e811f0244007808e8c73162c2d5463587ae41622d7c6390b5e18d2335d05302b5199633287550cd5416e3098636a0b318a4058845ea0af1c341c05053826204bc10a5019a0a61f7a242c65b09090b261db82c88e8707140e880cb042a04bc80c47418e821d443a1501981aa008c0e281d120311f9e2c884848f371e6c3f3483f90f220fa824d0490fd1213645e8844800b1e2c41d4003800a000c17e884ca0ab20ec829c8bd112941161e99044908f22f43f4483d907a211a828c0050002185414748638f26218a827c5ef07f941363c78896909b0da433882e290031e4c400483d8f1e20f23ffc3d30bce21323f0c7e1117e1ffa825c845209322f444f5047917e1f8272ace4d055e3952822c5e30a020fc2162c3b70589213621c83ee8f2f1e5c4265043917a1f7a820c8810f6f22ac3db503f845a03340f2503d82ee05ec011503b82f205d401150398b1a039c0718023097e15142a1862508bd40de38181a10a8940d606c82d1021140ce030826a878b0eac1e2503182660bba817c07b0102008a358c7590eaa0a5416446ab8d621704355502da05a40bc1a78339147d40be8168c01066e297a816c34b066a0d24522502b9ef2135c7c65029826619f4177502783f6080c0f4502583fa08140f45023884a10cc7165021863e0d8280fc7590ea20a641c2501d8eb21d440cf8382a03704cc01185cb05e123ce1a4834b11e5406602e8214a02f00fc1f850158076058a809c22b0785) (ReplayFast.packedGroup 6 0x4322866c3d921991fa63bd87e8a14b185c852507b87ae41ea842c6872109228e1eb88a2a0db0f2c836479f845e1e7a3efc3ad0fbd35e61eb8d788c5f0f34317479187a61e4282ec3d320b9225e2c6889682bf0edc0af50578766415a81bc56b206d0b1e1db82c68913164424443ef87a60fba2a0c58d0a810fb61e983ec87e30f4c1f843eb87a60faa231c3d708c511761eb845c88b70f5c22d44838b22120a243c591090d0cae1da832a865f0ed41974331876a0cc2265c3d909950e1e1d9838687030ecc1c0437f87660dfa269c3d909a513361ec84cc883b0f5420e45258b1e1492291c58f0a4514862c78520865b0ed419646b181d21ac220fc3d5083d106e1ea841a882f0f5420b441987aa106222fc3d708bd11861eb846089a30f64268451d8b1e147228fc58f0a3d16a62c585a88a9316342a445458b1a15122a1c58d0a85151e2c685468b4f162c2d345a58b161692871c3d521c5432e1ec90caa207179484350678b1e419a838c3b520e141160219044a20319443345093824e0b848498154a1ff061c87ec87f0f8b22dc3e250fba06611123ebc7d703ed43e601883e2a1ef171c35450f5901e21c64428870901b22dc40650f380b20852878c6510cc543be0368dfaa1db067c0f150eb84ca099c00785bd047d22be34b83e3106e22ba874c1271431439e2ef83f0a1cb01540308444a1c701842ff841ea1c303b4074802287c70f2c1f150df8b061dec2ce50dd8ada16a286dce831e3606cc729501f834e407a7e8cfd109c2137474c4fd19d4a13a47e844cf87b2133a86cc3b701ca057a7e9c4e11fa5435e0d480e104291f4e41687d28b43160c2d04e779cee3b340d98e46a1ab38846f281b31bdd434e326864b0b99284e43f88b5916e22d2508c583043e156c2ce43438686434c509833f1421434e1aa834516250d0e1ab834306a628fa803c055006a02227efceb11fbe137c8034a19879600c40a9909d07c5133e34384ce86830d0450c50d1833a032c0f150cf8efe190c39d4d1f9a3e371c26f8dac9e933cc474384df1e91133e09f84ce980311142248475083d0e0e1d98382963300dc02a80888fdf207c3f7434186820d4419e8b1886832ca41a08c00948b01141f84a19948a286419d8a5ea19b04d426850cb8b1a163c26545fd8bfa17e43b642e184720b82864c70507051e8e3bf87a2a18f0f6426750c591361e9e43c87a6a187036415f438587660e12860c3b30e0a0e1285fc19f03d142f63b8868f0e4d42ee11680d1023d0b2e1db82caa1731754306428b846e025c14550b7858e42d632c86550b990f7e1e583de852308dc04b82908b57126c3c385aaa1671124222847b083d42c68588fd9085a3f22858c433084e3faa857c4330baa0f8a6f0c27f065a09b25e2cbc51bf603fc7254bc58202040c6f04ba9a05a28b451d8ba306aa2ea251dc33d068a2f12516d02d147628b419f8a2ea15b01040ad50ab876619e433e8386a15300bc85150a7876619e433e8380a14b08dc04f8290a14717641f2507d8bb218541e58237012e00bc148907d07c920de43c8836a143179c022823ea13f1794354509d90721efe40f87bea13717142e38710a06717fc8195099829a06fa84bc77507851d0e06880cb0e86016401150958bae425a849c1230f7542361ea85910b1e107a3fec09f051d048e45e87fc823b048c0fe811ca10f010411f5085827e134a18dc3af063517ae2f588308fd30eac3f4508380560f8283fc02320760ba4196507b814e117283bc58f207a008c0cd8214a0df20843f8c8cb0fe1418e2c1859f037a418643e904b91861f326bcc0a708bd35d6312845b0e0e17324a1c7030ad61cfa242c59101e21212451c0a708c1225e38384bd0a89220e2c1822b0fd2167c422c8291077221444147e984560f1a3efc6ff03320dba3d6c3b30e1a1e8e325876c8f3f162c2b785a88f3b16341d9870f0ed91e4602183ee8f1f1a8c39e478b8d0e04fc17741ed8cee173436186ac83d707ac0fc81ec8e2b16ec3ef86368de70bfc274812702a91bbe1a8834117f518be2fa804f07fd17ae45f87a28b6f1944333407580ea3e4a1bac03b02b505c63098f8680eb0dd4709817100e916ce382876c8a7f1bcc3a986ee80eb17847ca8d791aea17947cb83751c26179c7bc84330a7e01d47c38613079e173c1f088310f1e225c4198791114616cc7c585cf0c16184431785ed0bd61b5438d868f0e2a1d3c464879f10f616645e4849b17b916ce2f385cf09161124308862f0d1e2f2229fc02b210d01d62d985e51f2e170c2df807507960f447bc8f8d0bbe3e5423085330a7a3e4438d894309031dfc39c407580ea421a232c78f0f22225c451860b0b6218ca03ac5b30b8616fc03a846082e309ec78240fb90d6232c3e0407580ea17947cb87ad0b660dd470984330b6e20bc3c5883b07b6170c2df85bd08be41fc2248c730a06142c251853f096e050c63a80fb008e012c84240fb87b60dd42f28f970b66384c21985b7105e1e2c41d907f08921194418878f0f46170c2de904f1f0203ec20e816f00c201e413c8ec681f70dd470985c30b7a35dc6bd8d791f02144c20e848110d6017c030879f042a3b1c3e0821704f2061c03c40758bca3e5c3d685b306ea384c21985b710621e3c3d1882f0f16217441d83db0b8616fc6ba8d790fd2149c29990631f1a)) (q (ReplayFast.packedGroup 6 0x3645c651118ee644428f8c2cb04a609741b151efa1c20b2a8f6c1f5021147ae35f831aa39b124c8e651e98116479e00c815aa3cb1a4c0a68eb0a3c71afc8b5d16b10a9478646585cca3af1d4c3aa91d690371f4440d51df831a47768b08104a3b71f143ea47cd8aba1f328ecc2950591222e826888aa3ab094416382c50ec647528ebc25105964756105832ea3a712dc833511581e244528e8c0bf239f1ec441c51cd866e459a8e5d04d106147260328241050d01f60f5902503d2046c01a807d2349471e01f90e6a3170ecc8c551c5806a430c01151c3a21e44128e0c2050241466e32186609423087c0a3919b1421449e1159126a37f04cc0b051bd83560e0a8ddc6430cc946e62df85c90d5946ae14c91aa880f101c24341c1838246de3e88828a36b036c08351b38efe19a28d8c7870cd146be3c38638a35b21ac43d85a0a3570b94011512d8f0244b28d4c19b033a40ba8d3c293218141de0669076a2eb06548ba51a5833606740115175872a45d28d1c16d031546868b08108a33f067c860519d8b42466e87e818ca3331d4c3ad873ea32f1ec4453519581e2057a8c9c77f0c86198a8c8c64f0cc5463e364876ca31b1924237518b8e120e0c8c4c6810ed90af632482bca30f00bc06151858e1a0e128c1c293118e0814860518187361dd41e2517f843645ec35ec3950d7945f63bf864321e145ee2ae87730b3d45e614987510eaa0e1410288c6a2ef06548bac6fb06e145ce115877b0b4145c6394916f9152208a8b6c251065e082c0af516b90da145a899c06f021107ce06b81f3226545a606187b10fb9459e114806f22cb168487e818a914341344505163807e0fb28b0c7c50f69457e82085a0a2bb0f0c88f818aa2b740ec1975159810e04728abc0df08e145563878548a2a71994159811ca2a319042e6514f819e0324011514d8a92151c25b857ea2971afc600c1730a2d1af637d8195075a15743b9821f0b0621ec43e8815209622a41b8836f037e070439487271802025c30a8671024e18cc44f88470246222414782e10d7a191c4475149a1a619a28a3c0e5118f0a4c16447d7a0961f5a3e9c7d3118d45162458664a28701541345111a222167a8a0c5df07d544fe0b7818aa27b08bc31c513b8342151a89cc5ff083914c60cb85570df214c289bc1ab0e1e151a89ac7630a4544ce1b88289059144c6414883b0b4144be3dc8828a25b15c488e512b806e08fa894c0e5222d449e3bd83c5224b21142cf5123809e44863c4882ea23f1f24414511d845e16a288dc8510f6544660728293222f194416451158cb60b2215fc649057d3d267e88f488e9f22a43a75113a20a4446394910f915221f2886c8291076437a885c8370fb544263f787dca1bb05bc0c350d78f3221ea861c05100a6085285bc7950fb542be0fb8890a147193c2435097802e0222457c5db115d420e2018522a0ff036c08450658c9e19a2831c55d2209413e24e8664a07301b470250358ca20b1a809c81d110d378609f868705e135d6454872a98031c9c2eb87288e8700ec3a14a3b81c240e2467c3d7180123366f0826891970ed483f48c98b064192461c3b7216d230610f90628b3b1ddc2ce46318bae18c2441c3ab110522fe2c590dc917b163486b47a3805642ba380c7010f4522de1d890c286870cdc51d434186860d02458c3ab212d22b61e590a291570f2c84147fd8c2e1ff2442c3cd209d21e61eb8d748de700c4379478f8efa1e3a1e3c3ab078d0af61d882bc851b08dc146428f846e0a3a42cc2272069167e2c1859e87ff0f341ff431d875e0c72127c235049d092e11a824a849b08d412642bf87620afa15dc3b1057511461e7845086330ebc18c436d875a0db2160c3b105810b8e11c82e2905b0eac80943c387560f0a1e0c3ab07810efe1d583be87c30f2c1f043dd87960f721f2c3cb07c912ce1e884b287fb0f341fe4401879a1002257c3d1095d12c61e884b08a5b161429645318b0a14c2237c58908dd1f6641687d8905720b4415481d905a2072408c82d10211fd641687f483ef22140fb47d1910a1f4240fc88510b11ee644287b88f9322143e4400d903e00323d8c81f0f611ea640f87a88f2b21e43ca486590f2219242bc8ab10ad201645b880490db22dc4364843916e210a454c8c3118121a64618868902f230c40b48039186200a447c8cb111d1e66465879890e7232c439486b919621aa428c8cb10a1205646588149013232c4044893915222b2409c8a91025212645888488ff322c43fc47f7917e1fda444c8bd11111e2645e878890bb22f442e474f919a1d3a448c8cf0e9d223e464874e8b77223c2dd488d911a16ea445c88b0b75222644485ba8fbb224c2dd47db912216ea0fbc7db03ed1f663ee81f68fab1f640fb47998faa07da006c79900191e563ca800c8f1b1e3400647898f1200323e6c21f0b06167c43e88c30f9a06540df88c10df61c9c43d88cb102a0bfc1b75107808613f41f84373875a0dca1b7c3ad06dd0dc61d683708a5f161429745118b0e144228ac5870a29144e2c385128a2f161c28b446d8b1211b2239c58908e511ae2c4846a88e316242384453879e114a227c3cf089d12d61e884b4a20b160c2ce45998b0616622cdc5830b35439e1e990e6a1bf08ac86f45ab8b1616aa58cc2811631405e1e99016948b0f4c52250c98766) (ReplayFast.packedGroup 6 0xf1a026c235013601340064aa387660ed45d08ba3071a2a8a67ac529096933ce3cd88388f771e243dd4ccf999e18b495e4cef8e3a0ae45ab4ccfa566343c6d88da9199e347468684e919de35fc1828a2d07660ed41db82ed0b92366c1568d3d1b2a376c6a94cef879628b41d983b505da49f42e4826f050a366c6778dd91aa64adc69e4ccf879636c494f8a2d054a0ac46818cf509ba33cc67c927d04de0a146678d0b19ee4ade02487a30be20ae44179043049933ce1578cf3060a0a9467a8a2d076e33ec67b8ddb85720ee45a44da999fe0ac46d44d0f9a1e0ac46ed52a780664a9a956c013003a0352936c51b07c936c61d983b523f50b5615c82d49b370ecc1db92c09b0f1b5c34b46318c2a18c26bec52908a535a621a90809ac3030c2ab905a9a7701dc862860a907b20f42284d318cf6431a691c71b20b533b633d85cc99c72fe41a28c4299a700ac1f185eb00ed28b65168d2319a635f413f8d7699af185c88490a499a70ed41db8cd321d509f613e802b107220c43d4904d00f20d1485c4cd3a55a49b46e68d6919c64b146768cd7257a0a941578cd3259e336a676d2c5255a49b46e68d6919c61dac3ac8ced1ac2198c15282af1a624b3c6c34ced9ad200ac67692ad24da3734671826f07c217bc1da8831209a34ec85c4d699b9a49b49568d9b19be012c216827d1afa35a46a292c5113635743d38db119fe009c9684db1855a0a8c6c192cf1a5935f61da83b721d535a69568d9b24da337c21685ef04de33b43054ce3884a10cc6714d3b8da62ea2676d2c31b4e17646ec92b719da0a9469d4ceda586369c2ec8dd9255a36c49368ced084e35f49628d69259e0abc6c952c3a4da4ab41da83b70ba217542e98d9b1b52337c21690eb24da4ab413f8d71055e0a946c18d2d25864b3e17a92cea4db0a0493652db88ce31c296cc85710dd05760ef815ca5af05bc91692d5a0b2061a969c61d1af143a627490e8a5a303f403b52cf87660da42228baea59b172435452cb81fa02ee3c487ab01754b2633d813509f2431a963c00f00320582939c3b524e54b161d983b5076e0bb417585c7003209b2961c3b3076a36ac94c8d5ca583029414f52bf812e02fa95ec76b0eb2198a957d2af10614aee1d983b7257318a4058829e912321c4448488b91161832954c615111128b65168d230eb20ed43b38ce924da0a0c3788ba91aed28b66918759076a1d9c9548d19256e1bc46bb818114594ade13f9274a5531d641da8767208a1ba41b087590ece1ba41da8d77255229dc1a1c34318294ad62e2845e90bf12cc306904d10bd4ace1d983b525314a16942860ca563162406f81f692a3254419f8952a55f413430552ad876a0edc955c5ff00c209b2954cd771baa1b5c6e652a781164a9600b80d4a547015c20e52a18bc613ec80b529f87660ed409f868705e54a7601c83eea537174431952998cfa0bb294bc38d176d4a5604b80c2a52700740b0529186d21854148528f876a0d8280ac1dd20294a3633d87330d5d4a2e2ef9278a513078c0d99287954e2a941c78ab0a50b1b4c1b043ff885a17bc02583fea50719d409684b2a50313e493fc13502c149f61d983b505da0bac2e0927b802608fa939d27306bd49e601c83f0a4ef19ec8665275876a0d72939c7590ece1ba2938c03724df179411f526d876a0edc02a8264a1471264851526b873222c21d6c3ad0df6223a934d26917720e3c5d7526987260e6460f5267871e05cc35f82dd066a0c6c458926590122082931c5c7083649862638524a4bf1e0c33151898d0a462292ec6fb0e51476601190e123b1496e2f1905ca4b30b24165829704aa17328d7c231093e46ba8c6c0df2319495e3a987630cc5495635b816f0a2d47d62a786f90ee6087c8bd839d23e9494e35b816f0eee08940c387c10f8a21ac43f85170b420fcc2458442a4a306ac3878544a3ef1dcc8fb524f844a01bc249919ca49b03840718022a49715bc924c785223944be89783c6a48f065437d836ea1830e8486052458d9e0cc2921c77b248106be10d887b11021e643db81af020946d611484912369490611484930b410c7635f8173063948fe0b786b70a2920664068818a47b443c395523b8a9e32b291cc139004520462d092351022221a91bd03d0a4504f61a2813ca46b0d140b686b9063948ce0be8524a4631be4888522f844a062a916c6b70db904f60b69224827304f409c8214a45712fc2bd5229896e1472913ca790aba2832912c77722cb08948b252238446488a2d3c22f0ade169a911c3990eea0d241e1440781de193c2035221833e0e1290fc7510cd1468e03791a2a43b271c2488c56a3d705cc8f5521b83a6414a8cfc3a3233d43260cf90c8a43319f43565099832e155484c51a7833e469a8d0c1730d7e07dc407831aa2bf03b412e82caa1af08a48af81088fab086c0a2806f234206323e7c4b70a411f2e2c1816f21ae168207bc195075a086c3e581bb01ee03f43ea87c503051f2e3e787cb0f8a1e6407c8182a42f177435452158092093a909c20b06614846037818aa41f06fc906c1f10305482e0a28219037d482637c8728a40f1f24407481b903606fa902ccb10aba2bb2901c2f120d61a1c2a25201806a022a8ffc8571101066e0cd815703c947f616e87dea3f704cc17551f982fa148a8fbd10523eb443c39351f381b6))) (q (q (ReplayFast.packedGroup 6 0x4bcc6de47ef8266056a08dc11b1a361fbc0178d2f1b7b1da43ab86629b3f179c52247ef9b7a1fbc6e943fd88ce0ff2697d3191b451fbe08d8d1b2632373c88685d310ea42946cf8da10fde19bc04c83cf0b16163415286431a5e15ec11b8617035a45a2852c11b1b9e44342e990dd054a190c69980972149437608d8dcf221a174c04c90dca21b346c08d8dcf0ed21d5c3319319263636fc6d680990baa437632190a58b1616342ba857b09aa06b41f29007a39e030a303c607106136f63ab87690c5a198a6ddc1ad0e2615e26cec4331155348e2f8804904f20932652c5d5194909f6219827c994b0f842178dc090eb13cc97b481d84561dec88683c68dab473c1f046958b16163427d881d10e9046e08d8d1a85232bb42a88cb082370a446e586951b72046c98a87570eca1ba42c68dc50a5232b208dcdcb05221a546dc93151b9e163c2c68d211bae1b546e285291a46367408d8ca51b76168208dc58d0b22324c233848d1b5e046c63b4dbb8b1a3674199887f0f8a43745394d9d844a29ca08dc0b5042608042c6931d087233ac6e0811b01fe277a691c58b0b1a32aa690cdd70dae35ea256c4ad07f61e2265ed1db030902f603680bc8fdf163c2c885f10bde34848718d9c8d2b368c3b282910eae1ba46e58dcf0b1616442ea802f0fde0f944178839106220cc00287b1209a42246eb86950dae36e46bd8cbd0be2348c6758279009236ec97e8cd301ea03fc2508dc09b77373c2ea84210c15348e14292f51a46374a65ecdb9013200bc6e7858f0b2234948718cbd088a0a0c80380f5017d32f66b08d251b7232f4675923308ce37046be8db584f635426bec04b084a17542c58591094203d46694d618b1e164469290e31b5d32f601a82831097015404647ef89c6375a34acdd7005e17543af87570b16163427183e5106a224c3f78503197a32fc2a785510d2a330457b866d0ce219bc39e83a3264e358a3f7c4e30baa163c2c6813509a619b434a871b0e3e36441578dd285230a4468d90451b96212c3af8d611afa36922aac58b0b1a15543f74da5a19637126bec4d7259d358686580b50ebe162c10082090b1a368429492cf195615642ad8caf15d20e940f4484ba19602d46da8dbb1b3e135c6b08dbd0b160804104858d193a327c2a785511946212c5724d61a19636d46dd8d9f09ae1d7c3ab858b0b1a18b464e8c9f0a9e1544651930515c9212e39a81e88fdf156c65542918522346a3f6c5291a19181e8268606852313546e7850109f24c8c69c87ef1ba61854425932906ce0a4483e87ed1b42367c6d287971af9212e30a85d109f2140426a90a51b7235846d085291afa212c4318d0d1abd358601783e5105e20e4419884d0f6242246b050a59b763694017926c8fdf372c6e784d50a0213e49918d391b72185c8528da10a5235f4427884b0fde218c6868d5f264a4ca2852c6170baa00bc1f2882f108e21346be93252652358c1578d8d06d24292994c67d264f04cc178532586ce0a42991c50109aa0a946e98da31b960f2c8548833211220e43d8882f109a00bc6e785d11b72358604c861308a602646b052f98e42416a8bbc285225522b694a91cf115921de2c6859120f521d6950858b040208242c6904525f1207639b857487fb013c2fa83fc8fb3284c37046738ce21efc2ed83cb05fe1bcc09386990d2e08640cb867305c60b842ab852f072a05b443a8877101a20743ec9235009a45da430c61310c2218c424883508a60004456508d80ae4232227c6130a52113a990c4f521954c762c7859126394c7e5ee8aab0aa22f6a98ec0570876106298dc7330b16163427f8574a633177c8835317887e4a7298ac4f725ed4c4e2c7858d0b22117422d801d0b92134a231c58d0b2202c43148462a62319f417847ff808a1ffa987c8a90e494c368b78724a617163c2c69084a6130cc41b042bd81be0af2983c58f0b1a32942a78ca882a342740a85305874a1cfa981c1ef0b414c06115877b0df2153c1cc926b25ff45bc39352fd8842163c2c88dcf19d610cc2168da31b5e106420b800f0b7a0fba2f0c5e1210d4bde2c7858d25ed4bee09990ac9a0b135427484df1a223414865c67b21954be60f18576a5ef04d4266508587b2421297ac5e122554bce2c6859125e3187422d52ef80ae1062395c7730e554bb635b816f0ef20d541e388250f8a21b445a818b25d7145c21686e0a5d31c3c0d58384a4db184c2ec926c8ce719cc37d82e2a273018489c52e7892a121a2cec5830ab21a342ce92e594261b72971c7830de116ce3bf85b2a5c309ec30552df809e09326bec0991af9205e40b836ea5bb05543de87aea59f128c2a592cea5a30c1c0d99068a59f1504962c52919394b0e30e845ea58318a423052b7813202fa946c5750afe49f60d08548a46717bc216804b07f9460604c861308a1376e18f826a9bb317c490a478da08e1e326d4c0991b37184c85b4d958da248ca6bfc5bf0b7a11d420d801708bd354e20b841f00ae11223fcc299034e0dfa3f1c24d05ae1fe43f14d0f8766077c6874d3d91761b7268ed1810f322082686c12d1a19343e39b83a69a1b19d425a4d0b8bba1aba146c28d1a070ae46a64cf98bba4a3267bc36907662ec25d5c7790dba0f1c45dc82b11752e8651682350ec21d641da83b70d161c7439d8b570e2a09145d5409b8ef2) (ReplayFast.packedGroup 6 0x134274fce991d3e109475653d98a96151a9ebc47127ab0fcc8fc53cf82de4f3a460c1f111814f4e0b69350a24b1dec892882ca7a31ddc40853cf87ea1adc28b4811844a2042858c5630a8d408e8589022a41345bc90450c58096431484051cb844605141cb91cb03114f3609d82149aeb35d441147218e421c747ce53cb8ef645729e4c39726e94f1e1898360a78b06ac0d184d0a7871ddc82cc18b20b21b729e0d20724694efe0be832ea77b211c9ab53bb8032022a9dcc4930eee410611485a12082041296fc5f525bd4ede1cd88b0a76b1a9437453b3827213420f7c1450305063637188b90f9206260c681ef0311483e10d855d117e418443f887d01fa1f14825920ea76307c40df50618aba22fc83081c2a75f1a3c0a28e94a75b1dcc3e653ab883603b416253a994c630e41aa8c7a9d93068c81749ad8ef245724a8c9ad12a20d141a7898e935b26b45ef833712c137d67648e1704e637d2764c27b04e23b228aec22322b94e9e0d58386a74b018413453a38be2348c80cd0190c1549963bc822324c94e861e188bb0dc14dc63ae875526e14e7e348814b1d5d4b9634792e50b414e76347922ca04738e48118e289c5f38bc71e84251c554e6e112939aa39b05b48e6539b8d7205b43bb85a110fe4e663e2880d116a4d440c382ff0db94e5e0a5869106214e563aa87630de14e4e3b8868f0db94e460088017011942be3b886b902da42ba9c6c22b27194e3e111938d891a4dca9c5c05500a60cc29c4c777270f08942d053858a961ce29c1c16d22c918be3f2883f0c5d499691a926507854e061119372a6ff43fc2d0537d87ea145a9bdc18703e206ea9bcc22b26e54dde1058118a6eb437c422882ca6e71dec898882ca18b431403b53718ada1ce29b7c13909a503163aa87630dd1030623b86348003031400080c08bd700ac2f5536d835615222f5c0770bd622aa9b5c68f06963dd23ddc7bb02a94da60fc820502314c9601584330092348c9928076a6cf08b40f1536588ee35e29b1c16f22c94d8602b841aa6bf4abc1f0535d845a04626edc12702fd0bce2e085bd063e376c00c82f29477081451d4cd7879e335a92cd0b524b14676112919ca43f1d7490f47cb844a1f2a8f8c0ed23e1232e2e588caa6ab1b249aa4d878ba6361a837c22720dd4be62ec92f8a65f00c4997459d8ee21672970c5d125c148c62a79230a34708848d151e58abe47928b3c49322cd1f361c987cc9b6b087c6da409d8baa02722d9c3b30b654b4601692d0a67b00bc1f2505b8bb2416a958c3b1256133e62788cf8a5cf05e499e4dd984f23762930c64f25cd491e3649260a34f0e54923517b8742469a45fc21f22f51e063c088bea1530f2c85447a387961e8a3fec2370ff920b63bd882ca6b7050c8b4527789f249da851c0e72145101e24a8406a06f163481b535983f2081408f4d9d8baa3672599cb3309222cea9abc0970c2a0a3a0aec04102b94d562e5903d0046102c29153538a9a437a03ec22d00f947e636891f8a69b15a49a653518d720c6a9a7c59f23fe11c29a6c4b7269706842a253498ec61d7434490d2a68f017c20c5345840607ec0f25263803205dc93153438bee106a9a0c05b04294cfe99f89e1091e325299fc493091a276299ec257065d11b606d849108d94cee99d8de59bca03fc0818e509bcb37940808e04a6773cfc99cce3101fa39aa837c2d1077e41bc45b5321845a038c10a52738be209328d6d10324e546868c482f0a1f3088c0c34db58aa244126b4c21d044e088c4a64cf58456088c5424883910633d45df814514ad33d60a68147145d220e5048aa702962b32432c38b071a2aba3f6c2dd061918a631480b10ad611823cbc64d04d9194e32985cc8b731dec44145018efa1ba2258c231093e047a234c21f037d113e3bb922c82ff19c4170411b8eee08948d6923e813b109487c40939ac20f3410082090b1a16446b49321013a34246e2811b005a050c34a81e51b9606d40bf844f1b72118c22e8d39012608dc0618ae915c612b43d5444f8a522ba20bfc58f15cd02766b4803f0bc60fc404e85d10562374a04ecd690bc635849508dcb10ee36e49908dc50a5205fc6e0931719d6496c210809d113643749708d5082ff16342c8844e813b35a49908dc50a02346c09484d52542372c43b8db90a52178c6928d610b1a1644432879719ea1fb425885b50b7202746e9817f1b82113e2338c9282ff21dc6dc83cd262e33ac02580290f2a027c1558d38813b359c43b8db90a52332c2c0858d089e114c2338469013a370498b8ceb14e605fc0c091a11af60c7c6084cf5825233d26b4cd6922d135f633d84d29ad335a49968d249ad335841f984451b46291498a85d500620f8c418904d148a17546b08ceb1b6a35f46b48dc0a66f19f4354533582261282999c5e504fe08fa998c2850119369626f8dc4948b29146d28da309d2375a6d2d33109aa3692998ca4509be368a522c5e709aa2912997c4df07c94cb61409270a65709fc8505325a0861e82991c23705721ff2420c7a910814b1626b92c4a63b1da43ab8668a637177c82e5315884a368a97ec11b1a114aa611b85d125514bde1a492cf830e472e88f83c2a2d336f408d82b11a11432e27890caa21b472c85c50dd8be217bc6b046318796138c318908b2151429615c87e29a5f00740ad411b8236)) (q (ReplayFast.packedGroup 6 0x20440ad8509236e2b846458afd17bd2b863bc8ae1190a299c63f944517a12b86327875d0c8a4de41c49269219e2b845e951b7987a29445dc939f188512c63b19343082e01842908287047a12c41b04ffd977a455c5a44ffb9fe63f3c7fd92c51ff942ce85985f708892bfe1cb946d236e070a57ec77b04564dcc1cb8a9f15be2bf48ff8af295eb12344984ae184560e5ca598af515c247fc57f523987324daa4a4c21d072e51b48db81ba928b4f6c5f041c1843a0e5c0e0946c92671dac3b4876300c614941ec92389233241448c89451266506c4a44c5b98b631b45e191e515a152de1c68b46a96b0e5c1c58a8ea9670e5c1cc8aa0a947188422f5457a946515a488cc65159e51545e048558d6e215247fc91f11fe0e5c48854b18cfa427a981c22b23fd21561fa847110aa2144436887b26064df2a57c76b0ed252b605180a1042952ae007801101e552a602d841aa94f0b748f554a589be1e8aa51c5f9050d528610f91fea93f282ca2a8a30a38307e48e0540787ea501c9be549d8a0a142c33d86a8a9372044284549998b64e7c5e15497989e311c2468c38a34f0d841418d9502fa12c64088330846308c4326864f0ec612c49ac811d041603849b0852507b2193c3b587690ec6434c81e9263234d5256112834f28594db611291fe925305143e9491d87b20f5c494936d1239517e0fd945ea9270d54975549186aa519aa47c5d5291b10cc2f5548b89864d22a44c4b921a51f4e37c8557032e1f4aa43c54f17b550b63478777285952162a881971191520e0b686b9044a1a3c9cd8103278552062488792a88b05bc35b834f288951fe1b08286a8fb155c626547b8ee208640a3868d25a951e62b084bd24a151de33d943ea88f15a4a235443844a4fbc43f88b50eba1d8c08d944324594e660b686b927311f669f786b70fb151d6112877323fd42661cb90988a27123c110806f0a2551ce3b192e720e205f49a188110a491cd639a86aea8e3207c414451387ea05bc8ab88550f8a210c4368185086e137c28951ff891a0fd42d091ff22ad51be06f848d22d551b610e8397078551ae11484910b4151a62459378a8071564a0153c986964f229fcc49b0cc94ec60a2839727614bae0b786b704461de41cd88b122ba209443688b525d54ec610c93b1078543e611187790eba1d540b692d521f21a2c9fc5467828e088c1cd855f11624ec641288290f8a1f449d847d3837e1f4c85e52d582da1ae496a5465897207ec29040fb81f648faa31c32d065605e4134544d8ee60514a26546184160482a2fc20b023d34f61aa92230d1e34f2a21c4a3288506c63bb82250b064fbc9bc937f10f606c43cc545d872203da3c9c7770f25516e25c8520a8b303f423454558ee25152a2bc26d050d515610f9448a8a7024474950fda1fa4412a28c75d0eaa15cca27c69f0e7151362ae944a9427284c36f5449873a5122a25c219220a21fc43e87c520964ec69d88186a8931574347942da85a44128d3d24d0429206e8d38395032a206a329c6570ca54fde11093f6a88f12f49a553f9a7f21cea967c223259d145645a85150d1648b2a22c14b0d224b52967c145072e4b3aa21c68b0d111f863f082e2a88312e4a1fc5210a3a05ec20d543d87b20f5428e51c982fa0cc4833881187b21a1c2e647939022472409e46e38066023228ac6bf02e61d743b1886d101a1452370d3ef10fe22d443d858302de1adc03b922d26fe1b8444787a50ba61c5c183879287f7107c02f8330831b052c0c64077844a4fbc43f886d0f8a1adc0b78517244a061c1fd802900ed0636348818c8a2b14548f584a305b61a2236fc6e30e8a1b7aa1dc7370d5550e635b86e0a86f12e428e54358b9a50ce25c906696e32dc45bb543181e608522ccc68f0eee1662a17c21f12d916662cc942d90fe21f445a88a90dba1d2485e542b8696286aa14c34917bd3ab62918ead0a39320e6478c830d222f4aa13ccb50d222f82a12cc7d091a3262903d2070635508e7ff8fcf084a3f92a10c54904061492a0fcb9d173e2d5c9cd8b5ea83b052c0a38a8ca1ff08940b690fea837037c8b5c17322d5506637c81970e4e1f4c0df4b7196ea1a345b854178d262f7aa0ac68f0d1a2d42429c8a910a5504e531848d14d90db637d836ca823177437451c3a3864972a07c8b511524f9a9c0c355270150362168470a7cf1a3c9f3540b970e2d349cd8b5aa81331ec602939b179145ae1fa86bf22d5501e96c8470a80b0d3c1aa8b0aa8070e649ba540182da4ffe3b99164a7fb05b41cd89ac9aeb1dc491183990d1e35d29fdc6d71ffd4fe63e28389104a0f0a9b8c6a726e14ed63aa876327694fde03793dea5ab4b5436e53f58d720eb29f9cb8509222dfa9f8c4a10cc941860a29060953305140a58a98a7df1ddc2d053ed803a006407950ffa1fe166a508c55b04420d3c3bb88c101fa2842460c145069e1ddc460937ea7d705f41984469828a0e7445f855d10fe21f43e2904b030a07c42345061873a418291ec7770d1e48f29f4c1730a2948f62ae88bf073a48f2420c2250b4221f4825814526fe46740f880fd03750ffe02583ff108201da45cc68f0ee21f0c3e488a911724f9e39287490db91cae454872aa7cb1dcc2ac9104a7c71edc08253e183f215128b5d16b08e14f7e0b793cf27bb03ec0c553db8aba0e6c9ba4ead82ee) (ReplayFast.packedGroup 6 0x245451b88ff15be2f4c5798777253a12c43d34af3a82629d23d3c6652846190c3d34a378c9e021c322848b156a059c0be8adb146e299c5138a7b1502037c35b9406946f021c51b8af1a6d6294251bcbd30eee2ad40be864f096319142588a35869628dc51a91ff14352b6e043807b0c9e4d0c11e929d050a5364531491594ee206e03b82d9010e01ec327934310362bcc47f929d122a0d3c1aa949728462ee248ac0870c9e1934325807b268623fc56f929d00ca2454332864315b6525c64282230ef22bc460491cb25d62fca56dd4231909245647f929d00ca08943bb86650c862454912942302de2b6c5e69449190d2456a4b8915284a4f6c56b4af3903601dc16c80870c9e191455a8af302fa0d3c1aa8bc3044a1ddc5dc8b49177a47fc5e04afb884a4202579c07705b22ad40b3848b1036021c03d864f2686019411e929d244a0a14a6c8c78956b1d8ca62481b80ee0b6440d8bdf0692314240dc08700f6193c9a1881b11fe4a743328643156a32c256fc763234e51ca55acaf315bd23fe3208664903732c424580870c9e192c326823d0c8a0a145ef947315fa314216ccba900ee0b640438a63185601da38bc2dd10350b665d48077010e0b64320929d0cba1d8c321807b0c9e4d0c032864511fe1c5c55a945f17f2148ca11949704463024578839b25d626b40b68c1895e32bc49ef8afa981332e49ef8cc497f3019432786450e2e4a745794ab585620b6238bc71718822b7460493fd19191c5e2c182250eee2ad41d786b902da04f49e1922f292e50943e089ad0e2e223a55acab517f24f6c6064af3a8462456a4b9425091a4f6c57148ff8c824a7432e86430c9e4d0c63d8cb10c9e2bcc246942285b32ea4a6a8077010e01ec327934300ca0b641e9866509162454a6f828529b223fa16cc07729aa021c03282d90cca122c6158bf9027a3102615c0870c9e01ec11e929d29b521963b88c6c85b3534c03d80870c9e4d0c04080650ef21994245823d253a537c1c482b529ba0b64a689135053253344328c2a85b30b649128c84a9bf4e044d6816702da05bc89a8c18a9bb021c03d864f29b74d0c14294d99f023e4c2128f78922b525c48a813d1255535603b8ba929aa1992a6bc8b119915356a69808700f6193c9a1806517be31442458cb10c9e19143bd8afd299a44d2a69c1130cc9534681e9134a99f3e2c7bc84231f011f8e02787e2983f0e4460f51c38aba470aa66c16728be122c8b253cd8ed61da409b93cca60b1d743aa83a50e7e1cec2b986ac8ae31d743aa85712609532e14c80b29d93069c76454c98eba1d5439d873f0ada1ab2a63d03b066153161428281065d1b6e5e98a0914c224a4347855d0db61d248fb54c3865a0a0c19854c1815a4b9aa5fd06706c152f63bc83c2a9771d8ca1e852121a6131c9aa54a195a230941ca8c6ca40b15446264cbb99762bbc1c78abc99774f6c1c68c3295e72bcc62b93db1975323e9028cb480ef01dc647949f8cba047218cc16d0631323e158807695bf323c56f93db1885518601082f0a81317dc20f4fff9ffe15229d0c77927413ffe2a384bf0afd038e07180629c6301743cb4e2d869e5152215ce31085610d42148e2c885738e42158fea9c6338c47f2842d1ffd2f4e115821f044a28225e7cbd317a2153c5e753779de20ae476b53099f7e3e942198e208f4f1e9c53352e78c460a7a91bce311f9e10cc7ff51e1845a034408c4c85990a31028b5c5f7082d3d6e0fd937698cf005c00782572076018a61dd309050d301e7ba8e8d05fe3d6a494ca2f14120e7453048f38ef24ec2466c75d0eaa1a7c39d45eb978631b45688a5d1252319a03bc0770cc912c652f8a1d14aa282452c877729410b660b7816d180d01de16c810d022a122c8d7864f0c96032406780d1209e193407a826f0ec608f41f784b1119a09fc49a894b00ee23cc2e688cb0f2e011c81185ea91974b9c465494b975223a44a3d2e723c124d6a1e9236919b033c11e83ef0192034407a826f0ec60a1c19988cd06c201dc479903b00c630eca2248f3a046321447f937880ef408c03b44b187aa105c81e84b091d324d44798bdf06aa23a249ac90f125a0d3c477491b928e252c49a916b123530ee2e682e9229d24be487892d0d1e24ba562c38b072e0e645624ac383f65182499c865186e2b0c1ce8bb4919b0d8413f817d12651feea048c788f4f29a4a4f8a6a85b303d48279369023a122c24f8c3b0232082c070864f0c9a52a446680e30c961d8c11d823d07de408c16c82870f2e232c49890d285b308ec11e83ef0ec6082c07094a30eba5114408854905b204cc498924c85b3078c0f283a5266e14242ba407785b201dc3d387faa973088c10e822b141d322e52e821915a123363b18523047608f446683ef204630e41de822b190930ee08e849f0916413c325864d0c9e03d410b81fb045a12c44664077987e294461d8c4300ee3102642ca6719162f4456e8c850ef2526e0b792cea8871ddca2148cd847608f41f788cd21a6408c498544586c22b8613f8330919b08ec11e83ef0ec6148c325864d04de408c5708287119a4bec33e91b727523de47478f9709d231ca9b5c355069628c2466c76b0ec60cb44668ba9008e17ae7bc8e131f2617542f551b78cfa526a570c23d0476192c326864f0c8a1d8c199836104fe0cc417482e70cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x2f0251bcb7716920e4c5b0492f82fa40ec493892f089d26f611482d126e626f4935838b16d126f65a3838f16ad06c61688a2081f30fc46428077056219941b0823d047602d4327833304521ddc2d088810f6e235c07c8887105621fc45a85930466193432580d5120e007ca5785cd02ce05f419081b112232444a21844f145e1a3c53041b187560b4449681b1151a488c550494584520b449b994b3128a2a3246bc229020a39ac06d80d914450fc64de83f100ee2fe446b82a305023ba476382b91311235e03b8c8507e2235c5fc864d0eee1d7414382b1055a08f41519221144a26ec370c22b22621b82512c0cb01a61d743aa87630e7e4c140e681d71c8d1b8611593730dc226841c7899091af32142c9807717f2235c32189070cc90fc61f889bd89163fca4dbc9b3071e2792221d1c70885241e11d8a25120d235e51b87771fca27244b6944913250fc64de80cb01a60ccc64280770eba0d8481782ad050a09fc11e82a324420fc446a88d111b2235c112838b26e50fc6325864f0c9a01dc137875d0ec640ec2e68c3b0cda0ba46f09311219e0fc44a98963129e2616115839926e50fc6322822527de21ec443885110560fc41f98fcf130a1b864db937287e3108432287630a4a26ec37084d507e21112370c22527de221c41583ab26e61b844dbd26b071626da370c2250eee2664370899ca05f193c2c9807709423fce1588664937b01dc64283610b2608cc5e98333016a0ac411d823d0cca035400f94af120e434c0be8321137a3f944b6895320c227227f2caf126e526f64a79443133926164c2915713793f3e4c1915713313b563ae875505620ab439d4e6b8eee1684912888103ea4f8a724c8a90e45321e9e68022920f192c9b286430eba1d54156823b047a433c39f80d521a6028c64348e3920e238a723c8cb1bf31dac3b48e3121e609b267ac76b0ed20d8481d821501e6016c8618444990f233433d85490aed32166358ad398c6314254fcad305a22a7a635c07713c5318e1688b86973f2e7c1688c6e8fb31ddc3ec4c43a55a0dd2620c40323f12456620936b122a2942620ca2917be0d246214c2b86aa0b44a154c19827e1342606ce19084e3dfa42ac9c7137226144de89c51382037c246877710a930265ef899f132626544c18999133a1ddc9814bf997f230244e3834f12a530261a4834b12c12fe65ef899306aa253a5e6d33f13952dd62478c4695fb0b449f9938095eb00cc0454af38d1e1a444f94af195e20e641cd896695e325ec1cb89a0925b0b4411394bd140e0e6c5154907925a0b444834adf934a27244df947b12d9289600f80d4923f0b4451293a091cf23bc16888e69207240c168891e95b710440314ab5843205149bd4a858eee01bc249916703ea4102512c6b714492a0652e8a7b85a2289a52fcb9b05a231aa514ca5f05a228a251bc22b285d28d64e882d129662d524e8c99f072e25da49ec1350a0524dea058b84898301dc327916b1236197421582b1093e130248dc64f00ee4fc248cc76311960cb4a3090d2922f245c07e8df9057237da48bce470572392248ac34f1771206e1b0876325ce40ec17394448f4f3bac15c8ecc898327544b789d113a626544dc816f0eee0d3c967449f9bca4ce21dec00f25490b663ae8755289d08c6282850b017719ec84f4077a35e0b6403b80bb01a208b4043807b0c9e4d0c0408763047a44d410181770a3a50f426090d302c2130c9b381e5074a15d205dc0bb00ee021c03d864f268608c447f8af3253a508c531423180ee021c05d864f0c8a122c56d8231150a29741a58a38846329dc5788777077a29541188a1c877b1ddc1de8a348463296406f885481770b6403b80bb093e46bc118449f82fa2ad2118c76300ee0b6405d80d10462517ca62423180ee021c16c80bb01a208b4327808100ca19142458ab502ce080c0ba849f02c24d9c0f28389074a50ec3d38231135a4894a4c449f85b2197403b80870c9e191411e849f11d21e9ca2890d2893f01dc043823d253a01ec3279343093e0a14a6c8930893f01dc04382d9017608f494e8ab502ea080c0b380d10cba043c245807b0c9e4d0c32580650eba434c817944728a2116c0598299093e0a14a6c87fba4d231f23d3c7a7069e0d545e38bbd17862d245dc8bc10ee24db23d3cbdf0692315c6358b751886318ca3a8c6e893f08c44d69225189d08c611887c5031648bc67a8c6a8463209462882232796535a05dc0d1010e020405d87a7093e23fc11847a781a2021c03d864f26861e9ca2f91348f4f021c03d864f26861e9a260c7630a3a50f4a4440bba35e1304043807b0f2e034432793430102019407a86450f4e0fb485d80d701c2528c05d87fb249902ee0d6812501760d845d48f81299e4b6c7c340bb9fca3f3c76a8e6b1fe60f340178235009e026405d44c1810e034403d864f2686020403286450f4e42ec47f945f26b2035c94e84c10ff7206c3fd891a903724f457a89368ff7246409e89168983192c32690d3249a13040ab91b702811e9e2458ba906c201d494e94d90ff50b668d782d889631d743b1942085b301dc043807b0c9e4d0c325864d05b2206c48a8a3711fe2b7c5798fe50962299c53d83f5150112c616c8077010e01ec32793431036245451b88ff253a2bcc3d38af100ee021c327864d0c9601ec9a182d91036) (ReplayFast.packedGroup 6 0x63c117875500ee1dac3b4895128fe2bd41ba90c292a31d540c780f9045e19346fc8375839a447207cc0f900ee0dd4462ca5d14f6257a1bac2b100ee193c0c786650942034c06580f90eaa24141ba875d0ec623141d2873b0e7e075c2b981cd254208f43568cf511952316156807701f2063c48283750196034c3ae864f038619944f0903b123e12843b1823d0546434c91088cb288a37841748023118a102c29248c5989e1ed61688b9d1cd62e521bac2b106ea019403b80f9031e24140e1864b0c9e35e406580d3016a1d7432287630cca122c250843d06c22ea4156823d054624d486992210cda1ed476a867d1eba3e047ca8f6d1f263e1c77482390bde17441b48cd68f6b21944a88221118a23bc48f810527321ed24a8c9c5140627dc11189b0920b238448282d112550dd6158837490e31efc44e4375831e51fc3268375074a0d8411e8a2486eb01dc327818f0cca128407c81c30196034c3ae8375118a0d141b08fe5050e0ab411e82a3003600641208e3124420bac91a880f101221c44598865120e52ec653491f97860b445aa4907a47e48b4251868b269121963bc886491df036c06c8b8a918b2ffc1688b5c86eb271450189ab12a20d844cf82870732090493241c394be28020e0c39d0fa5063e0e0864f01f201dc1de92ad06ea070c321818f118a28a452e8a2f11de4fe4953934314a2273c4418a570d22408c92d8eae918b070c321866500ee23149fc8906918b063c0e0864f00ee247c4628a9e923f01dc1de92a71fca193c0e19343031e4ab41ba81c1123e245411e905d2045247e32186650916193c05a891f028a3f3c61c491f84422ef45dc80db00de4774817418f8386190c332848b00ee0ef40e0864f01f202d4322822705a2063c5148a27140e286c511877918564fe41cb946d01b64a9c9a18a1f10523f943dc881f020a11c421691f9123d063e0e082d10386190c07c818f27f22e120c7c1c105a2070c03b83bd0c9e4a9c9a18fe5031e2a7c54b8a9318564fdc8fc8a9a831f0b4411386430cca122c325864f1af202d43ae875513a21de46158b49028a2bfc4a4854b031e065c0ca873f0a8e0e845b24b498c9e2d3c5a593f723f22d4a57fc14515fd274611391f317be2df40a2834900de477a0e1c9d114a627440e18ac8918b2a9c1a78acb04420ef49539343158e3f9403793df23f22b3a0e1c1c113a22b4c0e187c7869e2eea0e1c9d101f2193c0e0807715a61d543e381c30a96313c2f5c49b0b49070e03b80f90c9e070456989d10f8e08843258d79016a1d740e182b127f1070e6368bc30ee21a3c1ce81450bd6070c96b87d118c223148a690bd03561bec61247c7a55a0dd41de80b5254e4d0c7f28221169203647f9806f205e1f1c3db8b75020940be0c4818b028a05bc800d1f917813fce5dc8c45028a1dc434792d723f230fa5a4cb4916d605147e7c06f1bdd27460e08ad305a230ac0d880b505b126fe5508a8d1aea152c2d242d9952a1de45a694b305b251b2118d47d18a5070603b82310c8619945fc80f9016a31ac0e0849b138a257c4bb899f1ad22744a5e82d9904a20a43e287d1156907066358077077a08c4321866517f2192c9b2864f254e3f940e089570eaa1d7439c925b077a4d0c25092ad06ea235c3aa875d0e721a2c39f83890b5247e40fc90b105b213344df8779297a209445a8ea5a45a277216cc2d909a614120e0c3bd0c9e4d0c321866509424a9c9568375016a152c2b685630b4647e426689bf0ef23f3c4a6894f12ba065c0e049bf9106270c4df89c1094a3a927e7c3bd0c9e4d0c8008d9f0ef2408c4dc49cf8ada4dc416c90d2846301dc4ab8077016a278c07c89e1255a0dd4325864f1af20ef45fc875d0eaa3f3c7f985a509364d0c953823d20ba08c481186ab132e273c8f2896e9fe740bc7f949b18ee2161c35b816f03161f043e283ad104a26c49118990a05f01dc05a89e30eba2fe4325864f1af23f3c3b880f913c2126c2d192a7200308ec06a83bd0c9e4d0ca578167047a417481189b9132a4b3c4b74fe586c2515a7e7c8d7139225ec4d0877915e20514a3689491052063c0cb87d113fe4f640e14e6b8d1e1dc4113834b24d6244645d922c83c344743cf81e10d563f0246bc223043225b238bc6ab1d5d0fc610c81450e2d0c9e7c593fb200103e6326864f07e230ec07c8327016a321406980cb0d7a22043db88d700ca0ac41568287047a28943b1864b12960a8c3ae9221110e20ac43f88b510f626f4488892f123124463bb85830c8a314c4858bfb0d724e4a35ec22927dd0c9e32783f1187603e4114864d0c9632143bb8593016a01dc2d088810f6e235c032828705620ab411d823d05461994483894504521ddc2d0887f116a164c119875d077a0354136801f014652bc2e6838502fa0c9c4888b6f0d7a0d3c50487cd14912dbe530834f178d2516615894491af08a408288d701b603645b78355144530ee2488b7f121b0b44623490b97464fd45d646bd954e243448586bd175903e6325864f01f2032c069833307e208a43268c850eee02d43ae87630b4222043db88d700ca0ac4156827f047a0a8c1b0922118763b5498285cb0cfa531a61dc2290eee1684443882b10f621fc45a85830c8a1d8c4de892f187620447238c530d1e48b48338c4a9c8f21447fe8bc7175a0fcc1d68d950d6e)) (q (ReplayFast.packedGroup 6 0x1de49d8897711a625cc4b782d9061a12343c989688c0719143b1885511b2180a354c6450ec623546048603a8ee17320e1c1c312f21f345ef89c713aa0e5c9c744b18962288224fc8bb0dbd11be45d939282930524237849f09630b44529449f82922882237c14900ee255a186c64d0c9603e43b182b505b208ec11e8299128d0b66326864b01f20ad411d823d0532206c2e64149896201dc16c8971153e0524316865d15921d5416889be82930b6403b84b112e22a7c327864d0c9619143b193f902922b5447e8acb154e2b1c1a7868f00de4fdc567823d0b9a24a404886ab11063a446f99361234d0526110835505a21de455088f711f22a5c5468a9301b61a3c1cc922300de123c4128829104634f44d687c5116a1ee440f88a90d661ad40b4816b03121b7c082846f27ce05243018da885b31ed416c87c70f36197431682d90f6a1aa418680f9177605141ce88b90312019424f479b847a0b6418687b50962193c326864b0c8a4fe43e983a70f360ccc474834f175224542e68bbd05ce41c42478bc1279e0fd443788571ff91e6e3e9838905b20c343da86a917761a3c0a28311100e1f443e4879a8fa701dc32682d9096208f418687b527f203e4354864f0c961d8c15a823b0fa60ccc1a78ba9122a252c5de947300de0a648398bc122d62eb41fa83951c39237672c80fd1c211f4e5dd8145073a289a37bd1f918950b663da86a90ee20c341688355169a0b6407e91ca8d531ed41868c5306aa0b443bc8b57296651b428ac82510521f143e891cb01fa2ad2186c7b5043212c4327864d0c9601dc3b18bf911d624b43b8823d061a23644c985cd0d1e05143e992d713862704261892915be1aac476934905ce0e9a186c8eb17f2524437b83a7061a0f6400a83d30042172c46f815b0d521422186c2191162209440294910ee2193c326864b0ec614542e6868f028a526c18687d305b6237449486ab291627ba46ec9ed28f227d237bc6f7002a00842e588d502b61aa49d746f78ec6192c326864f0ee2524446e8589043222c44108825100a173437b89070d1e051418849078ee2193c32686450ec6266c4c88929075a1adc4ce46f78c9a192c2e682191162209440294910ee2193c3ae87630a2a1a3c0a2949b0dee0c343e9892905b646f44fa45158c9a192c2e688b510da193c3b1899b1252267428a890705ce263a46ec99911ba279ca4d85cd125227a2496c07711d62fe43da82190962193c326864b0ec6272447289a10ef252f40a2949b104a20a44fd88050fa208f42e689290d562bcc4f9830d21320b6ca4589fe92535104a3285aa91db2bcc37b48eb95e2238e4e4839d13251ed6569807717f201dc3da89c707361dd4471821909621d543b183c310521f44475848b11fe434c5ef8145293627e431c85a50a9606fc0fd81970a42130c4fe48eb80ee1ed44e3839b04321dd41e18829103e20943e2864f0f9a262c06f84b10c8a1d8c23883f317be23ac4fc852302ce4b3a475c14507e608640b783f503062754032880b8936111a3e6c9eb171a0b4462b47b5973e28123cdcab501fa062237bc0910d563a5236dc225144912c603b880b0db62a0403b864f10161b6c52f8865123e25ac627834f044223bc1688a350f6a488c54e8b8b104a20a4a4881450f8a207c5c787d3173212dc2588101020648344a444b18c8a11c423783f3089612c236dc75d00ee193c405826f0c8a2f4c4e88777128a0dd44968a55141228bc50e88ed11d624a406d84910aba1a3c91e87cd117e4d3c8fa8a4910fe21ec43e8a5b116a1fc442888a9035611bc393844b0dee284419c86db0c2617bc2e887dd19ae1e6c1608a7b809e093a508c44f229a2962496cc2b05a224b45038a231052124441d88be928b191403b864f101627443bb8763128a284453d8a9115962a9c06c849128d60d3c347948310fe21ec55988b510a248b423893d5159d29ee3278077101627444a287c700ee193c40589d117a61d8c4a28a110eee51245dd4a5786c21e4c5d14a118eee2f4c5b78bc718b22b54248814514224dfc0de8c5f02ce05bc63487cf18c9251661d894493a32f4c5ef8a29153e2e7c4e8921d144b516483049d18aba1dcc1ce814506922bfc080920e90172fe440589c51402257c501899f12ee35a457894bd0d1e051441289b1900a0c42405cbf917a6202c4b689c9138e51544c9480b95e21dec1e188291076278c4f2880b12e125ae63682d11739205e0378188837b08842a881971b6a21fc43e87c52096062407e81bc90171dc4831474b828a05b41a282dd032a51749e9874b102e202a0f0c39107262b520c7c397071625aa07cc077031e03e40f0895714a61d542b8837514520b444e88a1a86eb28ac1688a6083c30ab4512818f01f215c43aa89b106ea314c5dd868f13ee0782513c68f0622201c3e4818900de30e24fbcc5312330e4c610437581f2063c117857106ea26c411e8a2513ee032c069876305a21de41aa8b89169a1a3c1cc9223104a208c40288a906164e5c18882db0286289c0f38203288a2462513c54b0ade1c9c37d8b62944b2b4c4fb4a1f84461de4a5e89e5104a265c45a868f1d4927de03b818f0eaa03e42b889e3137627944cb89d187321a3c0f049b18eba0a8c91045718c8615c21bac18f01f21d541ba89ab8cba44f24a8c3990726309a1bac0f927f2) (ReplayFast.packedGroup 6 0x2de491188250f8a1e7c40b814b170101de03b895700ee26ec3aa8149037a26ac03b88db029206f49fc80f90c9a192c3aa8c6b06aa088c0e1823d0b9a01dc11d87790ae2193c3b1899724d60e643478d3d104a208c50f87490d722014454879f24c642f40b0854b268a0c2c9cb82db1352511483841c3837a05242b8807713c906fe2b2911c837b0c3425881c3189e070c18681bd0c8618b43278c3b15a606fc6298bbb069e08849f7887d115221fc45a877712324f9a0e1c30d05b20c340de864f05a24fcc3218ad3037e070a186c07712ae01dc4dd8077037a190c5fc89e30ef2088c31689e5037e265c4db926b0d1e34f44118749261d06fe0a4875d073e0a9491041bd8eaa052432780f900ee1d743b181bd074a08f4867873f056a4c142b9823b0cfa4324a6092e7003a05840f181fb288a0cb40c78ba9037e2b4c18682d1189e311ca408bfa861b4fcc49b41bfa28a278c0df89c50f2626920dfc9e127021e4c4c7838b134506f603b818f037e06f462782d985a22e120dec1bf0c9e06f49f98491121906f60df8ad30eee160c11081bd0c9e19149f7887b03860b64199834f16de2ea45d683ad1c8e1adc6f0907117810b660de81bf15a6070c11093ef10f6214443f88b50eee193c32282d92732314c347844f188e2fec62580db27ad0b660de81bf15a6070c11093ef10f621443bb85830c9e19145d68bc712163ff41d683f30d6e40020e1c22127de221c4158355137906fe0de807713c645144dd8bf913c21de437041bd8292193c326864b00ee1d740cf839f24420e0c11e863510224cdc93e81bd037e0dd451488e70d660b6491c8a52837f258c5fc895312ba257c4b0894f0d1e4c020ded145037a2b4c0df81c3189e0d3c110875d02920e7c910864b0c9a08f40cf8383102208ec14c876327de4e6c43f88b518a62fec347830d125e113c1ea8525124d070e0df834f02920e7c11e819f0eba0e0c99b807705a2070c91c839905b24e0448241c382920e7ca0f8909061906fe0a4839f038506f68a2807702921d741cf819f0706278c5fc82db13c208949f7887f101a4f4c4dd9381037a0e64472830d135d06f60a4839f00ee2354186898e829301dc0a4818f8962255a0a4c1490c8606fc332848b27f2193c0c781bd15a612342608ac905a22a74a5a8afc898313046278145069e08843ae87550eee21048ce838901fa1cfc2a588c089830b441cb93811709123648f84c10f9a2eec16894b726f106f60c781490c8606fc332848b27f21d743aa8367074208f4867873f0a96123456985cb21a614541a781450ac624ac48e87770379172e3aa875d0e7e233433e91bd0aed158e1a788f2891b190c1d08bdf0387247c3e482d9061a295c3c982d11689063e0a48643037e199424593f900ee278c0e1848d0ac625dc4b6818f2701158e4dd839727022782246c99f12ce26444c9838d2701070e03b81490c8606fc9fc866509162fe44f183a1038612344bb88d327360c344b4448d8292190c0df93f90cca122c03b89e303861d543ae83a10e7e152c24688e127922362246c1490c8606fc9fc8665091601dc5fc89e303860e8411e864d0c960b642e688cd01221aa20e1c3a100ee190c4cf88d505b20c343c9898e837f070c258848d0386052432185cb0f6a1e6c0df8515139e2b241a7822105a21de454994b515320f0c88f88168a2b23f416888fa837f03e40a48643038612342e5823b0f6a1e6c03b81450fa6024428a8c3901f2190c0a2834f044201dc3ae875500de205c3e1904b1006206c1c486030a96158c0df8855832e313240dc643056a4b9c83990d48a2b0d3c1108779072e1454a5e47d389aa273c1eb83d300360084481808b02b601bc6ef8deb1be237a405c926c8f9b30ac5dd47c992020b4448747b595a6070a2e5c48d038603e40a486430c9a192c3b183a1047a0ad4a6488cd04760a642e580911036252c1868ad30f361ed44418e8e8f6b0b445ad8a9921f11e6e5dd82d116991ace50d82d1145d130655382d1151912360a486431235070e0a4864300ee2fe40e1848d129a23444b0894f12a6273c6b48397297a256c4128691029a26c2246c1c3091a01dc0a4864317f2193c32288d7132e31ac260896d12ca234c4b9896f031e52f44e780df104a20a44ba87c5116a207c348814b03121b7c21a940c8983235c32184c1071226ec0a2875d0eaa1de4a5e93b1104a152c40286038e721a2c18844c1828a190c3ae87550e7e15b404889bb072e3a4a0e1c07717f2193c0e1895f129a25644a7895312aa0e5c9c641c3891a01dc5fc864f0d66070c4bb896d12e625bc0c7938e838701dc32781490c862fe424686b303861934325875d0eaa05143cd8389047a13044e286030eee4e14a2544c18292190c327864d0eba1d543b18779259e472c9d8816700ca152c260873928ee44d41ea90d28f3701dc3218bf90c9e1934325875d0eaa08f4867873f0a9623cc30146b3933e259c4ca89991322264c1c6938e891b01dc0a4864317f21d743aa83a1047a1cfc24694c90ada172c04882d9061a255c3aa875d0e7e15b44f189970d5225b44ba8969029643e2354c1451d1a0e5c4dd448d8292190c3aa875d07421cfc2a58077091a257c4a68961129e4f244a9448d8292190c3aa875d07421cfc2a590cf047a01dc5fc864f0c9a192c0e186a90c06))) (q (q (ReplayFast.packedGroup 6 0x20ec9218825116a21b43e283550eee49540b79439089e27b491785d300962212641c649283518de30a8636926724cc71f81b71c990b865728ca30aba327a004c5f1062a09dc30688952086048c127800905c132068cb9294969301145a44c6b846e025c3c448c1846a230249bc0fd126d31a68e888aa98af162c2c8933495271da43ab8a930cc522ce3ba834b11622094a07882290133fbc26e8fe6896b19bc25a4339807e03520d8c33905ba1ae437d81b111664e4a0d8c809102a06c261dc14b044a061a615c6a50d3a1732613c3b70cb21db2611c22d01a207a25d0c1a9174130662e486ae981b434c4a147278e4e45bca5e45258a4a121a604cb8d0b9a11542a341ab83561c3c1c14be78d8a420a5f2c44124f2111a330c5dd0cc12f8e44f908e87d7178c1f54bcd898614825dec48b20c92e860d28022973f00446974459896e249c914851f0eb61b34101903d0b9a11642a44b99a2e20f0a5cad29d023914961058524971f06ac8aa4b8d8e0e1c2c2e64b8b8c9e1f9a333c77f0ccd2df601f80a701a92dd601e823e8b0f16242c285870b06330c2018cb696df00dc9984b658c9e1e0c33049fd8f0627f25b1c78513f92d3e02b843b01192d2e27990cc9693179c1f74aff826a008a2d2c7870b492bf63c3816485170da415c828a95bf184c229427d8be20124417827d2086485256ad12b0b7a450a46cc23711b12b4e1159124959f2f3463c849118e12b2e1da86c70ed92ad631e9150956719444a140b181624b02550c06115412a9e7328e69084a39c2550c5ff08352a7e3668522953b46241764a9b99062a645e5868f19012a6634694168cff1a0c33f876c952f328c5eb868f19412a4e2ef83ee952303a41644a898432086c4ab4a8193962cb40368a6294bf19e433b876c9223089c3bc8911078d296e2f286ae94af055c0ac90e0857f037c15f4a358b1e16342c88be517ce12945f14a299af635dc10a4885904a20a4436883b24aa51ac84090551109289e36186c10b9928961e381f5104a1f144f549ed86a227b250fc6511433190c92f4a11854a47524f9c22713e527fe7c68f9709ba3de24fec6c50dd127e695b905f230127d6113806d05a627ce897810893df125c32791b090e321c40aa49ed80da0b4c917911f0fd127ae110921093d3115c24449e78efa1ce24e8c3550fd1270e34d850093831b1429144c9899215224dfc5bd0b8250fc75684d10032106a4dece051e9a10cc79449b7882e45ac4d8c5fb0ed926ae7a882fd1ded26a66068f84934744e4165865b22d5266601190e100aa0b2a4c5c50b1afa14124bbc3930732308a265c67b099525ce3478c5e90af215c794496b8b8e52a2472c8e51e563d542748e8292d33cac7a384df1d05010e02183ec92cb0e643ba92ff24452576312845a831b2094410880d102a063418d47418d4615cc3a049598eba1d44331494b8ef2180e115860292931d743a88666928f0af48c687f3903e1fca4a2c0931b9d250e3c18668926f012c2e8827b0bde10b469d4933836a06e473e490587aa2412497ca8916560e5458d492d92665282432c77710c9235e11088d692571b24a2d4929868a4f4a493c6c9286d2476324915692371b2493149198e0e511a48ac6d1277d243e2ff93a4921b18849b2490b82ee491a1d1c3a3219112b62eb8ba0879b0f3425649098ace42ca483cf091dfe1094780447b88f64d0a482c5f70b9922fe45f8901920a2404628490586a60d5c5294903a1160f72148c291195924061a88a7691fb004c00c808c91f7188422d48f980ae4d0a47bc5df253923ce0c588eda23e0efa475c055117123a6101854491cf138473148e591ca3a1c2718e7e91cb139c2728f3081cb039408c48e19f2609cc76345f98bf2099a46fcf0511b73e4c13d8e1291b3185c88487fc91ab37ec78482791d69234e50b8b25067a2c52468c433084e3fc2466c22325d9230602790b6915f0ae445748bf942e501459e48bb8252137c50c48b98bf209a2457c279264921be4378de91bda13746f9486f90de13a426f8e3490df38ac2708e2690c3218468648579ea213a474048418cde1a6240dcf371c0a10b47a648179c0a3d3413c8ec09007200c7018f4308663c92401c803085e10d46ff48039c1210c479647e38fc6389470d842f1c3d1f8e3f1843508663e8a3f1cfa908623eda3e9c03109d222ba3e6c04b00923aea3e4c68718311f0e79b8f29084a3d32354c7c30d523cb42118f388f873c9479a84251e851d26a5c87488f6b154464e474997a6322a370c7630bee50fc8b546b39d4e137474d46a9885210bc7914603a2621fa22e5cf051e9a1b5c7a845719f821b5c7df45118d6e14422b3c3d507a611122b2c13f0a11158e149819f073e0e1228ac8bf202645d2275c7cf0af513060d28ffe896317d43f1448d897a15fa23bc5dd266d0dd656989e286df0e944a1430d9c3203f472e41c38eee4b920dec62108ee116a0d8d351031b07c41b741498ace1ce207cc68d0ab247da03bc0f914a603e40d8807681f305240de8755135603e403b8149037a15c432793f9190a314c3b882210eaa19146238bbb1872036c1a7868f00de123c9fb8c4b0f3e31240a5818d102e4b543e087c317f62144434847107e610946ca84a309d503e63aa8149037a26ac6428355037a4fe40a4807705a215c43aa8b89169a) (ReplayFast.packedGroup 6 0x11d41f7800f00224ad420d424785720932121c251059506de3278411090d06d62df8c1880071d643b5866300060abc6c7412d85724d5a001c12d07121d843ac800302a7190c39f400380060a2c0a984fb1b3d04b60a9812d1a320e24001828b076607fc10381b52542341c0f181b302fd06d60968d1907120ecc0ff82071b92079c0db817fa50e2b140f08ab882bb0e6c1ca8bac82a704b468c8dd5060e0e2451687610eb207fc10383b702a61cec15282b11a6e341c6a682b90366078c5464153825a34641838a2d076e054c15882a31ba234dc6778d4c82a704b468c8389076607fc10392891a0d04b6001828b0bce441c1d983b523f635940968dd505fa0e243b0875903fe081c6e4873d0e3e2edc5e38369071a34dc55882a303d104b600190450515000e0a98d19025a02d40018dd107b607fc10382af1b1e078c0ae81b31aca4acc94f8dd50a123f441838aac82bb000c6e882af1b1e0a9469b836902a6346409680b5076607fc1038d8f03c62a920a9c12d016a000c6e882a51a6e28b41d981ff040e0edc1578db11b1e35941b48d4d05722d1c5b082fd296a0e646ea81e90e662da2096c0031ba20ac4683404d89c64cf2001c3b3076a000c6ea804d25323592026c0031baa28b4106821103fe081c0268d37025a054c3f590470bca00f41568d8f02ba0bd411f8a29050a35346e68ce90572348a0aec2ad19ee363a0a9c12d009a34dc6ca8615145a0da4146412d9a0e00bc0268d370bb218b409681ad056a28b41d983a70e2618dc6a6889f05724ef2096ca2d252a1eac4238d0326ad01360018dd50bb228b410683b3042207fc10383b50ece0edc95c8db70c2601346c7815d025a06b41518d0703c6026406187ab0f62440c426883908a60f946a6852702a649dc51485211b860c5417a84a51749057601782a31a0d04b60268d8f000637542ec8a2d041a08440ff8207025a0a8c68391031a9a054c514831505ea2a8a0a9c26f145a0a146748dcd009203f4a46412d809a363c1db83b3257236dc68c812705f60a8c3098d07013206cc06187ab0f5e1ec442687bd114e114c0aa905b25f2149c26a87130afa3722026c3b707664ae46db80031baa17641e58a2d046a0ed41538d07005e02640268d19024e04b40a987371b9206d42728a95156e4cf41219120825b000c6ea83b707664ae46db8a2d046a0a9c0268d190c2617640968aff1b8619ec0ff820703ca13c439b8a5a825b0edc1d992b9009a346409382a71a0e000c6ea8a2d025a1cdc0a981ad02fe0924123815c82ff0edc1d992b91b6e026401783cb145a08d43c487ab018505761da83b716b5054e1d983a6825b34646838a2d03fe081c1da83b703ca37240da8a95048a2ada026cdb7000637543b082071a1e151c6e492771b8614a426b88608007000c26e8dc309d2346409a84e31b92135402690151a0d013600184e91a32138c6e484dd1b8604d426a815d1b1e1c7494f8d650bb201346db92bb1a6e18dc8249290809b000c2748d1909c6372426e8dc3026a13540ae8d8f0c5a4a7c6b2804d0ce20f2c30984ac809b0bf46d340038bb20f2c1d983b7000634dc95c8db70c260a8c683802f215202644178839106a21343df889308a646040268d19025a0c1c1508d8e825b21743098a2d046a33341d4812d1aca4a7c6e1866f025212cc420852b079a222434b81530d6e495438c85f3112104b609182350ce2049c4448789049205fa026ca2d046a36c46b28671111217c46e64003809a000c0968dc2809b18542ec8ccd145a0ea468c82e3215201346c18d6485c7346430a85d907b6333451683a9199e3594836804d85fe049c3388031079608d44178839106a048c44487bf009a224c0bf82e30be61bcc0a986970d3206541b58219215d000e94f8d650ce218542ec83cb145a08d43188d071b9a17c495485bb105e20041f280031b2918c609a929f1aca18c483e8dc906d213cc6d3c15d1b1d04b66c18d650ce21764516812d1b520f948548d071a9a0ae48288847113e369a6d4c6150bb20f2c5168235105e20cc42388892112369c683809726ae091c01787889b4f185484a8d95855a363a6c1c6150bb20f6c1e58a2d046a36c494f8ccf1a32370c0178097215204a4337882f0f12211c444824726ad35f62c7918e9af71dfc3314aff87964cbc33a910a87470e8c1c187090d5d21a601a8afe89db4414276886910f935de1b2832e9ae316f42e386ae83630e4c0d846fd81e219fc9d9452f8d8e1bc2296c52f0a5a1bf42284d5d8b8a17241789462952f2a5c54c9426924b249401148f191e2008a6a2cd45285229da6a2c34b06aa28ca30ec61d08c134ee2178d3a9a7b17542ed900e9a771b540004d2f9ef23e3426f8e8e901320247e44d2da0ce40ca68ad1f9121e2452686c3b70f0e19443b64cff8f060d6c3784cdf8d8e0cb266bd1a503c51e368698662849b1e341264aa585f606cc5524cb7805a06cc0614b59a56e1ec4453863285174af466b83891a8a07fc10383b7054a0ac46968cb719fe0a2c6ae92b31b6236ac68a81e3060e06cc546428b99fe0e2451683b303fe081c1da83b706d20a2c5ac87eb062a411c6b88cdf235a34540f181b3151d337e516828519be348c6d34cf58be2182a66bc2af1b0532de51682b91a5932b6a698af4991700d40b04c858446089c4af48859052)) (q (ReplayFast.packedGroup 6 0xeb43cc850f08e5361e01792949a5f036c4f949f586a227d268ec77913e5343e404853f0d8e0d72679c3f510a221ac238874d26f911e6351847897c7012c2fa827121492be627d90e695bb197432f8a5e958b323456e855719112ab6361860082a300c4094815107c52a9e3ba92ff078127e61cc8aee926724cc86d49318c9e250a0f0c1e1177524964928399072e2be2492cbf107362ab246cc0150d3a1a9492c48c18bb60f8a453c42d1eed21f63c190f0909b1924a3748098f061ba2301c77b0c05109670784251c2d109e21384331f051c8e3c186ea8b870eac0cb8d1c8acf1dcc88244a98d720cfc36e44a79a1e443c86f40f98df608ac07c446582da0d148ed91a287ef08949bf43d98baa02742f7910a87af15cc28243d58c12198a072c22d01a203921e9c399069620b21e4c64923fd0ee612082be8497392443e40c38eea27ca010c3f51239007e3ba8722803708243b64015802a0f4c2b38dc905023b4c1428f791fb23ca400f801b055e3f6c150824b1ddd006e1e980150ace37241428ac51ef100562e18015047e006c1eb80211f5e0abc1ea83d700363f8c2b38ff7084a1754140826f08ca007a010c01b0ace0f5c1c480211ff2200479d8dc3124900861ea83d700363f8c00f802f1b6e176c0108ddf07c5008600d8db707b20f5c7fa866f003e159c2e18839106a1efc44992d11d4200847c383031b0e3fda010c285210d006e1dc83f70ace006c00f8099005e00842e18015047e0a0415782a50792129c41c80c30951129e017933d10120f821e4c3c907aa0f6478c8fc11f723eac7df8ecd1dd619bc2f782b911b10ee61fb85670036007c01785c3002a0f54157823f265a09bc15283b91e323eac7df8ecd1dd6109415c8cf307c10ee6253856710020fdc00f8099005e00841dc883901871ec406181ad21590ee601783d307aa0f841dc94d8894f006c1528567265a200415783f7003e00bc1e983d507b2129c254933d07c234bc1dcc3b90f8512a604c80b5105e20e442387b1018632dc73b8e7926463a02253c099005e0f241ea83d91f723eac7498ecd265e04a411a912287ef159c00d85d51b920a147a68f93055e0ee47df401b803617642ea900c8037159c00d801512622a9c2108dc905020fdc07a808a87ef184c00f8099005e0f241ea83d9017e27e43d587b1109a20e44538adf267a4a6c8018feb1db2129c25483f711812a9e00f802f1ba124c600f856712623724137828108ca4032498c3d51fda109480649138bb6175c7ed401f8b86005400f823e91e31ff44238be2803f159c1e98285003e39947948f79055a24c200fcaa71bd2008400d801f002a23c46e689129bd3159c1428e5b0ace0a147c985d507aa3e0413782b105463e547749081114322848474aa78ace006c00a84210116159c1e983d5154e044c211d423084610bc7f5480987a60f541ec8809084a400c26e900e9bbf10947fb4359875e0eac1ac4ac59f4a0ee4794417f82fe2b125c7c57b171e0e9a6e8c6130a3524c61e983b91f49159e2b38dd1126137562ec851b8a360f826e8c3d307aa408a1dcc3b9124933fe3638cfe9b9b0d244924dc98b86005411f4dc39f0e0ee47d74db787a60f5c1ec8fcd09ba3fd2455c5d90c66422c4554a7b8bea29ea679ccf325bd36d67e88fdd1d5e137c80249258042006c00f801512491f5e0b683af0fae482a6d5c225285936a610181fb03cd17ae3c385ea9b4f08ac1c792309b2b16f42e3878c9a7734ec59d417f873605fa562c17f158a4a5a6c7cc5305a627926c1c9e105a6313a6bfc55f15d503e61c780f88a7b1db429e84d089d713ac2bf461f8bba187a6b2c47525851c7638e8b6d059e26ea268c67f09a12c1e59182d1160d2c2658489809a9b0e7c8764d2d9a5a0cba69dca8b27b62cfa69bc4990cc934b62fd86d1254534660d394ca9a1f0e3c92e40e781ce126408f4d078dd220043784d038aba087c8884bad80ae2eb467bc037011933be32788f88e5715749db839b0e56208a676c3d5081233b420846198c32186c3b64ce982da0d149174b09964a0b445844ccfa95a50c2666c4090da247225d6d2f5175907860f08c209833177433d86ae8c3f42d42e6861f059130063638bb78efa1bc25d6c43d0cc92ae68ca94a315712e962df92cc96d31afc0b793dd18012d861d48aff827e419a55cc635058d2ac684485ae954b1e1489e4aa3814e44ea546c1770821292634d86a10b9924de03a912a912329841c98a4890c3465431a4465805e0f84418904d0c1617c42328eda903317ec362841e851f00bc1f04007857218549398007051d200614292708fef1b4c1b247eba45615fa260c4c10af51ebe0178101257d0da62e483688e6f0f5420494348e3b0b4c16689888e33039c070845e8d333b1c15c8ee8898f0f5420481770a42131c2e64697805e18c62ea85f126bd1826328807688cb20c423288328be717540808d3a8a571d4c3b18668895b193ca0444a58f0a1b1437844798eb61402229c037011510463628520879b127455940098ce20be400443a98da24faa1b5c433221a36721b4c29711850c561c982dd23fa20648f542d79a5a438a16ac7eb0fee0b5a125c2730be2174409682b90fd6411c82687f70496182419f82d485eb009c49b42e38c4a14e423042a78162445422e428d815611e422e42499afe) (q (ReplayFast.packedGroup 6 0x55484e83de80172b7c00584b4852335546df8d3f057223c20f9c4190c0106662ea803107c906362c7858d024a04a42668dc6830f088c746415384561adc23741218a9604840c3875f0eae054a0c3c12103e6152c10082090b1a16445749307101e308c0f3814314e608940b78199030e1f14412887f1d5a488c8b98c9909222792090c1f3042608042c6859107120dc41d28ead260e08ac3bd818d19260a441e18829107629cc0b7915d26f251ac032848b02410a461b883a50333203c2c681f31d5a0d24539418d86e20e9440781f30b1a06346a28a72831b07cc2a78371074a0e242c68ead260e203c115877b073e30cc37f818d182e06642c88c990522083c3b283c31052208440a87df05b60cb41ad8a731d3605bc9c789ed256231f44f283cd1705063635f833505ba06341e143718522152c3af87570aaa3d545fa4291871207cc2c5858d06e23cb414881f30f6a2fd43b4875706964de4245919a86e30e240f982130b1a16441d28ead260e203c777822b0d6e0d2c23793791932122c24890bb13c907ce2c58bdd189e1cf461781f3075a132c1b88cb0875b162c2c041f39e6a162c6278bdd0e7a30bc1c581f30b1a32ac2a58201041216440f48d8d20f61e3a1b8cf350b161634655873d185e066462783ab03e62f742c88c950b1e329c3b48213074a32cc3ba926718260dc41648b8501be192469a8529075a3ce269ac58b0ed2084c1648b850eca352c69a82cd05722cec1ad89450e450dc62c583a519660e2c2c68cab03321bfc1448371102a3ce653a882124453cd62c5873d185e313c5ee854b0ebe1d5c2aa8bf515d608742658f551961132e1c583ab0b1e162c65386b706961de4a5e84cb1041223e9788d8a8e7b162c62781f317ba163465582090e7a2fd457583a121820e5c2318d8d0f1f14a46c5473d8b161cf45c28c4f03e61634655854b040208242c8839f184607a44f0907b05a23cd46a5473d8ebe08242b1829321822fd20f9c58b189e162c9858f43185e2f742c78ca707563ce41c581f319621adc3bc84cb10420f0c2c0c22314e9132e2c5858d1956066437f8591192a084c2c08815111e0dc43248289222e2e120f9d30b0b163d0c6178bdd0a961d7c3ab858f0b1a07cc6598f770e7a1e3c2654f778b162f749858f43185e07cc659854b0ebe1d5c1d285551eab1a8c7a3c6430e7107ce1c583ab0b16163465581990dfe164464a858f194e1da42c08a7502de088c9118829104207dc958881503e62e127a1c75f04120e0c1d0839f17e93ce6107858b0eca0ccc1968c13066a2f7279ac5291a91048609089de9e5b48145644d458b1a0d2475647c79a8a31443e38a529e4b01cc61c4f238426083c100820914513bde4f2854f13bd2e0e5c4854f17053bbe91d8cb49d5b31342a78c529d372cfc2a78b388aa73a6c6558cb30aa6327a74dce9b0ab215346574e9b9946153c64e43f782de0fda5fac58b0b1a155e5748cb31956155c5754ae997ea2bbc2a78ae89ad735ac17f8ddc94e729e42a78a7297eb15442ae8cae901f162c2c687e19d362f823dac58b0b1a4c7a2aac58d0aaa1f842ad87b48fc32ba42a68ae4809701240258d608dfb2fd45fb45558b162bac2c58555193d1b0640f880e8ceb1b0c3608763156a497a28bc6bf23d63ab428b86750fc24b7a32dc65b0b220edc37e4edb91fe3972764c77322cd3ab635f93e89d4f0e3c9ba4ea58022425a750c90f23f11b2636481770a3d3a6ea438bdc97eb2abc2ab8bf49d23193c24a86688f571eac94a4e8d82de4bda479c16d11e53a0e0b6816f0c1d1cd62ee87349cf312fc0ab85049cef017c9a04e719c920792735c6a10d361e32734c0ef004539965138808981b034c0658a90890b243c2428aa08d9314748fc86c905dd0b5616a935693631d8c3aa86ea85e709fc179823e8c5f15842d481fb0f9d18461d281ea8c1f18bc53d45ad8c2216b430745f78bee26c2237c34b08de49aa00ac0151819187e00a861e949300545244d95802a3652731c01523dd0da600a836890d300544344c2b802a30aa604c01518112e3600a8b8c88b3005422c478d802a1e325d0c0151741335e00a8cd69cbb00548a44999802a266252bc01514ad396600a90769c9300548d24a27802a289a723c01522b52ad600a8ab4990f005464349cf802a273a71ac015235538c600a8ec89c4f00548d44c67802a319a329c0150ca5387600a934880fb005403e4e1b802a476270bc0152499384600a92589c1f00548e24e09802a453a701c01521a5230e00a88c28e8700543a141ed802a07b26ffc015207528ee00a8a3a9523005481e4023802a008a2e6c0150b9923ee31a82a711f62a426fcc6830a6a134a479c22311e537ce36292e28037081c00d4ded8eea129a6f5c21f1bd9377e2e08dea8a1f089c287427d8742460a13ac27504f905263818148959f4cfc5674d0d8ef2377a0dbc0ef036d090e3288242809b176c0264c858456321256ac28115a913262c58d0c834b069426449c38d82270a124c43904910fb602283ec9be3005487046738b0a19ca3a5c3910e9537b63b991c29bd7171c8db4de98aae5062234c21f08d1377e1aa949a91971b2c4654dd186924ec26e6c39d28990ffe21683fe935b0d544d64dc9868a468a6e1c33d24c936de1a7939a8a1f0b441e344738f0e1e7a1d6c58910a2) (ReplayFast.packedGroup 6 0x359a05ec7570eca02f437880dd900200a205ec7570eca1ba205acc570051024e64b89e3092232c203ccda3263a00a401c843f1525012e2ed84cc805300a405e804f0eae1d943768bdf1a42373a014cdcf017a45a409380b5017a45a409381211b9600a434a8d72805302f48b48127031a05440908dcb219600a46cf8da08053024c13c91690302012c01480790f4a1ef402781211b96162c2c68129029e03740d685d10af21ccc6e9418d88420fb46d140dd82520f440c0809304f2012c014823521ba013c090858b00f21e843d287a920861e243de8813113a376469180dd029e0d643068317067e064c36c88c914b9054605e9169024e048416a8dca824f024c0908dcb219633ac109820f040208245148dc504ea529205ec0bd04fe373c69290dd024e17546a881510242372c0c690cb017a09bc8b4827f1a4a049c6a88dcf0baa00c41e5823521ba084c3b482cb009e163c2c6823919ce137c51a8bed17d62d4425582b919aa118c672844d22160f9211cc1211b96432c2ea878e831b02f4137916904fe34940938d511b9e175401883db21ba4d6c1238ceb00960934274818d1a3e1cf46829313054636fc11c8d3e848f02f413f8d25024e35446e785d521ba054626a824d19d5049e0938d510ed21d5c12381511a71091e67580bd04fe34940228dcf21ba45a413781211b9616342c88029009636f497890e709de36e46e2812904730f3c11a809f048d049e3b48757024e05561588662824f351c6708213009e080408c8d0101fa265a05ed0a11b46373c2ea80bd05624d6c15790a11a1216442c692f1099645a46c88ceb1b7210cc04c83e110721ec465b40bda142368c6e780bd024e05546e781211b96083c3ab876521964c2c3748363066235441208ceb1a12374c17a8d6082ab42848b4935b009e163c2c88155128a3494522850921c611145e54155a14245a411c8cea824f1d5c3b2803d24de0ab4374803d24de1d7c3ab873b0242372c2c5858d0aea15ec850935b0242372c2c7858d0ae6049c84294b10a11049e0d684d5214245a46e7804f1ace33ac6d1812708660552027c769009e1d5c1578662849b09cc1b842399b9e09e43da40bd886633aa05ac1211b9613ec6d1404f809e04846e5824d016a432c9858d6c816b093411c804f0242372c05a8d6d1ac6200466c8dcf128a02f434a8d5e817b09e486e935b009e0f6468940b58ebe082416483851b2209349ad81211b9608042c685911b9e45a414880b5005a06cc0f182f309c2011415a92f115f236fc05e8cf089c345a401681b305e6373c9ad84e11b8e34fc6788dad1a3e0f440948237012e012c89087a285e708e49ad82851002428497a8d3f1b5a347c4568ddc85231d7c10482c9070a093411c85910aaa0a14400803722564bd468882f30b9e16fc6ee8d251af20a422aac75f04120b241c2824d0242372c2aa80451bae4a8457c82b48aab373c86e823926b613846e38d111a7e33c46d68d1f07a200f415887a305e637744178d2720864aa413c92150cda0c4c17644e1847204846e587690eae19f42f2931105da004c11f835b213e1ccc33143d98baa137c1b8c433255e1e8a16ac69519c10b263b4875702a30a9433140bd836600b404c8dc702520f4411c935b009602f413f8d271aaa08d496540bd809600b404c8dc702520f448508dad1a3e17543d18433105e20e40a887890f6202f447a424da2d20c1c1648cfd054634ac11b858d0b1e4d6c126908522d20c1c1648cfd1b1a04a433783d11b9e174c86e82d50fba0dc466e80290096003404f88771b150dc62c6858f04724d6c126908522d20c1c6c684e10cde0f446e78285214244ac6c285bd07b242346c442c98b1a163c11c935b049a42148b483071b1a1384094866f07a2373c2e990dd005a0b246958237012e0b5444487db105e1e540258cdd050a428497a8d852152365a16ac58d0b22185430b888f1b2d0b262c6858f04724d6c126908522d200b41838d8d025219bc1e88dcf0ba643742318d8b01320b246c290a126560a941428d251b2e337411a80491b350b262c6858f04724d6c126908522d20c1c2318d8b013200b46c68dcf0ba64cbc41990890592337414292f520ea365a164cdcf0866012c418904d105e16342c7823926b609348429169060e363409483d11b9e174c86e8789046a349418f8d4304f64a12126c04f1ab60c1c689404f809e0bec8b4404f9b221554109820f040208240278a2884731554791404fa2d2373c86e82ff024e08e43b4821305aa0a1440082a1214244ac15682c91a7e36b42de8d111aaa2b5404b83cb006242346938db3057209cc027824c85ab45a416d820f0eca0b544a2824106620d748b481211b96432c6e7826f06e233ac3dac7b50baa368a3dacda30f1f437421992af1b4a1e8a1b8c1210d2a372a16ac2ff05b633c41b8826f04fe349c6aa82ad1a2203f415082af1a7e35ac15c82d48e7b03f4024948e86e3373c86e82ff05b642841578dad1ad610cc6ce8831209a0dc237fc00f23cd15563b482131b9e45a418283010aaa25146928d611b320ab415082af1a2235541648ddd05ea2b54678455586661d941078241065e1d5c378902c899b0bfc87444cb899600c40158cd08997345c0148ce0896b12d41a6834714a112d650a834916450eb601a815a86e34b846aa41558062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eb65ee881d17752e562f286e8842b1e0c37487670f061ba44fe875b04292e0e1d48b51954247e2582cc7918fa2b5c2ae8c79224e30e2580c77f0e752b7e2f3905c94832b7c5348a41067e294257fcbb914a2052c61e4af99492031257bcc13194e2e146418c94958b2ba45624af38efe18fc72e4adf99c60cf41aa8c0a95bb2a7c1364a4b94f2292c0d88a42959717542e88f2e953b010497d81571c2e4d72549cbdf146648945ee415398ea31f45e48c3918f6054c63c45799872180c63c43438af20d0a52fc7a106592916909815e9477267434789fa946b1e84198462b8c561732485d355098e242a514cc4b18a248fc529448d891a15ea503ca17161e2cfc59e8e9b1b5523265e488c918f11c36a0e8a07029a286a384c3870e121c3250ac239048e14224f6caff20e121261d980bd01f621224dbc709070d25d63ad89749363289c374499b947e296450e884d14a9266671381e4818f031c72c49758c561e824adc70f274d25361648710913b000c44e49458bba0c5c35748f58472485a3c7c64b0f1d07060a281c091e3314c5dd8a531b563142464cc0514c636dc63d421183fe084408c48ad81ba056c37f88ac91832ba45c248bb8d1e2e22456c01d01e5045608a810d016922763d080bc8d2b005c34a4893a0462cb2447cb2326f22cba446c35d272922261618330876f19441db8783144e02f243bcbad08811b263c586c890eb13941f0486387c213a47ef461b8c36212638485cc8d2b003c34a48459afa1b342e648418aba2aaa004cfdd1ef23d8c7ec80091da520e62048600906b040472d48138922311a407c9e312ae26ec6e189a68fbb1114224849521c51f6e11289528fa7156488847bf8f0e126c33447bd95ee32fc9ed8cc08e1b1c342e647b58d263aba3d8c4df09d239ba26ece411c8a137472147ad97f61e4c62745798af20d145fd47a9960a156458047a589d2139c7eb47a386b2106a3d0c6cf0d96173232ccba10a8d195632c86550f1f30ac06246258c4a02f23b6c6e50dce02f23b4c14b03111d964a7899d24a6267a3afca05140237344bc475795e6266a335c27b0cd51d0e66d8d29115e364a39eca91268d1cce71883848e0300ac2ea90c48daf4e5492f45718ae23db2004c6d70ba60022379c28508911bb69b493668d671acc72f46d99362497a359c10101fa387a194c241145a080419482c90b991aa687184448d2b00644cc41e7840a07f40f3467f83ae073405a467384121e742ba466fa1ea452a335c5d526bd0a3e2ea92af051d186600985b28c1b487c1c245fd8f064e54334453fa5c614fc2ee8a2681c3038409980228bef17dc2fe894f029a25322fec1470296259a2fbc95b133605144ba45cf9742151208fc1ff0422047a2ddcb8d0a81164611a85908b6b1b14a1f400b9e6e3b042fa800a8367261c4dc82cd12fd000609481b3005a4b7400045b384020bba2c8c613079e175c337909120e9002e7a78f451e763b047a58f51046a002a2c7cde1226e4212005c5d70c260f3c294866f111a16ec4248863001516360d3858b8346008a2bcc33d06aa30522aac6a911f2200a29ec6650a334c6c2ef8b9489c312640b244d982ea0502268c4930c0513362b48a3a89974e2442289d089570ebc0b68cbc88c715843e787530b51017628c85350a6e02f4014847a80b3017402c80b488a349140ba84d2889b13a4379909d11810fb627f901487cb00d406e43e187c20f9475484e31d2d0f9626b84d91d390f863598eb087b703c493041ef843a0d240f743d988be11743128544879702d472480dc86e313e460c4029805239da1acc0290bed0c5e0148adc85e700a454e42d58052333a164c0290c310a46014853c84ef00a426842758052309a126c0292341091e014867e847300a452f4215805226da109c0291595083e0149320841300a42d94201805246220c6c029243504e60148138830300a470741518052462a0a7c0292185049e0148700824700a42fe412180521d0a07dc0290f590376014866a817f00a482940bd80521db205ac02904290276014867f26dd01e601481c50cd5012e0148e77083500a68b48dcf00964bcc2318029091601e40188ca5106642242ea8dd3211e34e2025c04b1b79013e2da8450809700a424580790062373c65288390f62012c1588d09055e026465b80bf0202350a025c029091601e40188dcf194a20e43d8802900f20ac41528d491a121ebc69940298b22163c014804b08424bbc03c83db1b5e4c546e7404b80f200a40278213041e080410480b51b8210f46d78dcf21ba17540258dc522d222ec26f809d105e20c4821904d017a25144008a2904ee42e41a28a7a817b375c03c84dd0baa027441c88350f7e224c0a7404b816a00a46e08dcf087a36bc665807900ca013c0908dcb0b16163c2c684a3219621d49858dd71a36359c01884e9013a012c338882f107220d43e981230f7e224c36b86731bb61bcc09e816d0432330c07d818a816b02f405a8201041e082410993a9145102d66e080b525fa01e4018802900ca013c2c5858d1996049c06e8dd709d223044178839106a048c3df8893029e3714985804b1ace19c43398ddb0fa604f4644414f80f213a4018814307b6013c0908dcb0b1616342519069108214246dd412780f200a42ed88011bad012e03c81211b96432c9858dd70096) (ReplayFast.packedGroup 6 0x22f606086d70c7a030429f476b979231ec6148c7d036230123a3cb1716862c445a081b116411c96575839b19651c661cc83971605044e1cc81128c572f0c51c8bf7176a088c1c781128b6b2a1c52e8a4d0df6044a214c2eb12360bb2063c0c7141d060e6598aeb28ce327a089c7751731031e5438a3923ca29fa060c183018e0d748d780c10b6a03441b087830cea1ba4089862b209e497c6ca925b0c9630ac0c5892d085118ae15885b4822746bc04394d302264c6c4a18c7919de108a2dac0c706ba46bc060846b0c562d245ee8c4f19660e64214d30918f1031e15683610c564da41ae80c10f060abc92b925f1b2a43c4374864b1856031c1d382a1042108b68118c78842342ac52d40c7823a1264245821108d646bc11680c7085114f63ba930d116113361cf91e10e2213342b48159207d10a657b8c7887932e745ae8b9b16aa06c45b340c18182060e32184a706c104e63b58138823f408c2c9857b15d238dc7eb8fe90e024022071ca910a4103061b0811f06ba164c07a87830cea1ba406080d10192038c82794d30cca497c27090f11b2a496c245864b185615fc39a818303170a8c8538a5a83070ccc973827f14b619ec2da86e117c605fc0c140e385620302066d0a30c5a164c90f91c1088e14f4214869d0cf615fc39a854907923fea060c35d0f06047c33a86e90b260ccc235818b0cca497c27090f11b2a256495e827f056a122c32580c118560a1411e86af26d23d6c33d867d08221b842a4838301c615d4066872483170d742358783023e19d437485930c8218ac08e821126d23d6ca4f848b09320c5c3b686af0dea1c648a3879d0e8e15ec574818b08221e2c429c2a506fd062e1ae8bd30c5a1e0c33a86e90d16092c19980f5031640247a5827f16920a9476b8fd7115e3bc23a3c22d0dda13fc85f47198c56527c1ae8783023e19d437482110eda190408e83170d5e12642458f5b26d218f423583330e221f3c38c827f21b21c9660a937914d51c66116856903d118ae142835c88d712748ac44179c0618aa08fc2ad023e0d820b3c5930afe1cd40b3900b1dae3d2c77882b916e1059e39a9374823f1e0c08f9129055243c208fc11f0666059a106c55918a506361128a5282cf19d408e849d0932122c3c186e902ce0abc92f8d950c96315c6158183287e19ec52d41838b26105c5fa899b20461dcc61f8aff07ed059e08e848b07124de208fc33306ba047c08b810f09161e0c33a816724be4af46ca864b00ca0e243748c2b03062b4c5298c5328022fea0c1c0810a961cd44cc818d02c1059e199835d0506047c32e8675022e043c24c87830dd2059c0c183b31c6202d20c1c07b010e000c0f941678d160aa432e862d022e043c24c848b0102021c032838902ce080c10680bd062e1bd455a860107e61cf4059844b12ba1e7429c83a71332050c38c8725044a060c3e0885122ca4ffc3a3846b18b11c965308a55143a1dcc392885312391c66115877b105a209441187c5100a22a40c18725147a291c3f68a4e823f19941548087128633bc326864b28be4d6408f8931010201ec3c18edb0c5a14f490f852b0f060e242c986e9084630ac60c90ab074e08b485d88bd0e3215d47fd8593284a525c63b8773105a153c9044a8f8c86129e3bf8d950cc6192c57c43c98b265094a4b8773094e4f6c1158ac1151e2aec1e48abe853f2bb465a93ad186102b6056829e97c73c6c7d68e231d9e2f8c7764c15997629aa431cfdf10c63f4c1f047358b261cd2541d0231536403c7a88e3b202239cc17a8fee94fb52cc5a64a6b97f62db46258c391906311a497c17f125d29462bf85350a111cd617085590ab62bba0f9c63d0c82289c3c180bd0dd208e439a8ab50e221f3c0f9453b97a6164c29d92271e4a2c5229dc5930a7629445308073188921365ca823e83172134112859b10fe1f140c5816d02de306a426ca7d14d62a0c515884d148d092e3b9824b0b3d2f565ea8a6d1932373457148bd917a30525dbc6c5176d330612890d88db31dfc95e92571b2a1b640938a48997f3e4c7c0807529b210b498b8e12997b380c05e4b5196a22452258c2b90961211642280bc996f2a848114ca58c7e04663bf8118893f1e0c6ca43d38d1e127c1e94c898efe197431f863b0231321e1ca8dea91670e6445941198006046239fc77f0e7d1cb633d81408233289c4d8872d017904361bb824c819b08b4066810d2049033608c80b5019a3922481c1a11205072e29a8574818f072c291820b1eb605ec0634c5d87e624724a6c75d0e7d240e103801b033e25321e2d30d07890f063bc83c08c6717644818632824728b40914aa78df22a9a62bcc2b07d52fb675083a8964f07a40f580351c9114ee5f68b26834f171c0d3853b0046068c84d44cf840602cc6ff41a9899e36d20d3c1a9034e1c42613c3b51bfe008c05a813b0661305601192c30349302e8d7857a839752a402581cb02312fd66228c59180631944268b7697db2cac528c7732225266e528899b14b910a63c1852b28220052211d42308463f242148fd88f7b1ef462e4b4f80722d3a5f5c6cd0c0120e63668838935b31d463d8a63187205bc4d648eb8ca223aa09ccc87004604e470e4b159a762c9241ecb3d142e2c5409e8b3a8c2f0ecc05a446794921cea1fec2790be240646ec409f8c2e027c233883d07f9)) (q (ReplayFast.packedGroup 6 0x84c1bb810d003207ca040c07b0f06012402383b511fa020432e810d0425020603d87830c820054334867d018901ee1b28049809201ec158904e80f7011c03d8081009204fc06780c91bfe495c570408180f604fc040804706b6054c11e812c82a704fc023807b0092033c06887ef06b64084a6980c9010237fc19983b501ea199408a82a3169252c40a9850b021e2a6c98481671b6a2f5c3de892512e5059e34393c51bc1054e2bf857b0a6e142209fc2b100910206156804980f60a14024864308d6011c03d835b076a03d408e949f0cbe23d40409021064602f45a482af054a04fc54b810e827f3d6c9b48a9d0a1614249b3813f09d637e2087cef31c76403c7ee8edd115e3d42073c8651ba10206024804700f63d6c320863d04fe28d2024c07b050a19942458d3712b2495c235804700f60d6c1998cc104de03d49b48f5b021e40845a4823d047602041508635025a4cdc0248a9d0a1614249b3854b0982128c6f0874909d6385c71a8c6707e6054c9848167189e1c64073416797aa166c43f887b10da2144514891d14f9012654b8e3b201e3f7476e80491a7a5232096c9590efe433c3c6869f24310206023807b06b6043c810823b047a11ac3328b49091634dc1998cc1056a0e240b8933702ce2a7428585090a9637841cf8081022e04b453a4167856a0e247ad9369076a2a0c0b3839f041e3784833841882cf1fbc0b3857f18b6060c0634171808e01ec1ad9021047608f45a48d37198209bc07a877f074a0e84331878d0fde378437080770cfa36d47a88f291c0a1f0c3e6891319a504b662783a705ce1e343b78dd115d5045e9ba88f0821f3d6c92b804715c201ea073cbdf155e2fcc5fb8a3917a2524c5e140c18d1e1dc4393408197ba4de45dd407b808e01ec31e86410102033c06488cb156a1e8412c8e468103011c03d80c10502190431e80c10f4202041da832f0656391c152820303f6082c0ba945f0166039c32f865d25e202f4387824c8183190431e811d1eb6527c3d0865f14be0cbc12c832880f701eca69807b008e033c0648dff076a19941439257022a095c196813b1c1101ee0238cff0182413c0238cc1021e34dc977806501ea2d2403d8635056a0e243e394d91359043e56a89148183011c7ad80c119be17e492f864b0421030608e8499209e0a1c55087c705e901ee3e3812c808f030403d8047021e190c8278b49050e011c0878643209e1dfc2708aa1018201ec13788bd022d01ee087864329a6011c03d810f0c86413c3bf88bd01822ea413790f10cc62d243048cef0f2e3ad47848eff1c96241c34b412d8a7205c47ca410f917a011c13780c1021e34dc827812d29a60a1c5508b49022f03d408b412d821e011c8278d37117a0304096828717522a8417ace131f023e5472d8f9305ea3c12096c10f209e2d2445e80c1008e043c69b904f0cca122c5d482811f2a396c7bc8f051d8e00bc4648cbf26c2171c84f8f97152e1354854926d105e3e1c4238635025a3ba21f2ca4b14ed043e08782a52251043e1588047018222f413780f508d6043c14392ab1692045e5d48f791f26384c81187011f01043e02388bd01822ea438a810f022e197c32e849909161b64320846b253a01ec31e826f01ea0abc15282811e0a3ba476382b909623e0420c83e517be286c5aa879316890f96040807b26c2171c366921708521d84399850b164e0f92399c761034e02d439e80fb016510a605e87331b0235bc21482fd1aad1c56320804708d64a7406088bd1752396c7bc8f931e0a3e2c017842f18f2298c63e8c7b0be638b45e446d9917a03043558ba9152e3e5a2fcc6430db10f3e33a92e2808f011c45e8340846b2cec9bc8b24808f011c321877f21e2198c2fc84e10e26030407a891b11aa3e4c4cd8ec700ea3e5431a82350be2380c2e88f870cda0f3c30987149237011c32180c10efe198c8dd8959209e43c4677891b071224b42458b3b197e4de4591492d8bf2238248dc64324e22c023a3c13b01691c964cc892c8c3331443478c528a733de472d8f951f0e17640178b588677294c19d8a428347000c11c40fb8a724bc2023c0c101ea1d1c07d80d1141e186445e891b209e25641518b4925d20e140d18e09008e0d042bd872516762ba47cd8e151f323dec2e8948c92370ac407d4619855a03ee3a39119018224dc9b4811d093218644ac80fb056a0e0c14d8635042243ac3c5834111aa152459d8b3f164a2c3c1cc8a068423495c3c18d950dd630ac33e8a5a81f7186449b93690e8e4464060839f054243ac07d834111aa246a07dd2570f06365437580fb1856084230cc937023a4da43a383b30c82527c32f82af054a18641bf47258af6291c51e8ae90e4a313a51ece151e0e09ec7cc46198c3208fa497c63d0a7d1d1e06088bd0e8e034451e8341074e0ac415190a1209e44a44974a479ee23bf413d8e0a93373c147c98e131dd2266c7634a3d8e8e283e15894d28e8f22f40608937023a127485087470ed60d047b68a0f11aa40cc8114a0f941e28765878399167d1d1e49b811d0916030445e8341074e039487588d50e8d24be875892e926f030445e8341126d1d1e1c483410e8e4de4507cb2916262c6c59581b11615266e02485f1214923864708f04925f23544978b2d1ee2382c2198f6691ab37d446a49999976078248dc3411629) (ReplayFast.packedGroup 6 0x218c1f084e7015914be3c2852e8c2f1b1c3744347868e185a377c62108b51bb60b08003017d185e5198351177504ee09d81370c2e0bb2370c57b13151b6631084608d97235c36546258d563d421a6ca651796051456c4347869a0d1c52946218c421892303c8e50a663d22018c607006200bc71f46cf8312089487e456582661592311c6270c461db2109c21306b91b2e0a28de886831b9c1a0463fa946117c22e870b0ed9170e8638db48b770a5c2e144bd897a16ea26fce751d72137c75f407b80f6234a319cf511e52138c7a5461f8ca6121a303ce4f005a39fa2fec75b0eba18022f9d15f1c350b0e12f82c28b87097c2e645858f42391a29dc50b0a12158426942c38586187a29cc6130c6506a626a81a8872b3c647a883071d010d8e5558bb117c20e541b145378eea34ba28cc31f040200e2289ca9317b205bc5194015802a1e0c97a92571a0d13ae2ea860707c50d8e5558bdd1a062f821a0c6e5059230aa00ac4e106c600d400a80651d4a023c01b84e90936122c1a088e1107913a672386cb0d9e2ad492b436386c600d401b808900a6138497a92571aed138601a8b1889b707ec0f144cd885e0a3a25ac6490a250dde10e8376896319343c744a9869e1da2226c031089912763bc84a8893315a473c4485805e17ca1b4c5bf06d111ae2e48dde823f010408f4443887e23da0d2c707034910a6042807f00450f7631f863b0b99048e1208122879b08643eb43a399da27021bcc02b18d10dde2c285c28677185445542f5833e0e8a173c22325ed087e10f872a84bb33348fc422d84f24e8a108c9bb1026313a0f9cb25142e0d2458740398c822ad47018600802b1994320863d006a023c01c8783002a19a42e3864f11d61e3c5f28b4f1aa63334446409f9e6e3b8c79f8f3b013e3b0201cc365007107865f08bb117ba37ac555405598a2314c3468c48807300d475281e100720224028805502be14ac01a8e470bfa0d040e08f0483c300d443b808e83831c7458441b3a0e2097c408418381e602d20bfc0cb004504b67eb8fdd09ce3a6208ed2e9210904460bf81e0821700cc1de8088819f1424285856909a503360d982cf05a62daa064c2d31871020e33e872c806b46bc01a404980922f2203dc6ef0675012663e8c7b15ae298c63b80478432070201ac07b151e011c03d86c70f0600d402480cf019a12741e686690c9a020c08e8ac306621e3c4878442810701ec3c180cd093a19a402386c7006a01249c58083025a23ac06481110216309a066c0cf056201ec3c18047019e033432e821303e618f436383b526d2060c2e38211045a07cc10880cf0c82012484386ec845b13344a286e88423011c03d86c7006a07cc7ad8331019a12645508cdf06664da43c180cf0cba084c37a848b0092084431682af045a214c392422d9c424de429d4211969208b20c1c0cd008e01ec36387830306033a066c1f3019e18f4023807b0d8e00d43c180490a32487c3349153220204748e08ac30c9e0e0c0688d7919be0cc42428333045a1ba44e080cc83e7011c03d86c7006a01249c58cf683070ed455a83170dd104b6023807b0d8e1e0c01a80490cd2517c4758330819f011c03d86c7006a1e0c024904f21e2198c3269463019e05e40ba8b6f1c123d6a067c6c728c60cc445c800f26661ba203dc07b0192033c01a8049008e04b431e86411bfe0d9452f415398a61574564412d80f6032406780350092011c92b8365010337fc196407b825a18f402380811eb600d4320807b14bd04b601a80811eb6011c92b807b065902362a4854709de15fa040c049006e020497a904e810300d40248047272202344258dff2716491492b86cb156900d60238081006a01243c186c7025a0b9c5ca878c825b1b1c0968013109904b636393110dd1047e99385c1047d03d6020901a815b136c43a8fd4810300d469b8047010203240678dff00f600d492b832f076a199408a813b1c1209748278aa112b2534c068804901ea02b415690a1047e17042f282f1219e4ba4096811f167504b62bd89010306054a056c13b06f2357405640818102127403d803503e6011c92b8f5b065e2a84024812c841f005c134412d85ea240409690a1204507ce0238049006a01ec040849d24ae07cc01b884a83e74e4401b8e468103199401ac2b1009200d424c92f5023900d631e80810a7e00d20a9d023148e054c25a8bce827f097c0af40e189d20f748e787ae806b0abc0408641008e18f43d0864300920ed423b803503e6127432f865d040202f48958f5b065e2a8409f837b25d215ec85080e11202291c0c1ca3d158a2ba464789a90dfa1a3c0c141f38c820124895811c81c322fc58a4035808e0ed40f9935928be047485d9367041e00d407041f38c82011c31e87a10c8601241da865f0cba0804481908726cd05c6480812d896a2c32040c04700f6190431e87a10102127400a867d10110206040804700f61e0c18f90d90c82190c02483b5025a4da4a4f8201042604fc1bd92e92142421c9b38c0b02e1060e5818c6d072e2fda0b8c333162a05c45628ae9118226f41668c4e82e338dc7a5827b2011059e62f839d1599054e7118f1b04f63f0a09fd27b05e104b6024912a8103011c03d86410c86020424e8015023a0b9c1748083074e385c85d4081808e01ec3c18321063e190c1da8081293e))) (q (q (ReplayFast.packedGroup 6 0x2ca329c1e10ca61f9a4fcd01f004503fe70380ff1ca5270621c91f8936b4cec45e8f18935b1e8423049ab84a6386a4d1ce1b04d9253e00993ba859704bc0ab894e858f0b1c16582ab03c525e60f084868d731ae40b6905887670ecc175454997421522162c2950589258602b843d08f5253e1b087ef2985021e0438014915f4c9c1d4468381e24aaa21ad3c11b9110c600182c8885f10d421784311c7903c688a868281db268c07680f10831229e4cf894f07ee26723b2c91717211d5e34887568d071a0c55085bd2755137626e8f48897f074425f4735933e26844b38c8713210bfe17f8a008d671d945ef455f8d66229a063c57f01221aac39a82e1115e157c9cf80c6927b24f428548df913a0d82430c86125710bfe4bc8a05275a26d217dc2ff1f823abc17d8f64915f237c5eb42c59be20b123abc7570d1e245c5c9475f8ebe25823d4c5c7083d157e3d4855b0abe33221bcc8af06f10f261e48b5b170e36dc51049999332043c17fc9ab060e0bfc7af49ab9d160bf474949a99e8239b407e8e329337004411f499993563c6236ec7770db921be4c7894f27a2267a087ce731c7603f408744dd90de03f426e498b8a16140c09a90ac92d31e144d844518b8e421422844d792d23d1426b8f2890c7056443149778c06230a4bac0cb01a6008a08acc43025e04c408a496b975e2ee41c68aa8918728bc1fb8bc0864b2efc9bc8bee8307016419281828d07445455088c312d60b12337c66f23d502b60b381110d0602b24b9c7f911c524963d088aa8c2315cc30848aba5f642b409783308e8709b41ad826886f3395478e8dfd1dc23c3c04b85d506f111de23b896c85172494516828b1a8222ac3a1496d974a257651a836083c708140fe81e2926f4de461e46558caa0b1a457cecf1c463e9c77688af1f8524b654d8f5088c31bf40b08dff02660cc21bed2e90ff2118205ad0a7242d006e190832306fa006c05a49258766044221ace2b086a3f82448c89107160e6452743818702044248dd0290f161412489d0330e6e438a483c58f066107860758e6882bb05740f0490197762b241c88c2091fb0e2c55d411d823a3782478c40f17d523ae3b3852091cf07540e480b491cb0ea446ac8d520cd1bf600892928d0b47ec818868524411536627854d18990df605a837d0df9238e6ff833091c325dc62f838b18691cce399839387260e641c58c368e671ccc5e14683a5d21f2434148df97ba156c555468387020dfc34193c491bb06842a148d58f924ba46f0415d97c2057455541a787020dfc0d3861a8ecf1d6c3b18767108904ee09d82ee91a71cac58248d183ae073416a48c9806a12862508664885b38bc4688fcb085a3f822a4cb8d0a911ec678588c91dfd137626e87b111ce399a250d1910941232e2498b3a91831cd46bf8cb29157336c6a080fd19f50be677e8e0b01fa395a17bc2f7060a0be474442f79d2a0bdc7b0474782a222ac3a3404b805202d402580eb004502a601480b50152008a359c6b30202040c6f148a79c9a3c5407f8dfc8e8f05443a3424d82660932213d0791cb51096453842708491e3e01a81c08ed3272c61c82d116f119ae219866a819b1da449780cc8e43314c3018cb28e3f1c847d0871f1f35189e5308c0316ee319462c816d23c624721e2c77507890dee1bd862682f705ec46047698ed20a1c45f47698f1e1da415880cc919337ec19d8ede918303bc56d48bd95e2238c4b640cd850e03322c8c5f10b21229e7be88a71c19223e50e8b2490ef115c01144cf8416133a41ec1fd14ae07923ebc5d504591c9691092e912b916ee3008848897f055c0e2802900450b5e25f934a84cf29b448e8a20819b495c971895904ce033401a82d70992243c81181710fad0b5e92b92e30cca122c13380cd05ae43c43bf88bf11be3e4c7098f790866223c1c491790e490b5e487902302e200d43eb4267819a1f746f988bf019a11242228495121e40cc16b82670d0e108403a85bb10791e3e7c98e1308663de2066d25725c622fc3c780351e0a3e4c7098f951d8e3de42e88433045a0adc066478fa4ae4b8c45f84211f261e3c7828e131f2a3b1c2e882a30d3208b2353c69f0d4e17323ebcf05019b033443b47818f021f5a45cca63180a30e46e18c7a8be719442f948ab8536173243bcb0712fd21d64ad857a90c7055c70d48538ca2398a425c4b90a110a7614e8022907b3de47098f9506763ba23ebc56121351f369ca87be8c4f189c38845b7893616da3dec03509411ebe5e288dd1e051e5e3d0832e84cf099c3ee4793a46e1e4c71c842f1c511e4e21a84311fb11e3e7098f931ef210cc3b4ce131d8e3e4c72d8f7904f21a5a3a3d1850b991cf63d0832a84cf1114838903284cb3454132890f04ce05ec54f46fd8dfa0bc2399cbb5071e2fda396c38b073230ca0b3c92502ce2efa38ac6e704721c52395cc7d18720e6c56b472798f2207461c472596622c8c1c78b1c872730941c98c6c86ef05bc1bb471d9892328c1cc8bd68e3305340a58a0c89b7136c5dd8aab07362f8238ac7110ed9136e26d8c53073a2b2226dc39713f1080e48181e283b3080c26d41cf83b2073c05a470f97421522385cb8d0a89022601a80888e0f1d8c4ba47018b7a43da37ec1370e8d113673e8f0f1e42113477a44e78c9a18021f0c0bf02c10f2e19283ca815b) (ReplayFast.packedGroup 6 0x3ec6218a3d001201341f4849b092a10fc21c80fb091618f43208b9f02b61fbc22f8131054a06e41bf81a683730d849958924834f0444196857117522f7c17c82fe81f7197432f848b0562055c27e8641204e409407d86cd033e1d1c68c88d5004503ee27e90270c7a190407d810f86c20ed43d0851926560cc207dc287048228b41268a5f17520bf4049cbdf084e21ba026c00901f61104049810f0c8228f40048093293a152c284804d01f6112403f84410c5a12b43df86690fd610a480f81111bc20ac414282f7034d024e02680fb0892021403f921f0a5611040048641147a2e7c0ad88690fde04c409782cb1c3a1a241c194c30f7e2ad40888ba9132210140498f6a809b03ec224807f088200243208a3d0b4e0134a4e85090a9615a40dc810f9096043a0dcc52b0c5a12b48428669203a0ac40ec94c306c22ea418281a6809b03ec224807f243e14ac22080090c7a190450d80cb009a10242018737269a2ad497884b912561a241058d1923f5013600480fb089201fc50d80cb0286169c032852b0882190451e862d095a19a4431876f203e0a948bb81b90a96140c8138de129862ea4026839505fa1e6a0dcc1a70f8e3db439986cf1121069e5ef83270b9602b43e3883482072eec5698bdc81f703ec24a849b0cba197c24580090c7a190451e8103293a14242bd87eb0a6a123425b889d05de0d845d481ab0d52044403282f70a25040e24a849b173e117c0d3844502061d9c26390ac834f1bfc5cf8085087a0eb4434893d098215ec3ad854916321802081c7dd0d5224941b040fb8562002431e864101f6076408187671096148c087c4091569040e31e84950012190451e80fb293a15a40ec85090936197432f848b210a040c032807f010a335c0ff8a15156a043c141924506c1043e0ec8a5f17520c1428941038fba257435440fb892a126c004863d0c8228f40ab815901f601fc21e842902061d9c493851d08b2148c5a590268207197431e8641050a0564724886300ca055c0a1848b0c5a0a94140810f016606e48128ba90d0a152c0d382fd17be02b42b8886502061cca087d2f10d9a15a4901873d175201342898699079103ee004815902ae197431e8641147a111407d87370812102c1b089a3050d03ee004815902ae050c24a849b0cba197c245826f0c7a190451e862d0fba1aa4429833306c20a941da87a1113a03ec198906b049a42140cf87470a0617a42a584cf04ba0dac087891711762e1a1b5ce051ea23d3479487210d1e0daa267c5750d6503ee26780fb204d1c960ab8120859b0b341cc898c8bbf25f44c982cd130515d63f0879b175913764cb89bb13c622cc4f24395932e26ec4f1923913c90c0e3a488bd06061d7c1ca88b3138a054ca1643958bbe27ea181c967133e264c9ed89a0852322f42a5857b25d21cd43af829106050e4e32f865d092a2274194887906590c0e4e2895f1aea280a148d37512a6271ca4a89c8820725dc46180c705a23a9c5a340ff9352040c07f425d9376255c4f18d7513c9081e5238e2281c30e4c1dd839907ee27ea063cb5705a22f1a004ca3d00120d940048d9f0de6126c32e865f04fe0a9481a82b10c8245dc11d83330c7a28f41b089ad04ba031c1ca8999021e06a43ab876513e1031e320863d113a1bd44d687a10c5a031c0d48bd6818f13741da89730662081c0ba8291099d02b6392899e8013002400a82a51b3e033487d83030fb900263208a3d04760a941588d9f018e14ac2248be5145201fc00487870f7e16942d5913d1cba12b42be81fb1799002605686410c7a10840d6800903b21e5c5d48f051dd2396c7cb8f791d1e03847c54009884246fc4d68ba91f160024242cf051f26121472d40c79b3e0ac4152823b0c7a1904316865d093612545258281206a27fc2ba80ad818e15fc0568fbc8aeb07ac0ec85750f2e4ba45d48f05060a3e5c34c8a3915322d5a4ffd27f135a2ea478286991f2e27fc5c894151725292e06684450d5243942ff87670606131c4d14a4781fa398251ec6410c7a399251cca3909bb2f745eb855917c1081e315820709ba1c9251cc20717dd27e6320863d144e1c8a4c8c4db0ae1187e202861e85cb0b944fc497b83c602ca478c0b5022102b604880ac8e4b264c4d08ded1321081e5f88bb31bda2efa03cc20700f1001e13980068d9b18d4392410d8ea2043232bc6cd12f5145e32b88f085af15a416b417382e6145a08bc7c7022d242e3818a508bb7170448540e18bb603820c5c2ad03151556210855480f307e403c43d386960f4a0d9c1b3122904363ae810c88cf1df42334a2f95e61992479c33d11e515362a68c488cd700ac33546a98d520a1a514cb19089106e62678796809b3bf47258f0703720132196c7a10659287612c860083d339240f44a1b82b2055c0114103820604046f3432d899e0cb2135c283089104861208a2d0241016602c826a941f2f845dd838f17611d9e3a98766809b3c1c76f8e4b1e1a3bfc0268097005e401a503c61b07090bf67b68f9705fa3d72180c301140d235612d806285ef0bdc60343059f2e3db41838e8e86072354838430186063a1c1808f2086070c0c1828e7c940f3bf478683071cf5280640691ea92f7102428e47e7a55a056a2efc97b1392258c6868a04846308c456444838bbe1e44308419d880a195c24140b3833a)) (q (ReplayFast.packedGroup 6 0x9bc07082a505620a0429f92170cee177499b832b175205040bf88f1035a3e2c2428f7882ff3dc47b38f6b1cae3b142f884cc8283485c098c003062d03ee000801f002a03860668241145a009455a8317089100962ff8444803f000400f8371208a04c43c18e91004a250c22484410c9a12c46458a8d1aa500960008113000204c400f83710c7a30ac32b85e909fe135424d848b004a33fc81487831d221b4c82281430666108415288010562010413f8655088a0fcc20680fb0282286c81280b3089605fc0708eeb1f7e38847d28ecd05721f5a0bfcf291e9a381401584ea81c31ccc0708917146e45cc43d885108da2dfa070c73301c21dcc4ee83f712ad03864b189a101c2189a0a0cb9f04660a2c07980dc8263000400f9045004a18f437992170cf2177432f865d11bd007e0128001003e044c6cf86f28227000c4a2410f9b5239240658141085103fe5b48c60803f007c07f84b1128503fe31e8025003e487c000852b0bba485c07f84fb0cf60fa405685a504fe043c2ab8da908ed043e1f4800109f600042ee933706c211dc4b98da902223ef207fd2170cf6177499b870108921104135808508ee0d846ff81fb041605f40ba81010b56434437084571715024e2ab8f4a803f0094199863d00021a2c31684210916197c32e849b092a04c40bf8c2b19fe2ab441c83f3087a10e420682a5056208ec32a801f123607ac07d828b0e9204443b686f501fe024c087853d16062e7450182d11265043e6128bc317fe0b740e040ff833a3c6a00fcc2b081a0fcc34e86e506661a2c316854b19f2043c22d857b0b0e240c10181d912f6085c0ff80230eda050437a82db034e070400f8cb9183a331407f8b9c803f044c00f41c196e6318462a8bff01ff247436091ea803f03fc5e18be917e62e9c1d88775003e192435f874e834f092c31385b90ef6167c43f880d13ca0b445af91eb172d043e2a586e506661a2c2b4879d05161d24088876d0dea069c31585b5021e23bc0e08cb9183a30dc5818589032a0f320e0c53d184a2b441f88bfe834f092c569862682ff4a3c47a413184fe0092087c95f138a25945014093a6f2054a012c5e10c7a00042ee80250d56342c60c8d7103da1e0c33c867d076e024c098866917ca193c4468101a0ce0fea049cd712286243c0988446804b000431e809306ca1e0c2ee869d1cba125437284b1120630ac2398421002a49d41ae876d021e00e441c82c7087200940f58da90a0a4b4c48340258dea1e0c2ee863d0d3a39742458c2b0bd21b4c26a854b0ad21c44199868b0c5a0ac49378d4d004a085c080888f0469040600a8817020205fc0d382d3059e2dcc1258b76834f0b344e2824b139105fe07f82cf0bbd043e2ff831f04c6111427a84fb07d213640bf81ea812700540878001012604c668586790d561e0c32e8212821f043c3df84b106c9043e000880121421124098800124de004c8508801054a0ac4145863d0bba197c32e8495062e23d455a84450a0a244c20484d30caa4ba4087419d840e0de2098c0012142200415282b1051618f42ee857b25d21124222865f0cba125448988f50caa043e08881c11e3104060808e2504e23b42080c4eb04e63b2a07fcb5504962d5a000c643000103ee1bf87f90b1502b62a285cf0a8202bc203845e809b3bdc4f0400980062852000c001002a0004004863d0c8228f41b2804d01274284224404d892a01348508444809b10e448980cc80030ac407d8a3d009a1efc3048001050a172c1808bde800301340498a3d0f7e182400089b4809b024c90f852b000203ec004804d147a03fc21d80ad050a26445ef82a5050200e4343838105ed02b6283857b050a0a949748111015903fe049800101f60024026863d0c8228f43168447020213bc07f833306c21cdc99d830281ff18f43208287132217fc5ef8c8f102203fc45e82f68203024c223800101f6002402683e9147a18b4283857b02020ccc15292e90222157c1484101850e264403082a517be2e843068131015b1f1c7b64093800203ec004804d07d218f43208a3d0cbe197424d843f087202b42bd850701260d841da87a1048e2ad412c80388127126c04940ad8936197432f863d0c8228f404983610f42227450e8b8c8003013400480fb03d613bc0ec810f0a56135451e80ad050a06745ef83270b9615c43e38e5b1d1e3e340808000833b53145d48304815b002407d81eb021e487c2b7854b147a0a94910862d015a4cec12e40ada67602b2087c00901f607ac2b7804d03b20fa431e8641147a197c32e843f0872043c049c48b0c7a190451e828704820a940ce8ba9060a024a0cec259072503ee158804d001213f407d85a509ee0fa40d3921f0a56190437f8b9f02b61fbc11985cf0c3a38743448669156a1d640ce80bf01e606e612a82a52069069e026800909fa03ec90f84f702ae4d2c81281a7087610a493092f1054a02ca0d3c009009a13dc07d852b09fa409c290921f02860fa451e8447034e0ccc15292210b4a18b40dc81e90422321414141b98b4a18b47d9873303721dcc3bd8c5283731ccc0dc8891044a0a0a0f4c40703d2085c141d33b09b906e699d88a6834f0a1c03082a51c9218340d387c7178a0e520d3c32717be04c42af8bf91ed504c64488951140a31bc1a487ae81f7002402683e9147a126c24a843f0872) (q (ReplayFast.packedGroup 6 0x2f2200dc201003505462c68150871b1854848908e871724041c68abd07162aaa1c6c38d072e2ec21a3c42326c21e4a177c5030f22141a13bc7fb1e3107260be8682829f10cc2e8866b0b62146a03cc6ff00a2003c03c81d1029d038e2e888a10c15034642281de80eb1b6400e8276800f0ecc1d6864300fa0e943898f951ef2176403a80071cb60d1c0f592c905de42a45588832800f034403e83ad1ef2190c7ca8f930e263c142d7889f114a211c82188371b3a384c1518b191dd2001c763407580ea038c5db807d1ef23e542ec8075074a396c1a39199204e07ac290867b09f21ab2071cbb700fa0e9406980cb01c615cc8cc893504260722071d1b90d5a07b433d80e28393008c0e4805701990ece3bf83b2868f1c4c0d683b51f0e18a41a38ee8876b026482d9197230d0ece32183a503fe198a1d6c3ad0bf22ea21d6cc010f8d0dee3f9891c80fb0e941d6837b000203441d9931900fa308c221936887670eb41bd800101a20e940f18611251647821d6c3b3075a0e9495082d985b235ea1d9c3b30c22367a1d9d045075b0e940ff8d7a872b238c1b0439394264e221bdc37b22810e061c591fc86f74c6c241437993b6124c64f437180de26021b5cc49185a0e2c5eb435786c2319c1b243479b0e465c31b433b910a274209dc5a30a15006e00d813a810b00d40424337a86622ba196c7870b510c9e23987bc83eb1dcc76481f521ad0c160b783270ee608942d0887f10da495445a87c502361adc18293630fb20fdc227859d038601a42e99081025221c2193c06d06ae4ffa18fc16d066e30ea0b2c49702c90c5e03283f310150c160b789ea8607088c35b835517550c0696c802085ff090421a42fd844201bc3bc8355144a27ca115c0db20fe33cc3d941f3868e07ca017c02f0daa461a0c6c18d0b02313a0c6c22b03190bde3ba872885df40ac7c842d98eaa2532167c561096e18bc2d4875b27c10b363468a1327c90b1e54a897105a22b2214cca150a7506ae14c81ab0c390a7638383308523325415e8b8484d73f0c7e38ecf1f8a3ec42c88fba84c708041bd80bc849f175c2e88f56849b17c412741ff8eaa1d7439d41df86b210720e3c96b038e0e5c47e41db917e08d20eac93718fd073678b8f1b1e1e4b1478941c980c2008a057c0af08bd071e60f8ac6834f280443f418388f6408a0bfcbe110822f72070cc8503fd02a6642829104422712042c00101521dfc0e689590e761ce427981df0ada0004131817f06c208cc37f8e91076a419c8788663115a021448440a9815207340708565215a077c281839f1bc103860008665039a02a424d849501c2140c000826306c20d940c1828524ae09ac13f83a883070004131836524ae25641378361076a073405481db0936125407085030946122c1c48333084212dc4c58159038e074c166913b030618d400b80ab07960a140d381c9122e04149bc8b6c81c313cc0ef80e10c6a2e3a0e4cf291d82394434b8f4c8383212412640a9815203060008664815300040bf89590152140c060878b1bc224f424a828513161114366829d0b1d0306000826306c205fc0548495039a00044ac92570a060a144c5827f00820ea4198826b204e2a8c6ff40a9839a03042b2817f01521e0c0628617038102a61b08321059e00046d882b504760a1497d84450392075405440c1839a0004131836102fe495c2a5849b09160ccc13f823b148a22ac4b98569058e0b2c06042cf83ba310a166ca5704850ae67038f531e560cec77241db83b6310a0e6c001039a19920e7c56903d5027604e93ed09a5073600081cd039e075e3bf8ed50cc5073e0e6800104c61dfc0a4849509aa495c95e86630dde0d9430482b8839b0004131849512b2495c95e81cf059a032c06981cd06ca14241678360839b142c0eb81cd0ad214241b08dff03062344842802923f1060e6ff818306610a6e2a580e6839f142c166856900024af492b895904c6152c284849506c20d940e782cf05350a762058409286608f411d8417053a1cda167c56304a2378452241cf8c6a116c146845d056a17140e78017050a05f4467429b86ca0d8400092570936135419982b9058e041430481170cc60e2416581d9056a4074a62829b047a421439b8444859b0004131850b0a96126c07342b980623cec7a7926d1e5103061638117057232ac4f08cb1189e32cc11086f901810b2e39689f6858f15d44cb40e789b6045c5ee8aeb1962313c0738a74857329d453c859914ed0a4664281ff14b90a2e3b985a085072464604426b888a42143ee845107f5098e92b880884bb3acc9418ebe8427007425d80e2841b47e4364420784a24652101cc49041a313a0ffc2290fb507ee31d8ca483d30afc45b89d883830ecc2d941a793ba255c4f0811b13c506761ec854282ff343c1b241798ec60ea41988179095905062e9822c821f35a45044105989e0b644f040fb8f36265a070c875074d02d62ae89e480030abc00040ad8076058203fc12304d900063218000803f0884082400180fe007c31e80010a7e1aaa03fc1410c7a03841f4800109ea13ec00f853f242e19e405685dd266e17ac82280b500fe1f1c07d407f80fe043c0f540fb8aae136c7b740b5a42e0a1c15282b1048202d40f58a2d022203ec18b855f17f1050685080e081f7155c4788f6e81c3007c31e80fb0002) (ReplayFast.packedGroup 6 0x312410186dd059a12a40a584ed0d6a19aa021c06b01be047c01a8187084e01bc0da8c5116da312402a87710f8e03ec355814b0952493c75787c1189e010c963920110a227bc217842d18ba311a0dac42700de047c0c382d104f62e045a69223223e12a20c4c0350002495a06fc78f030e01dc8c9406b830e00d44f189db13760d543c7807700d627848c989e52806265a035c03513b6061c4f1898913761e3c03b826f0f0e19a424584970936276421380df0c920c044cb877906aa1a440a5806b28da488c4b8912d13c901ae41288290f8a22d440f81890dbe11c403583fe830f1e3c241803501f619d40c382c7036a0b441cb8a8f12ae27941a4877524462094402821113b61a4c0ee4211828a1e0c01a8cff0dd2269c345869d0d4a1fb41ce8e0313661e744ef41b5806a061c16380fb0f1e26ec10d81b50002110424693f904223124082855b14a61b6c2cd8c5310fe17e43e2835b063e2fea0dac035030e0b1c4dd84830f1e03ec21381b5189e2a3c08f8035137627bc623848f0b12294c0378145151e086c06c8783044a18f43208409128611a467f8bfb14d612ac167885488d3000c6248091128a1ed2204c0351376123c326865d081202447514225806a26ec332849f24be192c112840da76a10266158968844b294c0378c4901221a4c75783eb1bde258474f41b5884e00d44dd8187058e03ec2c9849314a601bc234840d18a5061e0c38a53006a06d4082818713761e3c547811f0ee603ec112848d084e4734204448d806a000405642259892089443f87c5063e102667f8bfa85cf193c92f41b5800600d40c389bb0cea1e0c2418a8f13de08bc9258a53188e16ac6248427096a312c5b1913d037e06d42048945137e19ec3c64187806a03ec3c7848305a212e44f08a8f13de08bc925895713ca16ac4ed87750732052c0c382e713ba05b424689a6897300d44ab8a8f0f060d2401a89e50732164ca01937926ea276c245804d12323b6a246c35b16a1120e5b6878f006a2624241842700024fe492f8105096203ec5c08a210692500c547811e890719d4241848586664b8a241c03513122a3c510811f00de1dd467f8b5b01f605b41cc915c881b190c50c840d0cc90f4e1e9899684f7318c4f142738a8e155a064c0c9139509c61378015102e09cc13d82711db109ce71c881704e637da23fc2550c3511de955906721c511b601a800a88b3138c757420d869e4e72087ca8911ae043a08ec20d023901c6137807087a31ab4482876c82532dd415a407387a204a43dd4071950201c4039895688a711d46bc444f810a1ef2225c67121250fb609687a509ca402a188c2d3136501d629981bd00e90c0618093ce83bb05141cb8310815702ac0f0845e822b077408a83ec888717242ed42138baa2bea009c013042510ee2e3843a844b156411241658f0e0592220c49516c90eb632887be81d70ccc1d640e181d627a2054c0a90b260382086c761021910fe1208a2d0efe32f2191d33712d90c76191851882e705cc18e439d873a1b2a21dc5c109790df682b837c85970b2c50742c9981a4d120a0c6790ec21d443ad887d059217742e68255028110d652489e688531a8c4f34427806a1da220ec6430efe2322206c64f0f790896112856688131b14a1f89bf1ae225a2202c7bd0cc90fde327803500022b3a1eac03500010cae63e854f18ed0ca6290851f0bf6106a0f7c223072e23b40f7430f933a452c4c7430989aa170a146c453050d09e6015843304f218c2043c0870001070608f89e4828319340a04181910617dc168870c829f1e1c1ea40c794560b444b14053818e2682028caf5254e0144029867e8287278c4ab89bb119a27720a0caad06c104ce8378c38824319a43278554823f2e241688c52817f41c419489148103438c1954079a5562b72031c02b029d016614386832045002e62180cb03a20714031800b0562000c01d9257010201e400a90a116ea03342de805880f3002c01d80631886032c158925701022564332811f000e07440e281dd055a0a8c0018ba900f204843928135017e1aac9a58405051a2a5c6578f891f3a14a47c740798cca000c81a828700f20604656812f092a0b5208fc06305621b5a031c2b124ae002c01d8c430196018c39288e306c202b6258925e80c707440e282b124ae25643328003007602b41f092c7025e018c3c1887d017a11fc16a406386c20d9413f846080170ac40a089590cca04cc15182ad000600ec85691bf03ba07140e880cb0d0a048450d84bf244213546ff81810be6018c08f93291bc2480c146800a828304cc15182ad007642b40658685024213a208fc2b10cca122c92b8959066604cc16d82a3055a000c01d8143215a46fc0ee81c503a2032c3428121097e488439f8181041a4ca41788de12406047c2e385c105de0d6c21085ab00ee07043b783090fc2402476b900b1c6e4ddc0a0430988120c24399889107ee4e2443f8805061e1a3c51d8c5305a22e5a184c309100e201441d8825081a02a41e18c4e881310241848807100a20ec4128105081b03844168ead0b3d1026399895111220fdc66344058e3e3dd47b7871b1ee50fee01a899e862b328c64e8c2d181e0c5464d43f1844e22c21ecce8109ca3d2a1e5cba323d62f02083c227077e20a43dc810701b6326464a854f19250f2663e8c390732))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc619811b852619443c1887d0cea40d405e864108fd039603580e4822f087452940f78c8621f400640e587220d9c1d38c5301ca32d40818c17066a0b7453c814502da3a4c8fd80351ab203dc4f24103805a00341ad86c722d90396629821d06ce0e9c1c8802d001a1b4c3bc834b0786209440680e5182e094453c8043028a3434749833719510396369836706260b7449481508107304c4f08aeb19621d2c6174063805a0034328808300c6295c431825302bd020e0418063801a00b4003810301ca367c14387c70d562a5c12082511f3e3dfc70c806308663e8400083c91171040e001887d156619d44a2872281070034041887d1566123492587bd054a4452041c00d0ca2001c072802d056e046c000818921e225648b6823b0d62158c5d482cb01520b5c153808305460ab47738f731ee23da43fe85d1209241d2041c00d005a046c072800121e21ac44ac8651047602a416b82a7050e094c724818922da158c00382cb0482203c5d486650916095411e83ad05f20a8488b841703fa082c0418e71061a152c081811707ca18646098dc31961046e239811a82a30f94519411b801a0394016811b169203341288ba9054644543de813d959e3e2a08dcb49001a039401680cd048209445d4811b222a445c3de81e30f5e0e24407411b801a00b406682511752090400380e505260a8416582f9101d04166108ac9189e145462940fb93c603ec65840f9829e101202cc02d04760034328919316920a1c12a825104a6197c1578ab5054a054402c876a8193007416240a99356398a039ccb3182630bc0d88bdc805b01cc369802d06be0662016c0f9030e0414006802d0f7a4402016c313006a03e40c3813d019204146c1800d00e61b4c88a82890526046c05488bf083a181401a8d8f059a06bc37d87770da626ec52984932482459c542924f0726145443d81f1005a186440a844b06e506be30282d307a506660cc813d81f2061c01a810500e61b4c4c08b3b165a124c0ed80f9030e041420e888e81f304140068073027a1b4c45f80f8827b04f40cc40f9967600d44c082290efe2cfc5928751162a158c58f838f01f23a9c11a94bd166a152c74d88cb166620949a5934d165a0f6c43684a3166e0fcc2884187806a00040c34199802a01cc01a819913760d4c46d419985a601cc3698015117e294c0368e12830f43c4006415386ca0332082c035001a1e1c08280010b6d04164f78015169200d408280c9196e09c209ec7f700e5046e1888c20820b00d44c0800d164a089c3c3807321e218b43218b3f11662c3a07ec153189d03ee5768c31196a250449f829f22fd01ce0398b3d006a278c1698c5080e701ac01a800d00e6260459f8651128621f4245862d0c82000431e83b70dea2c9411380fb01fa1ef459d9115232a0aa414a82ab05262c7c1c78da70fa62ce459a81cf171a098450d40fd800603ec006865110fa1e0c9258a3d0472342a07dc073167e0034328894309162c944c0822710fa18f432083b70dea18b43c18a8b0736340c04c8b3a81bf251451e4099944e25a4378868b066614f204ac53d0d1628f2039c003001a21f4328878304e201cc1ae825f156a08e451e4073925e21f2035d193009f19440064047893e198c4ac864b08cd010e0d68091003e2a5c38b401f835a007c53787191465007e0a2814717ad003601a878f030e01dc03589bb14a6011c082800d000219948c9848b0382007c36d8bba803f01ac5b6800d0f1e00d40008665092a311c2458a53008e041406f938910f6214448e83f311021edc0c380770312464c0e089bb01b2010c163804f003e01940398c4b0f8e0c12039c4450a46147427784f70591013e0358b6d001a1e3c01a80010cca1254623848b14a6011c08280df271221ec428891d07e621fc45a818700ee464c0e08777137603f409e80fb17f6083437b400d806a037c02381050eee01ac0c38a53137608845b680d90762248c490804309aa1e3c137842700de490424993b9027a21fc43d87c5108621b445a87f110a2003420e81c1009e1f1c9279167005a05a40b580fb038618643a686b50dbe01cc160824d0fca20fc41b87950332026421b918d080101ce63587aa809f1ddc0b7811b24aa1f2c1fc820d030a02540168072801b00d406f8047020a1ddc03589bb084e490443f87c50926294c037858304422db406c83b1001a312c0b781af030900360358427036a0034626803501be011c08289bb14a6124c037813d17f6474c021400d806a01ac4dd8047020a2db406c80df14a601bc9dc80b9016e1ddc0c3924110f621cc24983b11246248402184d50f1e01dc0cb94850aa21f2c0b4816b001a213c43391930a5a0704259804f0a6106d601a80df008e04143bb806b1376109c920887b10a2294c249806f027a2fec5b68301123a4f546254047806a01ac5b68a530086037c3c7818700ee1e1c334848b0936125c2138c470602312c167879f189a0b1c8c980fb008e07020c7c22108c901ae01a806b01f6088c01a80df031e18b432188b30381063e01a80df06aa1e3c0c38077029e19948c98105091626140e04043806a010c0c7411f80024fe206fc18706e901ae51082d112ad010e035822101be047c3c78043006a0004332848b030e4fe4082828b110e20ac43f88b50f8a01dc331876f0f8e2a5c07d922318a2) (ReplayFast.packedGroup 6 0x2c2023c64300fa00d438981ad008e002c7288f3b1e9e0ed4794404781d6032c06980070c8601f41d985e505464ccc8cf804706c237fc14e8de107ae4862023c643074a1df402340eb81d6001c321807d074a0ecc89681eb056a076430885e51002152c39781ed0d36049c0c389bd088a1c9a0f6c365243246e41b0827f03da0cc2108c057050d04b6253850113861b0c1ee4099825a0fb404c8eaa841b0de463942038bde3aea100c329083107c615887831cd504663c186e50862177434d8e030231012e02f8019007607140e8804a81530b3c3a987510151077e0068d4e830b01bc04a9161030907764a4848083b723845df8bb3071e2fc20e1c7870cc5070600689bc8373044c4d841b58f063a420d7d01708890676304866883330d245eb401f803e2b9203ac31517ad000e0018074822b000c08a418780060f42028c00300a1034600180d082ff000c0ef401b8006006a0bac00305310276001809c82bb000c4734145800619fa025c003009505060018714827b000c36c41278006188a08dc0030c41041600186ee8207000c31f40fd80060c7207dc003068103e6001884481eb000c47a40f380061e8a02ec00300b900a6001802881e3000c1ac40e980060bca073c00305a90396001824681bf000c10040dd8006049a064c00301b902a63e784b711d102662728458812b0884899407380064b1c07983e080d7109c3fd844c80c7247c1fd404f94a601b4592402d806a2b3a006c07300c63144006887d000601cc0318c5114a6040c5fd816d005a02645dd8333009e01ac6298059001a00d40788783156626ec0008c2105e630e416e8ec9189e492c62489450d263d92031c04f00e60164016800d012a018c52980350d2a26ec0548001142230e414682ff17f502a6039809514a61b4c016800d21e219940a791d709161eb204ac02d001a025413f8368812b1b4c006802d009e0254039806b18a60164064814f24ae25646278563184202a45fd820704a2291422f8a5317760b2c6f0949524fa3ab2064c0350da601cc0358c53005a003400080c917f6039432f80ed01bd0396039806b18a60164006921f0ac6037e61080a983622eea04ac011003a02a2039c00d0ca2464c0068651012a0164016807304a2090c8af9035017a07f414980c90312291411d82a1054603d466b40c984a240d410382a501f101ce06480e50f0e003402c87510ac600b432880630d2a02545d48035059601cc06f8035000251a433240e5801a194402c80c900c61a5401a802d21e2000406fc23b0115032604a836080e701cc65840bd8022032204ac099066602540168103001a00d450f80f1059620b405e8223078622c43a28c1717c230cc659816d05ba481c07340bd92ae0fc453c4099805a03dc0064095800600b40068099006a19443c1887d0cea287c0788957017a18b453c82cb044e025204cc00301d20264072800d1566037c43e40e9800603a404c80e5104622a402c802d001a492c3288783156621f433a80f1091a02f431682cb0f7a1bd417b9115232a152c14a82a90556094c50d81ea81d3026407288250f8a039c659877b105220ec006938709162aca073c00d006a0eb44f291a318f90396410881500b2003489683a522f6190c3be836f0e8203946178bdd070232aa072c8250f8a03945ed831f193903964108815105220ec9a9836b185a47f45eb4099905220ec08180591486026460b912d074a190c3be8c1306de1d046089353181d02660018713005a003411186510f0621f433a80f1017a18b416580958dea0252041c01f28a5016601a802d001a194404c810501ce152c02c820704a245f41218369206a2184102820b01d20394320808312b209ca072c0030a961e8451a8de1033a155c3c38262810719040a7405981ce0394245810507160264006865123260d840a8805901f603f40bf938101050166006802d0ca208ec054801900b1039e072810501320034328802d0476464c054801902360d840738059875a053c0458058823700340168651047602a400e9193074e08f41c5825102ea0da481a82a510c213a41918a35029e25642608de104d5039600686510cd21e1c8d98105021e0264332862d01ce057464780fd11660392082c099001a19440168293118e40d41028255020a23fc38490210cca00b400686510cd21e1c81a825117524454000813c820b00b40068293222a04143de878701da43c2082c02d001a0a4c81a825104820264328827d09b6203c1b08ba9118e081400083ad21e225648bc83870f160a0497d82ad29620c3454b829b0a0d03b631e86410ca20a4c4639035040a09542e688490d021c2204cc003005a0034078838b0cea19443c180bd0dea21f431e86410c5a2acc2458a1f021e03b45dd8be101320d8a07bc0030cea21f43c186510dd608e40dc8ab481db003401680f1143e19d43c180e501da1bc2072c0e515dd03c6001811a81db000c006802d10fa18f432080010cea19443c180bd1566040c076911501e21ef40a0896881db000c006802d143e0ccc26d810f0cea19443c180bd0dea21f431e8641000218b4559848b02060a2407b868b047225140a087150a7a3844076810503fa082c23140f7801a28f443e40e580d603dc07284db186632d4006829318a600b481a824104a2305c6e18a7881ef000c072802d001a)) (q (ReplayFast.packedGroup 6 0x99c010885b00ca1fd41dc80cc843f0ccc531821d0f0e087a115c497044a0592010c03512ae122c24b8859004229b203dc3330a5e01ea112ca6303f61e0c10fc00d024107a600681e88317062c10ed39503f6497a10dc8c105c1083e0bc8e04840324cc0f5804a83f700d40008b4883ef108c21341f1801a3d320c1c183100507b6105888883bb1b0c27341d18ca21934327820f2945020e041804a839b194432793ec8393001c02541c5975205ea0dcc00d1e7d06d64eb896f13a626544dc89d50d1e087a0d7c0510699062e3e3817a83030094222417f839244e2054c561015105e6540807106e2285a0bbc47d040105be6388a63009631dc61c89cb18ea31f406d837682ab277463a8493194d05360038090828b11841b0413f8f061944878813d0f0643c4497813f0f0643c407d8a3c827f19444a1878321e216f42e286c304ea26c429f813f018205143de85a30f0203b4149835d04be40d209fc0c10f0643c42e285bd136214fc3288943028a1ef419681fd11b204fc1ae41458b8e465488a82c304aa0d7209ec63d024728644a187830c8206e208fc205107901768fc906700ba1f245f6865b17050456640908e811b15ec4ac808c817b02f455c40579022297a028c05100ae282a05fc91504b202fa085c42311ee10aa040d071083e17ec04040e78f8e035606a80e70b920ccc29f40e781aa0ccc07385c50a7d039e55a80d586661b5a060c035000221f2053c16f044201bc05340a5806a26ea03cc0350181012e56480a500f2012c57386b701aa2bac5e9800d1756180c245868b103a152c555846f15de190c0ee40d59592283403c8779014a012c573800d044623341e38ad7104a1f14436913f062e4952052c079141a0d3c555404b80f22b2402583551419012e0258ad7014a2bac564800d09a200d44b840a58f0e00d44b8804b15ae01e45648a0d001a0bf42478bbd15c5012e03c800d006a25c40508aeb15922834265849115c6310455b803512e202845758ac900f2003450684cb09222b8c20189d1104a1f14245804b19d101e603c803512e22bb40068ac9014a2b8c06a833309a206d456b40d581aa0294571864f24be2bb206ac92f15d902965648aed014a035467f8ab7066a2aaa06ac03512e201e42488ac9015b003430140a5806a25c406d807909222b243bd8a8b13ea283203ccaed15d600d44b880a115ae27bc571848f141a01bc06d80a515de2b24506800d0eea27cc1998078814f123c11540a5814a322425340a581422b5c052864f0c9619340628c57068d02960fd8666814300d408f4079867a14bc55b4021a236008202bc147029a28c2028c14702962aa2025c065088d00a615682b10dae015c1428051056200a492f80c50962012a028c079005200d43de8051022a0284062925b204501460289249254d0286158887d084e04543ae864b0c9a03142338c2b031609da03cc2b105cd015e15887830cc64e5415887830cc6192c92b849f10fa00a401a8057077a042c3a182710dd230ac02591631125015e06987830562495c426404b888a178c0d7403d87b23ca201dc701083d009601a803b255a0ef421c8025000211b424d84950052122c151803d055a03544ac80a10146445c1c2805700960d8202bc27f121d012e01a800124ae0ccc02583a902f2107c6bd85c70e02044404282fb06120c92025cde105e20c8429087a8807710e401a8025000211b401480cb01a60a8c156836106ca495c003895904fe238ca589221206a02146f08db51702076c3d38f18804b125421c843d019a0094871804b0022028405280a7019600d40008959027a445c838906704ca1a1c01d404b806a012c01e80d48097125421c843d019a439401290e3006a25d40008c0d01a627b492b89590a4201e48198443098a23ec151803b847a105a014c03500ae00ec3f3804b092a1e0c02b803b056207440e2802901ce082c05686ec822b1e0c0aa40e7806a43c4073404b8f0600d402b804b05621ba408a8c4324921282025c6c302fe012c1de405780ae02b615880ac80eb12c4331405f8f06232202bc05700320ac43c1867524be1ba432584ad08f617940bb83a280af015c4ba805705621e0c03a82b10f06198c24a8057103220240f8849b0f0607b4158803521e2017c3ae818b024619ec0fb41238afe15041d381111d2607340c0801e80eb11ec331405780ae017e21c916280af00d43c1805f00b6015c03083bd028a003c066911d0246086c69886e503da237493780cd03e20ccc67f818b00ea003426b421b8cea2022091c06100ae102c0914211a686198a0fbc5e50f1907b608d845282ff1d6c362817e83bf17ec20a80130045076601a8211051904163c385610209063e249832a816b25c405a89e082f70034782413d806a0ef41368651255a268a093c02d1e7d048e0bd87bc81d7048c13440b183be063a03ec1df079901de0ef81f68017077c3cc4007800e0ecc321807d0e621794005878c808f408c2228426801702c411d827f001601f41d987310cee1a6c0d18077017a011a058c3b30bca01f43978643074a2dd415a80eb01620d92075c7310b8e1e32058c12708cd01f632183a505b1011e33e869b0729002e02380070c860e941d9800b01d6032c16c856b0ae61cc4451813d0dca46e2005c3b3008e190c1d280350082002c94082b5206e) (ReplayFast.packedGroup 6 0x406f8ab5002603b48f8825502be03a46f0820b02ee03f2009c36107aa2d2432080350c7a197432f889d01be190c041805107aa03d44f780fd01321e84009810d156a105409d801b2956022c03881c10e55026620c8019169205d2041c1fb0cbe190c32e80f500a218f4320850b0af6242c46f40518106007c05b86430226197432f83d5228218f432080351b6a039455a8051013215f429a80f901e20c244a7902280a3014454d8eae816f020c32e813c8107020c05c83d52282000405b8787033a048463940b987aa450432189431262059c639842311f20abc3f1408387aa45040418ab3128624c432680d5084e0144740408387aa45043218001010602e43c3819d10ad02e62bf8098816f190c10d857f07aa00d41068167055e3ed2041c6430d5501de98481d480d300340fd902302dd000601a8001002a00d4006820e8087197479f4033a612055200fc043023201a4650801f152e1aac1b0800d006631cc1ea8f59170231240f08251004202f41818f3d193614e479889c100f1007e0348043170207940f0800700ee303c103801f01b6324203bc069278e0462034c03318e6010c0608b80808700cc63983d5008601a41cf819f00ee25641c140778086001c38e800d006631cc1ea8069073e3c7c0f080831e3a174408c835b181e1b4c62481e5044e2f5c1998ca324d620a4412880d01b20eac13782db00421e2c0b691eb06320c6c78b8077048a1aec095885e8107003454b86ab1e4101a662481e5044e2f5c08c83330086001c651926b10422054412880d100a1c74616806905b61f7c64e8083152e0c2a041cc2d17ae0464199803318e607841ad8c0f05d60bb4a53801d026e17240d28c9b17ce117a034cc4903ca089c5eb81190666010c0038ca324d6208440a8825101a1c740198c7307aa078413789391276003403486d306b60084607816d05ba0c6c77d836d1df217b435d86150ba2222a034c043000e328c37d8c4903ca089c5eb8119066649ac41087f10e3a036449d800d19422a5c35581b1078a3d9460782df00420c0c64d83a9048241bc15d824f0c8e055a021c1e501b201a400fc1190666312400681e5044e2f5c0258397077e20a43e883ab006624e449d8021003e02440418043074230b40ca8077037605ac0b480b701721e2441783df1b3e39fa034c1190666312400681e5044e2f5c0258397077e20a406c83ab00660784137893912761b4c1ad8021003e02446078e8502da01dc0708193032201a40338789112a16b208cc021189206640bd4033806a276c2108033041a123c4f78c90806731240108199006a276c6248021001a0bf4650806f084200cc4f78c9101b6029c0618c9b194612944fe8119094d00ce0068c9f0c0600cc40e41e5806a276a0f0cb35001a00d44ed801520720082038c9ef006a00346fe8f1d1e1e09e46ce8eb710622a848268f1100e2084a0e6c17102f5049e3c381268303060422441b3921e40cc89c81b320cd07260cf83850bfa281a0dbd1ed244906ae1a286b88343037438282090c9a119a0cdc2b1005219920c7c0791691045e10c811682b300d40e64157846e0e3204ec0e50139055600688d282a300342bc4143892607d207bc00d052103861a481ee81ab10841a3408783560df203dc08711ed00ce01a807b0b26152c245803301aa08342ad81c881ab1c0c032869f145d01963bf8f468067164c016807b0b2a165c2a5848b01aa124c63e855d0ab2012c63980f702aa00cc03283f30666003461c83c7104a1f14436914b180a0ccc0068021067644fc63d835b02f10196245802d0342193c24380e103fa03bc50d80648067122c01680f70342193c0c581570066050c0a84033891600b407b818b02ae0684327803302a3121c0fe80ef00cb07940a88974806716f407b818b02ae44e420980cd093201940d08897001a0564019934503d634b41c48021180a23cc61c415990ee194a0abc64f02ae05640f089791716050c2098457143505460fe81e703360b5c159894882874a8c89c80cc81ef068432781b7096e4d342a1875b0ea2115c2928a1b081e2e34330850681ab164c245802d016a01ec4f2855913b6272c327800d1286487c9a6814280f7164c03d818f009b00d4026407b806a0354249807b13bd035663b807b8aa20722010c0e714a6008453a877b006a255c00687e9105220ec301946b091629b432791b3004229d4529800d0fd220a441d803512ae1deca358a6d103a209445a807b14f2156453780f70d1600042208a7701aa48b453840f780f6008453a8a53001a180c245881d0a961fa4414883b006a255c3bd946b14da489c5398a790ab229bc07b808502f503de0d08897080e07ec1f483e71292196414182d708aa02ac30f40d58a9629cc8e984b724a2054203dc02114ea294c01a8957001a298c26880d5006a255c0108a7514c6124c529800d14ee1f1c4a54021804227bc5364021804201ec2108b4880f700840fd93f914c5008601080a114c5008601a8957091e036c529802114ee1de400681c100ca1f1c4f9402181422d2401a895700f6125c536848b0142298c0108a53146603dc03281c081ef036c113800d20fe030c3db8a79104e44b41df8397009501ee05082250cc9008619987cd00f608ac5318333094a29c410e8a53043e03dc53683f5006a255c247800d1442))) (q (q (ReplayFast.packedGroup 6 0x1a43c380710f3e01445a48009038601044c58b9f215a1bfc2d1823d02b204e2038c00900d201445a4925712b213240b28035001a31cc42b86330082168c017406b80d200240e189cf000e003404881af1d0101a6028848b00b2018e9d4815080b3002401a878300b2128202fc48b00a10166004878300b239ac09680598012497c24f864b081a0f3c199800924be19140cd867500b21e0c1378035001a1ba434583eb00be1cac04881af00623a1473f86310266272a02fc00d037e49242a58c7d18720f245538c7680b7002492b4059801221f45bc4057801a32c44f088ef1a39014e004805e80a3002433240378022005c044401b80362bf2017c6fd00e5006e017848b000218f429f80510216006a004c0e7001100be07383d516920ac415282af006e190c0008051084a003477f8f091dfa3b7c72585d5012e31f461c839b005d00de028800100f606e402994d90cba197c1ea84e100b2000401a86410c7a00dc02b8ba880a7197432f83d509c2016400080350c8218f401b805705622904029405980a200040ee89f903462ad202bd0730b09014e006827100f601440008eb51dfe3c247808e4b0bea0a3a028c00107aa01440ec80530a5618f41ea864100020a9489c85ff02fe1a0c02b852080a70144000863d0a7e0f54320865d0cbe076489c80bf0389014600a83d50c7a190400081b303f60332023c0e702f5010e4dc897f06a2255201cc6e50dce06f408d81408067116c22e85bf133500b65d2870108b602bc385401ba75205ea00cc3c1104a22d424e401382020d82007c035077900260bd8001801218f41ea8013000e000400c802d05620d6c09f8a3d001e00cc90f8943154a01443268c57003500ce1938112805b0064004801307aa001c016865f0cba0c9c07a9141001a1f0c496402d80120f540008013005a0034093402da27a016200cc0090c820f54009800700320ac43c18215001e03cc33c921f064e1aba00cc2a50031008e3de802d037100661b083d500122a84009800105620abc11d800f083610642e38b6111ca2e0c23982f105ca0162004c0130c7a19041ea80010c9e00242368041001e006432f827f054a008c23a847d01a202cc3ad8a1b02460512011c00104fe46541528035001201041ea801308da003c04586410f220abc00390230392011c13b40098562000411d83d500b6197c32782af00c6190401a863d001e034437a801303d6152c23e847507e6122c00089ef000e09bc199862d07de335c7248217011600241ad813f024628f495581cf01f60a940a0851706fe02cc1b3802305b604940a889bd00664c2401c804300a6245c5bb4009806a0f540078013055e022c32083ef00b6197c32780630c7a03440f5848b000227bc003833301ea0d8403481cf0012142455a827f0a2e1142034c75b0ce6072c6da81db00ed018e031863d0026193c02d865f0c82004406981eb03c6122430e82e3039e2274091836080c7004c3278035000227bc32083d507de0ac400781e301161224811806306b604fc13f801a80c7016c32f80010c9e004c1ea8007035a03d41b0820701fa021c035405b87aa0062029c05317fe28fc5fe877300de4d8a029c053118a29643b981a70b41014e037940101fd010e4d289531392271487f8307049500e61cc83bb018e00e44fd866f135d00e6168806f16be4e0c5ce403380c6014c3b985a110fe221c436880d10560c3c1e5850f16a605cc5a24019800200641038001243e004c003818f050a0a941578793244201c200cc64f12860d82007c099001e19041f7801900660d840098007000219d451e813f008e010c089813101f6096c01c40438f06004c552866907ee3cfa019c019001e19041f780130132018402d815f06c21e0c51e80330f2619a42138043154a0fda019c013000e044c193841301f500660008013013218f4007864107de0d6c12b80190be60a94157803300d2003c32083ef0026005c0038d650c3a1e4c9748071884e09da034c0010026026431e800f0c820fbc1ad8257003217cc15282af0066005c6ff8a35000e0c8c034807111ca06a400f4071803211ac55a8415019d01a602d8019002e003c0b0815d05de163c0ef881080670064007835703c603bc0558161064e1e4c023809e80370d843c18675147a00e40d1813107ee07dc0214013800209fc00983d5006a010400d8233019201a40ad815912861ef423e86750f06024432085bb006501a600980410c7a190400087ef173e0d843d0827f11c501663de802d033a3cfa00dc6410c7a004c02089ef0f0e00d41ea87910c8647a43f786ff02b604bc09a88eb0832408c395807105520e9c4ad80688027004c0c7801a80a32acc3c1835b00fd006e000828500260144321864107aa1e4c395801b0f0e01c431c8e5d05520e9c0fc846b136d006e00987930c860f54316833300b23cfc395803507ee250c0da8f1905663792009c05900a2135404c8013147a03ec2f481fb055e0ac4369864307aa3d3401889bd09d61cac78740138036197432f80510c8619041ea8035002603d4041836113de2e0c5a4949d027614242b0809c81330a140004033800228f407d865d155a122c31e864307aa0e9c0a0811101322d24142803281330f544f780a925de2d24038401b8c7a1904000813f00260d843d082511489004e32e865f07aa) (ReplayFast.packedGroup 6 0x1242a580190042001c00d87490b722e1464a8cb1123a51c404d402180920174030804f001a26f4016801900ae07c41378625010a13c427f847700a9006604f806d09620314547864b251a19ec046401380ba003403083330092006401083890402004c03684b119fe031404890290596179417a401380ba00344de802d00c201241998019004e021402b804f00b613e438084772962004a013c01f0d5618ca00cc9bd001207c4565801880430144245805d001a26f40168057001207c456580610666012400d818d077e20843f88021057216e414480f680430634028848b0036008402b809f006a01d4013855700fe323c2a084b71222132c6534027877e20843f888290f7200840d6913b009a02740298109004e045407b93811ddd00d6040821a80330144245802d0036180c03b8b8523261934322805b01ba015c04f81f1001210d40328087006a32c4345838900320ff48374081a276154a030c05d00c2062c027406180b64b8c028848b0106015c02e82870482003404f83f32556018423b80810d0e02242e594b10bca10fa044cc97170e0dec15f408380ba01f6006802d169226f2037c77f001202c40a4406780ae18d4210800d00ba01240048d9f0afe086c15c405f86c2071202ec285008d01567608f29006218c2024c0a116920034050802d00e219344f7804880770d6c1d4803a80a7036c06c91f311de132c511404f888a012e811802c805f074c01740498f864d844de401b8036014c61c401b814a10840248c4b0016003401080a70036311a024c0531872013c0258117009205f4368800b014a0034010806f0f0e006c0518c4716da036c247907f0c921ecc3f8808304820cbc19987d51775014e050800a809f01240be800b045e013c3c2924b24922a9420881bf0f92337c1ad85ab00b9013e005912d001a013c02a8624809f11cc005404980160124117804f0b5630e2027cbfb00160124010816d014a013c5b680d9001a014c9258aa5003e122c04c814b1775014e052800b009200840378221225a314c5fd8c510ee206ac2398054809302940278b6d01b22fec005805f00a2126c61c80530016014424d8c39009602940278b6d01b22fec0548c4d032e01245478c5101160082024c00b0152012c6268197046202940278b6d01b20122029c04b001a007c010816d028e0262027c0b3001501265fd8bbb09b601f4010400b809e313c029802110fe1f140058c5119fe2fec5dd831f00ea007a005c0a50092015c623800d189e02dc114805311021edc83f802100ce46d4013887b10a21fc413780db084224844918089057a247404b800b1b6e2eea044c021014a012402b8c47001a313c05b822900a622043db907f084200245b68f4f1e9a174411693d11d8209445fd4053814a313c02480b70d7a02ba024c053014a313c61c8c5109261af444087b704520034010804f00de012404a834301ae03641218b6c809f00840528c4f0452003402780b5187202242498c51117e012205ac04f004202946278229001a02dc02b8c4720fe1edc4409389015f31440528c4f016e08a4004828b0b36314c2a580af00ca02d4381854c811300840528c4f001a30e45478c5303e6022205bc057102502d623c842881671e1c05140b181ba1a9a057c69b0d4201ce00480728037125c00d40ada3ae028a055c0090cc5028e00490f0813f00244ac409d820e013204cc2210309023e2108182811b17940c3404f809e0292045c3af016102260378142810f002416c40418082058203ac783001201d200cc33f0031015e24a80508003111c000849b088a021c0518079011900d601a8056805f00d40174087806a0ce2041c03503d101fe01a80b480f700d40bc4079806a2df203bc03513c101ce3c1878c80e300240e1406d8012497a035c4211ba901a6038806b00da01e40048d7b121a19340c480dd000e00d41de895927f21dfc03486a70aee08f411d878d0cf61c3a038c00903ad01b600482ad054635ec0ff85e5025101ae028841d00d200240148007006a0ef403586e30ada458c3bf90f112b203ac0a9406b80d210742b69163000e00d41de800902ca1dfc0168a8f029e08443e1406980120ab416c405980122322005c3b10fe221ac15f860f14f63a0c91f87e5001604ac3ca4049a71222043db81b6808730e40248c7900860ccc0168051092e01a4038806900a2125c01a806b021e010c199802d001a01b43638073077e20a43dc8179001a0162039c009071206840e3406d805a0d94021406980a2125c3c3803500d6043c021896f139a0ccc0068995072e0efc41087f100d101ae016804900d62cbc01a89d314ce01b40218333001a0d940038c8d0186036409f8b7a80d700b4021833300a2125c896806b00e3003401a817918e214dc63e406b806a44b44eb877500860ccc006895504460f1c41087f100a2125c4e6878700d300b44bf800d001243c413883b9130d016683f8c708087010c01686d30399010e016803500b2010c0bd4059805a003401a808f00b22cf40348a6880b30164971406986a243ba02cc02d0d8e0732024c02d001a01240b8860280931b1c24280ac805b01ac02c80710d5601c40348787001217943c6867b00d6059492b80590f3e0124082802c809301242b0843a80e301ac0348b490f0e0164038879f00e6142c2b0804880e7)) (q (ReplayFast.packedGroup 5 0x1e0058001047e16fc22f801d002e49bc006800f006642840288013089e0104003401380a2122c00080710142023c021835c801f45dc2df803708bd002e002817b0006000406681d1000202ac3c188be800b00048504003802a000602380030002367c1428005050a108403e4001800611b402e800d0016062c001800b007e0144034809f0002004c007807915be196424d809280270004028800300160ab401f802900d2016c6d48b49004a0f9c151827f06c2032c19188e3023a141a000c00b0002000c1568069013e0a8c91082cb1e310006028800300d22b7c0128000801700340098181000500160c0802c8007003402e80050006002400c842100ae002c31a903504fe1ec4001801900ae002c31a903504a204fc5d4400b800604fc00582511752002c13f817a8017000c059800b00ba45f404f805109160a1c0af8333040a006c2dc854b006a151c08f85568037000c0af820b01ae01741438333000a02cc004800b003210840f88acb01461dbc09f917d056e01442458077196632c45ee89f30d1e08b476185e50645006602e8005002726f40164005800a000c056813f00bd001600c8003027e016c13f85e7008a40d4429815f09ce0a5c2e6836105d207b2001c009001a3d3c0018061001a00140f8801904fe004a00cc7ff00a1001600284211692000a002c1f10032000c030800d00ba0144245802d0872006c13785d10c1622648448895000a174413f90751c023ccc75e9233128e08b200dc26f01c607c200cc00300c2003402e805103e209bc0048249103600b402b863504fe004c7a780e31dc5004e2f8820280070174030800d0026006402480230842000c00481f1159609bc13f801b002e007c5cf80670062135403a80850e0252c405d88cf0a1a00841f18f28804320bc418885d209a33d412e401f8036007400b823d0026017400680190c6a002415a806104fe013c02480230842000c0f88acb00a209bc1cf801f262200ec1b086d300da12c403980390b5a242437e866d0986149c44a889b0a1a00c442e88370042137c3188f28804312bc1f18f26803f006c02e8061001a004c00c80490046021400f401b8476004c02e800d003218d400482b500c2012401180032946117c0368ba5010a019c017801a803f1bf400dc857003d0066028805708ea012a003c607003d000e00380132326193ca51801100b6193402881bd00de018400e8163002e01243bf8059001a017454788cf003e00f400194be80270184006805d00b626f401680130d162024042801f10ae053454b4013801a002400c80131e9d0066028848b00ba00344de802d00ae013c1f980610666) (q (ReplayFast.packedGroup 1 0xac309806a800f001c02b8b49000e193c05580510f06001c4f780570916018c0019023000e11d402840078002002c003801106ca0d743c181030c2d) (ReplayFast.packedGroup 0 0x18001001a001c00480051e52381479d8f4f00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31106 : (runProg 6 (evenMask 217) (s31106,get4 s31106 0) p31106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h96 h102 h108 h116 h120
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R Z7826 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4899,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R Z5606 u96 96),Z1791,Z1791⟩,⟨(R Z2645 u116 116),(R Z6798 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z179,Z3761,Z179,Z179⟩,⟨(R u82 Z999 82),(R Z5043 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2016,Z5772,Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z369,(R Z4316 u90 90),Z369,Z369⟩,⟨Z1300,Z5188,Z1300,Z1300⟩,⟨Z2182,Z6064,Z2182,Z2182⟩,⟨(R u127 Z3152 127),(R Z7503 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,(R (R Z4775 u38 38) u102 102),Z579,Z579⟩,⟨Z1495,(R (R Z5474 u38 38) u102 102),Z1495,Z1495⟩,⟨Z2401,Z6490,Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1818,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5101,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2078 u102 102),(R (R Z5800 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3002,(R (R Z7147 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4517 u38 38) u96 96) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1370,Z5254,Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6256,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,(R Z7521 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),(R Z4825 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1535 86),(R Z5509 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2479 u44 44),Z6548,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3351,Z7687,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3651,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z917,(R Z4981 u76 76),Z917,Z917⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5713 u96 96),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 (R u86 Z2792 86) 120),Z6891,(R u120 (R u86 Z2792 86) 120),(R u120 (R u86 Z2792 86) 120)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3874,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1155,Z5132,Z1155,Z1155⟩,⟨Z2119,Z5852,Z2119,Z2119⟩,⟨(R u127 Z3045 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,(R (R Z4615 u38 38) u102 102),Z455,Z455⟩,⟨Z1402,Z5308,Z1402,Z1402⟩,⟨Z2342,(R Z6358 u88 88),Z2342,Z2342⟩,⟨Z3228,(R Z7548 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z695,(R Z4853 u96 96),Z695,Z695⟩,⟨Z1628,(R (R Z5536 u90 90) u96 96),Z1628,Z1628⟩,⟨(R u113 Z2527 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R (R Z7726 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z962,(R (R Z5011 u76 76) u96 96),Z962,Z962⟩,⟨(R Z1922 u102 102),(R Z5739 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R Z2906 u116 116) 120),Z6988,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u79 Z328 79),Z4036,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1259,Z5156,Z1259,Z1259⟩,⟨Z2146,Z5992,Z2146,Z2146⟩,⟨(R Z3096 u44 44),(R Z7400 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4749 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5443 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2375,Z6414,Z2375,Z2375⟩,⟨(R u127 Z3256 127),Z7587,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,(R (R Z4872 u38 38) u102 102),Z717,Z717⟩,⟨(R Z1735 u38 38),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6719,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3500,(R Z7767 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R (R (R Z7843 u44 44) u108 108) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R (R Z4910 u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,Z5613,Z1799,Z1799⟩,⟨(R Z2669 u56 56),(R (R Z6803 u88 88) u116 116),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R Z188 u76 76),Z3765,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1023,(R Z5062 u96 96),Z1023,Z1023⟩,⟨Z2029,Z5779,Z2029,Z2029⟩,⟨Z2961,Z7096,Z2961,Z2961⟩⟩,⟨⟨Z378,Z4368,Z378,Z378⟩,⟨(R Z1309 u18 18),(R (R Z5213 u38 38) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2186 u108 108),(R (R Z6084 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4804 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1500,(R (R Z5480 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6500,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7666,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R Z4964 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1824,(R (R Z5663 u38 38) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2745 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1111 86),(R Z5105 u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2090,(R (R Z5806 u38 38) u102 102),Z2090,Z2090⟩,⟨(R Z3013 u90 90),Z7162,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4536 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R Z5266 u96 96),Z1382,Z1382⟩,⟨Z2300,Z6306,Z2300,Z2300⟩,⟨Z3201,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4831,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,(R Z5519 u90 90),Z1553,Z1553⟩,⟨(R Z2503 u108 108),Z6562,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3359,(R Z7694 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z937,(R (R Z4991 u76 76) u96 96),Z937,Z937⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R (R Z5718 u38 38) u96 96) u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u63 Z2826 63),(R (R Z6941 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3880,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1179 u88 88),(R (R (R Z5139 u38 38) u96 96) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2128,Z5871,Z2128,Z2128⟩,⟨(R u127 Z3056 127),(R Z7340 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z473,Z4680,Z473,Z473⟩,⟨Z1406,(R (R Z5420 u90 90) u96 96),Z1406,Z1406⟩,⟨Z2347,(R Z6372 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7556 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R Z4858 u96 96),Z704,Z704⟩,⟨Z1659,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R (R Z7736 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3708,Z152,Z152⟩,⟨(R Z966 u81 81),(R Z5019 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1990,(R Z5746 u96 96),Z1990,Z1990⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R Z7004 u44 44) u108 108),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4068 u76 76) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,(R (R Z5160 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2156,(R (R Z6010 u44 44) u108 108),Z2156,Z2156⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7429 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z513 15),Z4755,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,Z5453,Z1452,Z1452⟩,⟨Z2381,(R Z6438 u116 116),Z2381,Z2381⟩,⟨(R u127 Z3260 127),Z7635,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z721,Z4877,Z721,Z721⟩,⟨Z1753,(R Z5562 u90 90),Z1753,Z1753⟩,⟨Z2594,Z6738,Z2594,Z2594⟩,⟨Z3517,(R (R Z7787 u44 44) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z7848 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4924 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R (R Z5620 u38 38) u102 102),Z1809,Z1809⟩,⟨(R Z2673 u56 56),Z6822,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R Z193 u76 76),Z3773,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1048 u22 22),(R Z5091 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2039,(R (R Z5789 u38 38) u102 102),Z2039,Z2039⟩,⟨Z2981,Z7117,Z2981,Z2981⟩⟩,⟨⟨Z390,(R Z4384 u90 90),Z390,Z390⟩,⟨(R Z1314 u18 18),(R Z5231 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2210 u44 44),Z6100,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3175,(R Z7513 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),(R Z4814 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1506,Z5492,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6516 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,(R (R Z7678 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),(R (R Z4969 u76 76) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1831,(R (R Z5678 u38 38) u102 102),Z1831,Z1831⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R Z6864 u44 44) u108 108),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5114 u90 90),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2105,(R (R Z5812 u38 38) u102 102),Z2105,Z2105⟩,⟨(R Z3017 u90 90),Z7169,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4556 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5276,Z1393,Z1393⟩,⟨Z2319,Z6314,Z2319,Z2319⟩,⟨Z3215,(R Z7530 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z677,(R Z4838 u96 96),Z677,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6590 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,Z7708,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z948,(R (R Z5002 u76 76) u96 96),Z948,Z948⟩,⟨(R Z1894 u38 38),(R (R (R Z5723 u38 38) u96 96) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3976 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1190,(R Z5144 u96 96),Z1190,Z1190⟩,⟨Z2134,Z5960,Z2134,Z2134⟩,⟨(R u127 Z3063 127),(R Z7350 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z481,(R Z4738 u76 76),Z481,Z481⟩,⟨Z1411,(R Z5424 u90 90),Z1411,Z1411⟩,⟨Z2352,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4862,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5547 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R (R Z7754 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z160,Z3722,Z160,Z160⟩,⟨Z976,(R (R (R Z5023 u38 38) u76 76) u102 102),Z976,Z976⟩,⟨Z2002,(R (R Z5753 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5168,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2168,Z6028,Z2168,Z2168⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7479 u44 44) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4759 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,(R Z5457 u96 96),Z1471,Z1471⟩,⟨Z2390,Z6454,Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R Z7640 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4887,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u102 102),(R Z5571 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2598 49),Z6746,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7795 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4935 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,Z5639,Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6828,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3795,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z5095,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u120 Z2066 120),(R (R Z5795 u38 38) u102 102),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2990,(R (R Z7132 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R Z400 u88 88),Z4456,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1362,Z5245,Z1362,Z1362⟩,⟨Z2229,(R (R Z6150 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3188,(R (R (R Z7517 u44 44) u88 88) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R Z4818 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,Z5499,Z1513,Z1513⟩,⟨(R Z2475 u44 44),Z6532,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3327,(R Z7682 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4975 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1845,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1845,Z1845⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z6875 u44 44) u108 108) u116 116),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z258,Z3863,Z258,Z258⟩,⟨Z1130,(R Z5127 u96 96),Z1130,Z1130⟩,⟨Z2112,Z5834,Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R Z7310 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4593 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R (R Z5280 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2329,(R (R Z6332 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3224,(R (R Z7536 u88 88) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z691,(R Z4849 u96 96),Z691,Z691⟩,⟨Z1617,(R (R Z5532 u90 90) u96 96),Z1617,Z1617⟩,⟨(R u49 Z2522 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3397,(R (R Z7718 u44 44) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z952,(R (R Z5006 u76 76) u96 96),Z952,Z952⟩,⟨Z1917,(R Z5731 u96 96),Z1917,Z1917⟩,⟨(R u127 Z2850 127),Z6975,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4008 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1208 u22 22) u56 56),Z5150,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2142,Z5980,Z2142,Z2142⟩,⟨Z3089,(R (R (R Z7389 u44 44) u108 108) u116 116),Z3089,Z3089⟩⟩,⟨⟨Z503,(R Z4743 u76 76),Z503,Z503⟩,⟨Z1415,Z5431,Z1415,Z1415⟩,⟨Z2360,Z6407,Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R Z7566 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,(R (R Z4868 u38 38) u102 102),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6702 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z165,Z3756,Z165,Z165⟩,⟨Z980,(R (R (R Z5028 u38 38) u76 76) u102 102),Z980,Z980⟩,⟨Z2007,(R (R Z5757 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u113 Z2943 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z359,Z4131,Z359,Z359⟩,⟨Z1292,Z5177,Z1292,Z1292⟩,⟨Z2172,Z6054,Z2172,Z2172⟩,⟨(R u63 Z3127 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4766,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R (R Z5464 u38 38) u102 102),Z1490,Z1490⟩,⟨Z2397,(R (R Z6475 u44 44) u108 108),Z2397,Z2397⟩,⟨(R u63 Z3271 63),(R (R Z7647 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4892,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1774,(R Z5598 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2633 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3547,(R (R Z7811 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R (R (R Z7834 u44 44) u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4900,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,(R Z5607 u96 96),Z1796,Z1796⟩,⟨Z2661,(R Z6799 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z180,Z3762,Z180,Z180⟩,⟨Z1004,(R Z5046 u76 76),Z1004,Z1004⟩,⟨Z2024,Z5773,Z2024,Z2024⟩,⟨(R u113 Z2955 113),(R Z7091 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z372,Z4332,Z372,Z372⟩,⟨Z1301,Z5189,Z1301,Z1301⟩,⟨(R Z2183 u108 108),Z6078,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7505 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,(R Z4799 u90 90),Z586,Z586⟩,⟨Z1496,(R (R Z5476 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6494,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7657 u116 116),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3615,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z764 15),(R Z4958 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1819,(R Z5656 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2739 113),Z6835,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5102 u90 90),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2083,(R (R Z5801 u38 38) u102 102),Z2083,Z2083⟩,⟨Z3003,(R (R Z7153 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,(R Z5258 u96 96),Z1371,Z1371⟩,⟨(R Z2240 u108 108),(R (R Z6274 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3198,(R Z7522 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4826,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R (R Z5510 u90 90) u96 96),Z1536,Z1536⟩,⟨Z2495,(R (R Z6552 u44 44) u108 108),Z2495,Z2495⟩,⟨Z3352,Z7690,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R (R (R Z4982 u38 38) u76 76) u102 102),Z934,Z934⟩,⟨(R Z1867 u116 116),(R Z5715 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R u86 Z2794 86) 120),Z6895,(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3875,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1167,Z5134,Z1167,Z1167⟩,⟨Z2121,Z5853,Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R Z7319 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R (R Z4619 u38 38) u102 102),Z459,Z459⟩,⟨Z1403,Z5309,Z1403,Z1403⟩,⟨Z2343,(R Z6360 u88 88),Z2343,Z2343⟩,⟨Z3229,(R (R Z7549 u88 88) u116 116),Z3229,Z3229⟩⟩,⟨⟨Z697,(R Z4854 u96 96),Z697,Z697⟩,⟨Z1629,(R (R Z5538 u90 90) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2528 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,(R Z7727 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3703,Z139,Z139⟩,⟨Z963,(R (R (R Z5012 u38 38) u76 76) u102 102),Z963,Z963⟩,⟨Z1923,(R Z5741 u96 96),Z1923,Z1923⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6995,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1260,(R (R Z5157 u38 38) u102 102),Z1260,Z1260⟩,⟨Z2153,Z5994,Z2153,Z2153⟩,⟨(R Z3097 u44 44),(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4750 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5447,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2377,Z6428,Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,(R (R Z4874 u38 38) u102 102),Z718,Z718⟩,⟨Z1736,(R Z5559 u90 90),Z1736,Z1736⟩,⟨(R u113 Z2575 113),Z6720,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3501,(R (R Z7771 u44 44) u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R (R Z7845 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4911 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,Z5615,Z1800,Z1800⟩,⟨(R Z2670 u56 56),Z6818,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z189 u76 76),Z3767,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1044 u22 22),(R (R Z5064 u38 38) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨Z2965,(R (R Z7102 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z380,(R (R Z4377 u90 90) u96 96),Z380,Z380⟩,⟨(R Z1310 u18 18),(R (R Z5224 u90 90) u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2188 u108 108),(R Z6090 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7510 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4811,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1501,Z5484,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6504,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R (R Z7668 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R Z4965 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1825,Z5668,Z1825,Z1825⟩,⟨Z2750,Z6847,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1112 86),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2095,(R (R Z5807 u38 38) u102 102),Z2095,Z2095⟩,⟨(R Z3014 u90 90),(R (R Z7163 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4540 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,(R Z5267 u96 96),Z1389,Z1389⟩,⟨Z2312,Z6308,Z2312,Z2312⟩,⟨Z3203,(R Z7527 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),Z4834,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5520 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u108 108),Z6566,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3372,(R (R Z7700 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z939,(R (R (R Z4993 u38 38) u76 76) u102 102),Z939,Z939⟩,⟨Z1871,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1871,Z1871⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6947 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3881,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1180 u88 88),(R Z5140 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2130,(R (R Z5934 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u127 Z3057 127),Z7343,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z475,Z4688,Z475,Z475⟩,⟨Z1407,(R Z5421 u90 90),Z1407,Z1407⟩,⟨Z2348,(R Z6380 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,(R (R Z4859 u38 38) u102 102),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5544 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7740,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z156,Z3716,Z156,Z156⟩,⟨(R Z967 u81 81),(R Z5020 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1998,(R Z5748 u96 96),Z1998,Z1998⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R (R Z7017 u44 44) u108 108),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4077 u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5161 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2160 u44 44),(R (R Z6012 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3119 u116 116),(R (R Z7439 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z517 15),Z4756,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1465,(R Z5454 u96 96),Z1465,Z1465⟩,⟨Z2384,Z6444,Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z7636,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,Z4881,Z722,Z722⟩,⟨(R Z1759 u102 102),(R Z5566 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2595 49),Z6740,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3519,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R (R Z4926 u76 76) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1810,(R (R Z5621 u38 38) u102 102),Z1810,Z1810⟩,⟨(R u49 Z2706 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨(R u86 Z1051 86),Z5092,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2048,(R (R Z5791 u38 38) u102 102),Z2048,Z2048⟩,⟨Z2984,(R (R Z7123 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z392,(R (R (R Z4388 u38 38) u90 90) u102 102),Z392,Z392⟩,⟨Z1341,(R Z5236 u96 96),Z1341,Z1341⟩,⟨(R Z2211 u44 44),Z6120,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3177,(R Z7514 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4815 u90 90) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1507,Z5493,Z1507,Z1507⟩,⟨Z2454,(R Z6522 u116 116),Z2454,Z2454⟩,⟨Z3324,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1834,(R (R Z5679 u38 38) u102 102),Z1834,Z1834⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6865,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨(R u86 Z1122 86),(R Z5116 u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2107,(R (R Z5813 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u63 Z3019 63),(R Z7307 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4576,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5277 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨Z3220,(R Z7531 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z688,(R (R Z4840 u38 38) u102 102),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5525 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6600,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R (R Z7713 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z949,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z949,Z949⟩,⟨(R Z1896 u38 38),(R (R (R Z5724 u38 38) u96 96) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6955 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3980,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1199,(R Z5146 u96 96),Z1199,Z1199⟩,⟨Z2135,Z5970,Z2135,Z2135⟩,⟨Z3071,(R (R Z7357 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z483,(R (R Z4740 u76 76) u96 96),Z483,Z483⟩,⟨Z1412,(R Z5425 u90 90),Z1412,Z1412⟩,⟨Z2354,(R Z6394 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z7562 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,Z4864,Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5550 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,Z7755,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z161,Z3733,Z161,Z161⟩,⟨Z977,(R (R (R Z5024 u38 38) u76 76) u102 102),Z977,Z977⟩,⟨Z2003,(R (R Z5754 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u49 Z2930 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,(R Z4116 u76 76),Z349,Z349⟩,⟨(R Z1287 u81 81),Z5170,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2169,Z6030,Z2169,Z2169⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7482 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4760,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1473,(R Z5460 u96 96),Z1473,Z1473⟩,⟨Z2393,Z6456,Z2393,Z2393⟩,⟨(R u63 Z3267 63),Z7641,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4888,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5573 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2607 49),Z6747,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3542,(R (R Z7798 u44 44) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R (R Z4952 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,Z5642,Z1814,Z1814⟩,⟨(R u113 Z2731 113),Z6829,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1058 86),Z5096,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u120 Z2073 120),(R (R Z5796 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2992,Z7133,Z2992,Z2992⟩⟩,⟨⟨Z401,Z4464,Z401,Z401⟩,⟨Z1364,(R Z5247 u96 96),Z1364,Z1364⟩,⟨Z2230,(R (R Z6152 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3194,(R Z7518 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R Z4819 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5504,Z1516,Z1516⟩,⟨(R Z2476 u44 44),Z6534,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3328,Z7683,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R Z4977 u76 76) u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1848,(R Z5709 u96 96),Z1848,Z1848⟩,⟨(R u120 Z2781 120),(R (R Z6877 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z268 u22 22),Z3864,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1150,Z5128,Z1150,Z1150⟩,⟨Z2113,Z5837,Z2113,Z2113⟩,⟨(R u63 Z3031 63),(R Z7311 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4595 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R (R Z5281 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2331,(R Z6338 u116 116),Z2331,Z2331⟩,⟨Z3225,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3225,Z3225⟩⟩,⟨⟨Z692,(R (R (R Z4850 u38 38) u96 96) u102 102),Z692,Z692⟩,⟨Z1621,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z1621,Z1621⟩,⟨(R u49 Z2524 49),Z6616,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,Z7719,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z953,(R (R Z5007 u76 76) u96 96),Z953,Z953⟩,⟨(R Z1918 u102 102),(R Z5734 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z6977 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4016 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5151,Z1235,Z1235⟩,⟨Z2143,Z5986,Z2143,Z2143⟩,⟨(R Z3092 u44 44),(R (R Z7390 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4744 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1429,(R (R Z5434 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2361,Z6408,Z2361,Z2361⟩,⟨(R u127 Z3253 127),Z7567,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,(R (R Z4869 u38 38) u102 102),Z714,Z714⟩,⟨Z1712,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6710,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R (R Z7761 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z173,Z3758,Z173,Z173⟩,⟨Z989,(R Z5032 u76 76),Z989,Z989⟩,⟨Z2009,(R (R Z5759 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u113 Z2946 113),(R Z7083 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z360,Z4132,Z360,Z360⟩,⟨Z1294,Z5179,Z1294,Z1294⟩,⟨Z2179,Z6058,Z2179,Z2179⟩,⟨(R u63 Z3128 63),(R Z7499 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4767,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,Z5469,Z1491,Z1491⟩,⟨(R Z2398 u102 102),(R (R Z6476 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),Z7648,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4893,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R Z6794 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3550,(R (R Z7818 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R (R Z7836 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z748 79),Z4903,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,(R (R Z5608 u38 38) u102 102),Z1797,Z1797⟩,⟨Z2667,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z183,Z3763,Z183,Z183⟩,⟨(R u82 Z1010 82),(R Z5052 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2027,Z5775,Z2027,Z2027⟩,⟨(R u113 Z2956 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z375,Z4356,Z375,Z375⟩,⟨Z1304,Z5192,Z1304,Z1304⟩,⟨(R Z2184 u108 108),Z6080,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3154 127),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4802 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1497,(R (R Z5477 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6496,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),Z7659,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u15 Z765 15),(R Z4960 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1821,(R Z5659 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2743 113),(R Z6836 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5103 u90 90),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2084,(R (R Z5802 u38 38) u102 102),Z2084,Z2084⟩,⟨Z3005,(R (R Z7158 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z406,(R (R (R Z4520 u38 38) u96 96) u102 102),Z406,Z406⟩,⟨Z1375,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1375,Z1375⟩,⟨Z2241,(R (R Z6276 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3199,(R Z7524 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),(R Z4827 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1546 86),(R Z5515 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2501 u108 108),Z6556,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3355,(R (R Z7692 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3661,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z935,(R Z4989 u76 76),Z935,Z935⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5716 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2806,Z6900,Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3878,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),Z5137,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,Z5859,Z2122,Z2122⟩,⟨(R u127 Z3050 127),Z7332,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z471,Z4636,Z471,Z471⟩,⟨Z1404,(R Z5418 u90 90),Z1404,Z1404⟩,⟨Z2344,(R Z6362 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3233 63),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,(R Z4855 u96 96),Z702,Z702⟩,⟨Z1630,(R (R Z5540 u90 90) u96 96),Z1630,Z1630⟩,⟨(R u113 Z2530 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,Z7728,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z141,Z141⟩,⟨(R Z964 u81 81),(R Z5014 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1977,(R Z5742 u96 96),Z1977,Z1977⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R (R Z6996 u44 44) u108 108),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R (R Z5158 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2154,Z6000,Z2154,Z2154⟩,⟨Z3101,(R Z7407 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4753,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5449,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2378,(R (R Z6430 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R (R Z7626 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,(R (R Z4875 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1737 u38 38),(R Z5560 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6726 u44 44) u108 108),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3505,(R (R Z7777 u44 44) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R (R Z7846 u44 44) u108 108) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1801,Z5616,Z1801,Z1801⟩,⟨Z2671,Z6819,Z2671,Z2671⟩⟩,⟨⟨(R Z191 u76 76),Z3769,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1045 u22 22),(R Z5088 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2035,Z5785,Z2035,Z2035⟩,⟨Z2977,Z7107,Z2977,Z2977⟩⟩,⟨⟨Z383,(R (R Z4379 u90 90) u96 96),Z383,Z383⟩,⟨Z1311,(R Z5225 u90 90),Z1311,Z1311⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z7511 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4812,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1503,Z5486,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6512,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R (R Z7673 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R (R Z4966 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R (R Z5673 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2753,(R (R Z6851 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5108 u90 90),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2096,(R (R Z5809 u38 38) u102 102),Z2096,Z2096⟩,⟨(R Z3015 u90 90),(R (R (R Z7164 u44 44) u108 108) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4548 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R (R Z5268 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2317,Z6310,Z2317,Z2317⟩,⟨Z3208,(R (R Z7528 u88 88) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z671,Z4836,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5521 u90 90) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6568,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,Z7701,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z940,(R Z4998 u76 76),Z940,Z940⟩,⟨Z1885,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1885,Z1885⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6948 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,⟨Z1187,(R Z5141 u96 96),Z1187,Z1187⟩,⟨Z2131,(R (R Z5935 u44 44) u108 108),Z2131,Z2131⟩,⟨(R u127 Z3061 127),(R (R Z7348 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z478,(R Z4733 u76 76),Z478,Z478⟩,⟨Z1408,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1408,Z1408⟩,⟨Z2349,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2349,Z2349⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,Z4860,Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5545 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z6678 u44 44) u108 108) u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3452,(R (R Z7743 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3719,Z158,Z158⟩,⟨(R Z969 u81 81),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1999,(R Z5749 u96 96),Z1999,Z1999⟩,⟨Z2912,Z7018,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4079 u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5163 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2162 u44 44),(R Z6018 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3120 u108 108),Z7440,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4757 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1469,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1469,Z1469⟩,⟨Z2386,Z6448,Z2386,Z2386⟩,⟨(R u127 Z3263 127),(R (R Z7638 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z723,Z4883,Z723,Z723⟩,⟨(R Z1760 u102 102),(R Z5567 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2596 49),Z6742,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3524,(R (R Z7789 u44 44) u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z4927 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1811,(R (R Z5623 u38 38) u102 102),Z1811,Z1811⟩,⟨(R u49 Z2707 49),Z6825,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3793,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1052 86),(R (R Z5093 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u120 Z2062 120),(R (R Z5792 u38 38) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2986,Z7127,Z2986,Z2986⟩⟩,⟨⟨Z394,(R Z4428 u96 96),Z394,Z394⟩,⟨Z1343,(R (R Z5238 u38 38) u102 102),Z1343,Z1343⟩,⟨(R Z2212 u44 44),Z6130,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3182,(R Z7515 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R Z4816 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5495,Z1510,Z1510⟩,⟨Z2468,Z6526,Z2468,Z2468⟩,⟨Z3325,(R (R Z7680 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4971 u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1837,Z5692,Z1837,Z1837⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6873,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R (R u86 Z1126 86) u88 88),Z5117,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2108,(R (R Z5816 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u63 Z3023 63),(R Z7308 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4584,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R (R Z5278 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2327,Z6328,Z2327,Z2327⟩,⟨Z3221,(R Z7532 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z689,Z4847,Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5528 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z6608,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,Z7714,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z950,(R (R Z5004 u76 76) u96 96),Z950,Z950⟩,⟨Z1911,(R Z5728 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6957 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3996 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5147 u96 96),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2136,Z5972,Z2136,Z2136⟩,⟨Z3082,(R (R Z7378 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z484,(R Z4741 u76 76),Z484,Z484⟩,⟨Z1413,(R Z5427 u90 90),Z1413,Z1413⟩,⟨Z2355,(R Z6400 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z7563 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,Z4866,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z6686 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,Z7758,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z163,Z3737,Z163,Z163⟩,⟨Z978,(R (R (R Z5025 u38 38) u76 76) u102 102),Z978,Z978⟩,⟨Z2004,(R (R Z5755 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R Z7054 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,⟨Z1289,Z5171,Z1289,Z1289⟩,⟨Z2170,Z6042,Z2170,Z2170⟩,⟨Z3124,(R Z7490 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),Z4761,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,(R Z5462 u96 96),Z1478,Z1478⟩,⟨(R Z2395 u102 102),(R (R Z6473 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3268 63),Z7642,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4889,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,(R Z5577 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z6767,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3543,(R (R Z7803 u44 44) u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R Z4955 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,Z5649,Z1815,Z1815⟩,⟨(R u113 Z2732 113),Z6830,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3800,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u86 Z1059 86),Z5098,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u120 Z2075 120),(R (R Z5797 u38 38) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2994,Z7136,Z2994,Z2994⟩⟩,⟨⟨(R Z402 u88 88),(R Z4472 u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1366,Z5248,Z1366,Z1366⟩,⟨(R Z2236 u108 108),Z6162,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,(R (R Z7519 u88 88) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4820 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,Z5505,Z1519,Z1519⟩,⟨(R Z2477 u44 44),Z6536,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3333,Z7684,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3644,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z4978 u76 76) u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z1851,(R Z5710 u96 96),Z1851,Z1851⟩,⟨(R u120 (R u86 Z2783 86) 120),(R Z6882 u116 116),(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩⟩,⟨⟨(R Z269 u38 38),Z3866,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1153,(R (R Z5129 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2115,Z5845,Z2115,Z2115⟩,⟨(R u63 Z3036 63),(R Z7312 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4608 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,(R (R Z5283 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2338,Z6342,Z2338,Z2338⟩,⟨Z3226,(R Z7545 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z693,(R Z4851 u96 96),Z693,Z693⟩,⟨Z1623,(R (R Z5534 u90 90) u96 96),Z1623,Z1623⟩,⟨(R u113 Z2525 113),Z6624,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R (R Z7723 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R (R Z5008 u76 76) u96 96),Z960,Z960⟩,⟨(R Z1919 u102 102),(R Z5736 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2888 120),Z6981,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u15 Z314 15),Z4020,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1236,Z5153,Z1236,Z1236⟩,⟨Z2144,Z5988,Z2144,Z2144⟩,⟨(R Z3094 u44 44),(R (R Z7391 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4746 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5439,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,(R (R Z4870 u38 38) u102 102),Z715,Z715⟩,⟨(R Z1733 u38 38),(R (R (R Z5555 u38 38) u90 90) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2572 113),Z6712,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R (R Z7762 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z174,Z3759,Z174,Z174⟩,⟨Z990,(R Z5035 u76 76),Z990,Z990⟩,⟨Z2010,(R (R Z5760 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u113 Z2947 113),(R Z7084 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z365,(R Z4148 u96 96),Z365,Z365⟩,⟨Z1295,Z5181,Z1295,Z1295⟩,⟨Z2180,Z6060,Z2180,Z2180⟩,⟨(R u63 Z3138 63),(R Z7501 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4770 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z5471,Z1492,Z1492⟩,⟨(R Z2399 u102 102),(R Z6482 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7649 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4896,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,(R Z5602 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2635 113),(R Z6795 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7823 u44 44) u108 108),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,Z7839,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R Z4906 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,Z5611,Z1798,Z1798⟩,⟨(R Z2668 u56 56),(R Z6802 u88 88),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z186,Z3764,Z186,Z186⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5053 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2028,Z5778,Z2028,Z2028⟩,⟨(R u113 Z2958 113),(R Z7094 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,Z4364,Z377,Z377⟩,⟨Z1307,Z5212,Z1307,Z1307⟩,⟨(R Z2185 u108 108),(R (R Z6082 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7508 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4803,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,(R (R Z5479 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6498,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7662 u44 44) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R Z4962 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1822,(R Z5661 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6842,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1110 86),(R (R Z5104 u90 90) u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2089,(R (R Z5803 u38 38) u102 102),Z2089,Z2089⟩,⟨Z3008,Z7159,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z414 1),(R Z4532 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z5264 u96 96),Z1381,Z1381⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3200,(R Z7525 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4829 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5517 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2502 u108 108),(R Z6558 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3357,Z7693,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨Z936,(R Z4990 u76 76),Z936,Z936⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R (R Z5717 u38 38) u96 96) u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u63 Z2824 63),(R (R Z6927 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨(R Z1177 u88 88),(R Z5138 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z5862,Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z472,Z4644,Z472,Z472⟩,⟨Z1405,(R Z5419 u90 90),Z1405,Z1405⟩,⟨Z2345,(R Z6364 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3234 63),(R Z7553 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z703,(R Z4857 u96 96),Z703,Z703⟩,⟨Z1631,(R (R Z5541 u90 90) u96 96),Z1631,Z1631⟩,⟨(R u113 Z2531 113),Z6672,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3436,Z7729,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z146,Z3706,Z146,Z146⟩,⟨(R Z965 u81 81),(R Z5017 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1978,(R Z5743 u96 96),Z1978,Z1978⟩,⟨(R u120 (R Z2909 u88 88) 120),Z7000,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4064 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R (R Z5159 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2155,Z6008,Z2155,Z2155⟩,⟨Z3110,Z7423,Z3110,Z3110⟩⟩,⟨⟨Z512,(R Z4754 u90 90),Z512,Z512⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨Z2380,(R (R Z6432 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u127 Z3259 127),Z7633,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,Z4876,Z720,Z720⟩,⟨Z1752,(R Z5561 u90 90),Z1752,Z1752⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6727,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3506,(R (R Z7782 u44 44) u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R (R (R Z7847 u44 44) u108 108) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4917 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R (R Z5618 u38 38) u102 102),Z1808,Z1808⟩,⟨(R Z2672 u56 56),Z6820,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R Z192 u76 76),Z3771,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1046 u22 22),Z5090,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2037,Z5788,Z2037,Z2037⟩,⟨Z2978,(R (R Z7113 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z386,(R (R Z4380 u90 90) u96 96),Z386,Z386⟩,⟨(R Z1312 u18 18),(R (R (R Z5226 u38 38) u90 90) u102 102),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2209,Z6098,Z2209,Z2209⟩,⟨(R u127 Z3166 127),(R Z7512 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R Z4813 u90 90),Z618,Z618⟩,⟨Z1504,Z5490,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6514 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7677,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1830,(R (R Z5676 u38 38) u102 102),Z1830,Z1830⟩,⟨(R (R Z2774 u38 38) u56 56),Z6855,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5111 u90 90),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2104,(R (R Z5810 u38 38) u102 102),Z2104,Z2104⟩,⟨(R Z3016 u90 90),(R (R Z7166 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4552 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5273,Z1392,Z1392⟩,⟨Z2318,Z6312,Z2318,Z2318⟩,⟨Z3209,(R Z7529 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z676,Z4837,Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5522 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3376,(R (R Z7707 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,(R Z5001 u76 76),Z941,Z941⟩,⟨(R Z1892 u38 38),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6949 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3885,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1188,(R Z5142 u96 96),Z1188,Z1188⟩,⟨Z2133,Z5954,Z2133,Z2133⟩,⟨(R u127 Z3062 127),Z7349,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z480,(R (R Z4737 u76 76) u90 90),Z480,Z480⟩,⟨Z1410,(R Z5423 u90 90),Z1410,Z1410⟩,⟨Z2351,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z707,Z4861,Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5546 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2541,Z2541⟩,⟨Z3454,(R (R Z7749 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3721,Z159,Z159⟩,⟨Z970,(R (R (R Z5022 u38 38) u76 76) u102 102),Z970,Z970⟩,⟨Z2001,(R Z5752 u96 96),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z7026,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4080 u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5164 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2167,Z6022,Z2167,Z2167⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7448 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4758,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R Z5456 u96 96),Z1470,Z1470⟩,⟨Z2387,Z6450,Z2387,Z2387⟩,⟨Z3264,Z7639,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),Z4884,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1761 u102 102),(R Z5568 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2597 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,(R (R Z7790 u44 44) u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R (R Z4928 u38 38) u76 76) u102 102),Z758,Z758⟩,⟨Z1812,(R (R Z5624 u38 38) u102 102),Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R Z6826 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),Z5094,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u120 Z2064 120),(R (R Z5794 u38 38) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2989,Z7131,Z2989,Z2989⟩⟩,⟨⟨Z397,(R (R Z4436 u38 38) u102 102),Z397,Z397⟩,⟨Z1349,Z5243,Z1349,Z1349⟩,⟨(R Z2214 u44 44),Z6132,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3184,(R Z7516 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,Z5498,Z1512,Z1512⟩,⟨Z2469,Z6528,Z2469,Z2469⟩,⟨Z3326,(R (R Z7681 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3639,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4973 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1840 u44 44),Z5704,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6874 u44 44) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨Z1129,(R (R Z5118 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2110,Z5828,Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R Z7309 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4592 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,(R (R Z5279 u38 38) u102 102),Z1397,Z1397⟩,⟨Z2328,(R (R Z6330 u44 44) u108 108),Z2328,Z2328⟩,⟨Z3222,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z690,Z4848,Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5531 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2521 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3395,(R Z7715 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z951,(R (R Z5005 u76 76) u96 96),Z951,Z951⟩,⟨Z1912,(R Z5730 u96 96),Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6971,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z4004,Z300,Z300⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z5148 u38 38) u102 102),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2141,Z5978,Z2141,Z2141⟩,⟨Z3086,(R (R Z7388 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z492,(R (R (R Z4742 u38 38) u76 76) u102 102),Z492,Z492⟩,⟨Z1414,(R Z5430 u90 90),Z1414,Z1414⟩,⟨Z2358,Z6402,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,Z4867,Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z6688 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R (R Z7759 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z164,Z3741,Z164,Z164⟩,⟨Z979,(R (R (R Z5027 u38 38) u76 76) u102 102),Z979,Z979⟩,⟨Z2006,(R (R Z5756 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2940 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z356,Z4129,Z356,Z356⟩,⟨Z1291,Z5176,Z1291,Z1291⟩,⟨Z2171,(R Z6046 u88 88),Z2171,Z2171⟩,⟨(R u63 Z3125 63),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4764,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,(R Z5463 u96 96),Z1480,Z1480⟩,⟨(R Z2396 u102 102),(R (R Z6474 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3270 63),Z7643,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4890,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1771,(R Z5583 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2632 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3546,(R (R (R Z7809 u44 44) u108 108) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4956 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,(R Z5653 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6832,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1075 u81 81),Z5100,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u120 Z2076 120),(R (R Z5798 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2997,(R (R Z7140 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z403 u88 88),(R Z4516 u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1369,(R (R Z5249 u38 38) u102 102),Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6168,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,(R Z7520 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R Z4822 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1534 86),Z5508,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2478,Z6540,Z2478,Z2478⟩,⟨Z3341,(R Z7686 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4980 u76 76) u96 96),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1857,(R Z5711 u96 96),Z1857,Z1857⟩,⟨(R u120 Z2790 120),(R Z6887 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3868,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1154,Z5130,Z1154,Z1154⟩,⟨Z2116,Z5848,Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R Z7314 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4613 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R (R Z5284 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2339,Z6348,Z2339,Z2339⟩,⟨Z3227,(R (R (R Z7547 u44 44) u88 88) u108 108),Z3227,Z3227⟩⟩,⟨⟨Z694,(R Z4852 u96 96),Z694,Z694⟩,⟨Z1627,(R (R Z5535 u90 90) u96 96),Z1627,Z1627⟩,⟨(R u113 Z2526 113),Z6628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R (R (R Z7724 u44 44) u108 108) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,(R (R Z5010 u76 76) u96 96),Z961,Z961⟩,⟨(R Z1920 u102 102),(R Z5737 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2899 120),Z6985,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u15 Z320 15),Z4024,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1242,Z5155,Z1242,Z1242⟩,⟨Z2145,Z5990,Z2145,Z2145⟩,⟨(R Z3095 u44 44),(R Z7399 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4747 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5442,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2367,Z6412,Z2367,Z2367⟩,⟨(R u127 Z3255 127),(R (R Z7583 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R (R Z4871 u38 38) u102 102),Z716,Z716⟩,⟨(R Z1734 u38 38),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2573 113),Z6713,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,Z7765,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z177,Z3760,Z177,Z177⟩,⟨(R u82 Z998 82),(R Z5038 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2013,Z5770,Z2013,Z2013⟩,⟨(R u113 Z2952 113),(R Z7085 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z4152,Z366,Z366⟩,⟨Z1298,Z5182,Z1298,Z1298⟩,⟨Z2181,Z6062,Z2181,Z2181⟩,⟨(R u63 Z3140 63),(R Z7502 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z576,Z4774,Z576,Z576⟩,⟨Z1494,(R (R Z5473 u38 38) u102 102),Z1494,Z1494⟩,⟨(R Z2400 u102 102),Z6486,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7651,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4897,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,(R Z5604 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2636 113),(R Z6796 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R (R (R Z7824 u44 44) u108 108) u116 116),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31106 ok31106)
