import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s35895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 7748515297854340235284) (lf 57349)) (node (lf 57727649128487) (lf 954848888546983964) (lf 1044938474622943292) (lf 57727649128487)) (node (lf 100949364644900102929465358) (lf 9150666047623862812768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 1098993765584724050) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246859) (lf 3342697) (lf 1062940778772955174) (lf 10537246859)) (node (lf 12282388627) (lf 1080963973643681832) (lf 9003074072938827055186) (lf 12282388627)) (node (lf 121510330785941) (lf 1004396185324437524) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 7748434226463977652232) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 136352529055784) (lf 891816085010481200) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 8265096203806836424750) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 103358321360944) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 747674509326467084) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6936696433977169445004) (lf 837748699420753936) (lf 1044932977064804402) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 8855401031261475225664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 891820491177246788) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 1098955282677628940) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3375437) (lf 1098959680724140052) (lf 872488965)) (node (lf 15772016811) (lf 7084387479601361141788) (lf 909834882237677636) (lf 15772016811)) (node (lf 62127843434513) (lf 122604673957896) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107241) (lf 6272523563778688778248) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 3277173) (lf 8707664936990316838954) (lf 13892968591)) (node (lf 1548473) (lf 1135012667535654952) (lf 1548473) (lf 1548473)) (node (lf 5839052823) (lf 945837291984273428) (lf 5839052823) (lf 5839052823)) (node (lf 8121131065) (lf 846751502105542664) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159239) (lf 963877535123947578) (lf 1062958370958917680) (lf 12282159239)) (node (lf 16980091067) (lf 8265006136212335362102) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520916) (lf 129757338239024) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 909407) (lf 1062926485121531916) (lf 909407) (lf 909407))) (node (node (lf 1319055) (lf 8855220860888101011472) (lf 9002857885863061717048) (lf 1319055)) (node (lf 127556637982856) (lf 8855392031758801862734) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196226605860044900) (lf 1062957277017636932) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277077) (lf 9002758786880050085908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3178841) (lf 882796790993518630) (lf 11208417415)) (node (lf 15906349197) (lf 8265069172313467502620) (lf 8707908145663846449220) (lf 15906349197)) (node (lf 120410819158163) (lf 801717705861644300) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 8117233999950018412552) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 3359103) (lf 9002902914162754109482) (lf 720655664502898824)) (node (lf 101717107859607) (lf 1080981565829988392) (lf 101717107859607) (lf 101717107859607)) (node (lf 189124053827668) (lf 1004403883113906214) (lf 189124053827668) (lf 189124053827668)) (node (lf 8389615675) (lf 8707773004689676255240) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 1080977173353726030) (lf 1062970465587003440) (lf 6107144219)) (node (lf 516151) (lf 8043645209526441345082) (lf 516151) (lf 516151)) (node (lf 6510321745) (lf 1062947375842844722) (lf 6510321745) (lf 6510321745)) (node (lf 1827007) (lf 7748461250260765179916) (lf 1827007) (lf 1827007))) (node (node (lf 6509830173) (lf 8855301925681393827856) (lf 1044936275599687736) (lf 6509830173)) (node (lf 1053962173196812426) (lf 9298239990318203011150) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 1062958370959122502) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 81369229557780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597722763) (lf 3440993) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 62125695688745) (lf 9298239962830412316700) (lf 8560235117180634153034) (lf 62125695688745)) (node (lf 64327672045651) (lf 945860934504169484) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250566740) (lf 8560054936911655288840) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 97861903990832) (lf 14161207443)) (node (lf 12953526455) (lf 8855274920576303972398) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 105014769352746) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 6567707499954620760076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 1135030264486920288) (lf 9002857882564526833714) (lf 51131384569869)) (node (lf 1597507) (lf 9298239979323086733370) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1099000916973879352) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 8117450174931155845132) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 8265105194513416765456) (lf 8707746011679214305340) (lf 417827)) (node (lf 6241787917) (lf 9298276022413756923988) (lf 6241787917) (lf 6241787917)) (node (lf 139104396091627) (lf 115455096930384) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473719) (lf 7453313349478921994260) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 9002893894868871446548) (lf 548869)) (node (lf 31339370061833) (lf 1080949679992406044) (lf 8560235109484052758588) (lf 31339370061833)) (node (lf 131405532717199) (lf 105015977697340) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 1062972122370768988) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 3309933) (lf 9003074048749571244070) (lf 1140973575)) (node (lf 16308920467) (lf 963872580610506792) (lf 9003074085033454960744) (lf 16308920467)) (node (lf 134705007206597) (lf 1004403881905946644) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 9002812823478508863496) (lf 16712130743) (lf 16712130743))) (node (node (lf 1745045) (lf 954870335063883822) (lf 990895278289027120) (lf 1745045)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 122608700391472) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 7231889365801174908940) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414155484147122316) (lf 963849490866176016) (lf 8707809056576439468082) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 8855419045659984740416) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 909834883244310596) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 8560280119092047478796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 8560280123490093989908) (lf 4630618117)) (node (lf 102816082649227) (lf 9150422815860589019164) (lf 8707773037675025088580) (lf 102816082649227)) (node (lf 62128917192721) (lf 1044957718224109576) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124990184) (lf 7231754255613330292744) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 26939175837705) (lf 3424633) (lf 7231970447087142141994) (lf 26939175837705)) (node (lf 2007225) (lf 1008919572671741992) (lf 2007225) (lf 2007225)) (node (lf 1108007568553951430) (lf 1044916484390510612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 8707709954294892953608) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376969) (lf 954870336271843392) (lf 990902974870536240) (lf 12416376969)) (node (lf 1581245) (lf 7896134305132256542774) (lf 1581245) (lf 1581245)) (node (lf 1135028616763703452) (lf 1004403883919212594) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 7231925394598193938444) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 8855256889685120040976) (lf 8560172056890246201400) (lf 1269903)) (node (lf 1663051) (lf 8265105228598277226574) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028456) (lf 1098986069003329604) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391773) (lf 7231889370199221420052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188959098322862084) (lf 3293529) (lf 1044926379994775590) (lf 1188959098322862084)) (node (lf 61026184060971) (lf 8265096193911231774748) (lf 8707773038774536716358) (lf 61026184060971)) (node (lf 133605092909203) (lf 860290892316508172) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 6567788562548890320904) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662170760) (lf 3506559) (lf 1044928579018293290) (lf 87970662170760)) (node (lf 7010591510958326464662) (lf 1080983764853276712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104575551798932480008470554) (lf 1004410480183771174) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 1044909887320621064) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 1008922877850550356) (lf 1099008059235991600) (lf 12550643867)) (node (lf 1564855) (lf 9298023806540972556346) (lf 1564855) (lf 1564855)) (node (lf 123709958095008) (lf 882810542673657912) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067569) (lf 9002839847275296391180) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319069) (lf 7896134284241535614992) (lf 8707809059874974351416) (lf 1319069)) (node (lf 7315529803) (lf 8855401042256591503444) (lf 7315529803) (lf 7315529803)) (node (lf 16846250187) (lf 111057050402890) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 1062930883168043028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11476787339) (lf 3539297) (lf 7305757421183091310630) (lf 11476787339)) (node (lf 35737416572945) (lf 864786790262095912) (lf 8707854105766852788298) (lf 35737416572945)) (node (lf 6241820741) (lf 1004423672578670604) (lf 6241820741) (lf 6241820741)) (node (lf 139104664576213) (lf 846751500763267080) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 954870333855924252) (lf 1062947375842476080) (lf 1220629)) (node (lf 136902151184567) (lf 7822284274044454305838) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 882810541734133802) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 7453151215494289850380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663780156267462668) (lf 702640709391581200) (lf 8707746006181656166450) (lf 85837127663780156267462668)) (node (lf 680003) (lf 8043708263219759530048) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1004411581171810364) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 7453376395475658784780) (lf 17248952545) (lf 17248952545))) (node (node (lf 56628540153895) (lf 8265123208911926280208) (lf 7748524327043827548220) (lf 56628540153895)) (node (lf 7315431437) (lf 9298140915524447191126) (lf 7315431437) (lf 7315431437)) (node (lf 138554573168874) (lf 127550328922192) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359035) (lf 8707691946493453205524) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 8117477200926966628372) (lf 286739)) (node (lf 10920940896786848227336) (lf 7084333436405832597532) (lf 9003002003250161090620) (lf 10920940896786848227336)) (node (lf 1071978770998050958) (lf 860264503768612872) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722499121) (lf 1062977070374420584) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956875) (lf 3441009) (lf 909820588183650346) (lf 9731956875)) (node (lf 1515699) (lf 1135009369000722472) (lf 1515699) (lf 1515699)) (node (lf 1098999269653364932) (lf 882810540257738772) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 828737103596027912) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175943) (lf 1116999921649516590) (lf 909834881834975280) (lf 3691175943)) (node (lf 68723839311901) (lf 8855446057362144362542) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 14965932080) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872510601273245884) (lf 828739301008605196) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778273) (lf 1134986279256391696) (lf 9003001997752602951730) (lf 778273)) (node (lf 127008023109831) (lf 9150593972437638709312) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 122608700489796) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 9003074034455920082956) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 9003056024455457079316) (lf 4764803079)) (node (lf 1400973) (lf 7896071240443822080028) (lf 1044942872669454404) (lf 1400973)) (node (lf 102158438020456222141603906) (lf 666609717040283660) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 7748263089678137262088) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 3187075) (lf 8117414162626811232298) (lf 44533509398537)) (node (lf 16443220117) (lf 963886874261880872) (lf 16443220117) (lf 16443220117)) (node (lf 9076798001593970114710) (lf 1098959680724262932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 7748515291257270468616) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302433935496) (lf 1080971125838446656) (lf 115454224498736) (lf 828750302433935496)) (node (lf 16980123837) (lf 8043744286519220420662) (lf 16980123837) (lf 16980123837)) (node (lf 778331) (lf 1004410480989077554) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 8117369110137863028748) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 8855274904083629555728) (lf 8117459206319666413624) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 8265123242996786741326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081641) (lf 108858027147334) (lf 16712081641) (lf 16712081641)) (node (lf 3359007) (lf 8117333085738890510356) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188972292932182020) (lf 3440987) (lf 801731998506172454) (lf 1188972292932182020)) (node (lf 131403384971431) (lf 8043744272225569259548) (lf 8117513257211776352326) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 1004410478438940684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867109) (lf 8560036922513145774088) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812111379) (lf 878297594512916496) (lf 8707854088174666743850) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1117015860944044072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 1004418176765280294) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 9002956938666584981512) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 981902379597906006) (lf 9002839868166017318962) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 8855392020763685584954) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 1004413779926663224) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 7748479264659274694668) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319057) (lf 9150512881256066826256) (lf 9003056044246666379320) (lf 1319057)) (node (lf 5033730061) (lf 8855419056655101018196) (lf 5033730061) (lf 5033730061)) (node (lf 1941613) (lf 1004423676739420234) (lf 1941613) (lf 1941613)) (node (lf 3211569) (lf 7453286327881157722132) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13624500363) (lf 3260771) (lf 882796791798988838) (lf 13624500363)) (node (lf 11215908654132681310224) (lf 1008901980485435432) (lf 1062964968028782672) (lf 11215908654132681310224)) (node (lf 5704818709) (lf 1062926485121916940) (lf 5704818709) (lf 5704818709)) (node (lf 16980582645) (lf 1044909887320358920) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981046450943836164) (lf 107214061027368) (lf 909828284765110320) (lf 10182981046450943836164)) (node (lf 2039993) (lf 9150449847353957941294) (lf 2039993) (lf 2039993)) (node (lf 8389369947) (lf 122606955659306) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245757) (lf 8559955859918876213260) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572230797) (lf 7822122127965194256400) (lf 7748524321546269409330) (lf 121506572230797)) (node (lf 1728707) (lf 9298086860234290741312) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 945860937725395004) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 7748542315054057996300) (lf 3162371) (lf 3162371))) (node (node (lf 127005875364007) (lf 9150593946049359642640) (lf 9002902924058358759484) (lf 127005875364007)) (node (lf 12249124504285802479628) (lf 9150666042126304673878) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584210991) (lf 134148203995216) (lf 7584210991) (lf 7584210991)) (node (lf 3244349) (lf 846758099175309332) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 945837291111841812) (lf 1597575)) (node (lf 10994736874783047434250) (lf 7084369465202851627036) (lf 7453376426261984362564) (lf 10994736874783047434250)) (node (lf 7583965263) (lf 882780300131205128) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 1099008064269221996) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11745222795) (lf 3539313) (lf 1062942977795948586) (lf 11745222795)) (node (lf 16443220147) (lf 981890277923356712) (lf 16443220147) (lf 16443220147)) (node (lf 1098999269653250196) (lf 1004411578487455764) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147509) (lf 8707691939896383438856) (lf 8121147509) (lf 8121147509))) (node (node (lf 1499287) (lf 1008913531129298998) (lf 1044942872669356080) (lf 1499287)) (node (lf 12953559227) (lf 8855274924974350483510) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218709) (lf 122610311200816) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007727) (lf 76971183046668) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 7822203192758487072784) (lf 7231970454783723536440) (lf 778255)) (node (lf 15637995657) (lf 9298276011418640646208) (lf 15637995657) (lf 15637995657)) (node (lf 66528037642343) (lf 1004423676336767044) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 7231871355800711905300) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 8560054953404329705510) (lf 11208302727)) (node (lf 15906201741) (lf 9150449837458353291292) (lf 8707809066472044118084) (lf 15906201741)) (node (lf 120410953392339) (lf 860280996711710732) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 6789068426640514777096) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 8560172049193664806954) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 1117009263874179112) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967253) (lf 122606686961702) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 8707754990291166740488) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165808402568) (lf 1135014321366990912) (lf 134148203872304) (lf 101165808402568)) (node (lf 16980091037) (lf 9150593966940080570422) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 1004423675128807474) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 7231952416195958210572) (lf 2023647) (lf 2023647))) (node (node (lf 8191210140627507527822) (lf 7822284257551779889168) (lf 8560199078488010473528) (lf 8191210140627507527822)) (node (lf 129207314768011) (lf 8855446074954330406990) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 990900776048754758) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 846758097833033748) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187977) (lf 3244381) (lf 6936804525309719674918) (lf 1187977)) (node (lf 1071961176664227982) (lf 8265123215508996046876) (lf 990902974870585418) (lf 1071961176664227982)) (node (lf 6241820755) (lf 909804096918732812) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250681444) (lf 7231889363602151653384) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 828760191729549360) (lf 10134659219)) (node (lf 66524279136297) (lf 1135043453861691432) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 1062954526560845862) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 9003056017858387312648) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537319477269) (lf 1135024766928781398) (lf 7748479285549995622450) (lf 33537319477269)) (node (lf 1153027620231151800) (lf 8265105217603160948794) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 1044940129259290680) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 7305793435686459179020) (lf 8657838145) (lf 8657838145))) (node (node (lf 15100813457) (lf 8855391997673941401616) (lf 882808886426894396) (lf 15100813457)) (node (lf 6241787973) (lf 9150593983432754987092) (lf 6241787973) (lf 6241787973)) (node (lf 7584194661) (lf 1062960569982378058) (lf 7584194661) (lf 7584194661)) (node (lf 3277107) (lf 8707664924895688933396) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1140957189) (lf 3211625) (lf 909818389563260966) (lf 1140957189)) (node (lf 11289920815357227327522) (lf 837769590141796392) (lf 1062977062656868432) (lf 11289920815357227327522)) (node (lf 64327672045589) (lf 1099000914021089292) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 7231925392399170682888) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678521843716) (lf 116561319460904) (lf 1044936275599491120) (lf 1243039678521843716)) (node (lf 32439015923739) (lf 8265069182209072152622) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 1062972119015325738) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 6789149493632830849036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 9150287701274697891856) (lf 8707773027779420438578) (lf 121506840682637)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1062954528037240892) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 945832893065330700) (lf 3293443) (lf 3293443))) (node (node (lf 126456052375686) (lf 783712100156768284) (lf 8707773033276978577468) (lf 126456052375686)) (node (lf 61028197556295) (lf 9150593986731289870426) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 1044950569250971730) (lf 16175194343) (lf 16175194343)) (node (lf 3375425) (lf 8707709960891962720276) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 8117450179329202356244) (lf 90117)) (node (lf 31338833174537) (lf 963856087935942684) (lf 1062952873400860732) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 9298240000213807661152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1099000918718709842) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 3178861) (lf 1098969576328790054) (lf 10537279629)) (node (lf 16308953267) (lf 1116992771199516712) (lf 8707908158857985982556) (lf 16308953267)) (node (lf 134704470319301) (lf 105013292957716) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 8117369107938839773192) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408787) (lf 138546786926627) (lf 909830483788398640) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 8855392014166615818286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369941) (lf 105015977410608) (lf 8389369941) (lf 8389369941)) (node (lf 139104664395965) (lf 8560036924712169029644) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117288054694580748428) (lf 864770297587630096) (lf 1062947375842721842) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 9150548936441364922432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 891820484734795844) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 8560235083095773691916) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 8117513229723985657876) (lf 1409359877)) (node (lf 12550758539) (lf 7822257242551085383708) (lf 7748542345840383574084) (lf 12550758539)) (node (lf 7584096337) (lf 945830694914506760) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347177) (lf 6567671468958578475016) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 9002812842170206535722) (lf 7600842263877932630150)) (node (lf 12685090965) (lf 954876376337989672) (lf 12685090965) (lf 12685090965)) (node (lf 135804116164807) (lf 1004418175557320724) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 7748479262460251439112) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 1098987168514752560) (lf 14429642887)) (node (lf 12685107357) (lf 8855301946572114755638) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197329564) (lf 134153237332016) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 1098955282677366796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564833) (lf 9150368766067990708240) (lf 882806687403638840) (lf 1564833)) (node (lf 127556637982856) (lf 9150539936938691559502) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282160193960349040680) (lf 1062957271447494724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293461) (lf 765693303735009300) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 909818389160394790) (lf 13356032135)) (node (lf 129754989936780) (lf 9150512887853136592924) (lf 9003056050843736145988) (lf 129754989936780)) (node (lf 133604958691475) (lf 1004400582834143244) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880243) (lf 8707529810309797806088) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 3383707) (lf 909820588586516522) (lf 720655664502898824)) (node (lf 135802102669479) (lf 1117010363385823272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 860290894061338662) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9002920909869565952008) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 1098999263142838320) (lf 6107389979)) (node (lf 516143) (lf 8265006138411358617658) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 1062972119552196658) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 8117396131735627300876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 9150449830861283524624) (lf 1062950674377605176) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 9298276019115222040654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1062972120894373958) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 945837291111579668) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10403029131) (lf 3473761) (lf 8707691956389057855526) (lf 10403029131)) (node (lf 35737416622097) (lf 9298275991627431346204) (lf 8707809069770579001418) (lf 35737416622097)) (node (lf 64327135158341) (lf 945832893937762316) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 8707628889501600137224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 107212853018652) (lf 945853783786012720) (lf 14161240211)) (node (lf 1515703) (lf 9150422825756193669166) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 860285396771553322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 6789068428839538032652) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127537679366701088780) (lf 1117024662070427760) (lf 7305793456577180106802) (lf 85837127537679366701088780)) (node (lf 565315) (lf 9298276008120105762874) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 882810542942093372) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 8560172032700990390284) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368103) (lf 8855401004873196158992) (lf 9002893916859104002108) (lf 1368103)) (node (lf 7315529741) (lf 8265123247394833252438) (lf 7315529741) (lf 7315529741)) (node (lf 16175177963) (lf 122609640030288) (lf 16175177963) (lf 16175177963)) (node (lf 3522871) (lf 828743700665794580) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 8707754996888236507156) (lf 90119)) (node (lf 57728186064937) (lf 1116978477548240924) (lf 8707809062073997606972) (lf 57728186064937)) (node (lf 131405532684431) (lf 107764958093380) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1098999263142862940) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3285391) (lf 828755793683021866) (lf 3154255887)) (node (lf 133602945163411) (lf 981886979388424232) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330671253) (lf 860290892853379092) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 6936804508817045258248) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295474325) (lf 963877534318641198) (lf 1044938474622779440) (lf 14295474325)) (node (lf 35738222026781) (lf 8855401021365870575662) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983196) (lf 122608834625584) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445872513900345000124) (lf 765688907835981836) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615890572) (lf 1008885487810969616) (lf 9002956961756329164850) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 9150566950839874437184) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 1004413780731969604) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 8707854071681992327180) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 8707854076080038838292) (lf 4630683653)) (node (lf 129205167055019) (lf 9297996768450533867548) (lf 9002920942854914785348) (lf 129205167055019)) (node (lf 12396716473473078771728) (lf 1062924286098661384) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541484) (lf 7305541231908302716936) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361882121) (lf 3449251) (lf 7305757423382114566186) (lf 44531361882121)) (node (lf 16443187349) (lf 1080977167783411752) (lf 16443187349) (lf 16443187349)) (node (lf 999917328870719638) (lf 1044957719029415956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 9002857859474782650376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805747849) (lf 963877535526600768) (lf 1044946171204288560) (lf 10805747849)) (node (lf 12953559197) (lf 9298086854736732602422) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232471708) (lf 860290894866645042) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105567) (lf 7305712370893166362636) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 9150404794865009737744) (lf 8707746009480191049784) (lf 1564827)) (node (lf 6107553867) (lf 8855401038958056620110) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 1099000917779185732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473693) (lf 7453250299084138692628) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061023700435124228) (lf 3342681) (lf 1098969576328527910) (lf 9740061023700435124228)) (node (lf 91277957943850287122169870) (lf 8855392004271011168284) (lf 1044943972181082182) (lf 91277957943850287122169870)) (node (lf 133605361344659) (lf 1004406080392364044) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662154376) (lf 3539327) (lf 1062942977796210730) (lf 87970662154376)) (node (lf 9076653869361651925158) (lf 1117012562409111592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 1004411579695415334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1062924286098538504) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 1080980471888609364) (lf 7231952437086679138354) (lf 14698127515)) (node (lf 1564847) (lf 8265069188806141919290) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 882806688410271800) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 7231970430594467725324) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813393) (lf 8043708236831480463376) (lf 9002956965054864048184) (lf 10805813393)) (node (lf 5436432397) (lf 9150548947436481200212) (lf 5436432397) (lf 5436432397)) (node (lf 16846250155) (lf 122609103142986) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 1098959680723877908) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624270987) (lf 3162467) (lf 846767994779959334) (lf 13624270987)) (node (lf 62126769446953) (lf 927837185984806952) (lf 9003056054142271029322) (lf 62126769446953)) (node (lf 7852499029) (lf 1044912086343999500) (lf 7852499029) (lf 7852499029)) (node (lf 16980549875) (lf 882780298319101960) (lf 16980549875) (lf 16980549875))) (node (node (lf 46731190509587) (lf 963877533110681628) (lf 1098976173398310960) (lf 46731190509587)) (node (lf 16711622839) (lf 7896071250339426730030) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 882798991828877354) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 666609716033650700) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 6420169578360718196752) (lf 9002893911361545863218) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 8265069192104676802624) (lf 1614019) (lf 1614019)) (node (lf 133056612319426) (lf 1004413780195098684) (lf 133056612319426) (lf 133056612319426)) (node (lf 17248952513) (lf 8707754992490189996044) (lf 17248952513) (lf 17248952513))) (node (node (lf 88859811084653856798556166) (lf 8855419019271705673744) (lf 8117459208518689669180) (lf 88859811084653856798556166)) (node (lf 7315628045) (lf 8855446079352376918102) (lf 7315628045) (lf 7315628045)) (node (lf 1957999) (lf 127558314950736) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 7231970434992514236436) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8560199058696801173524) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7822203199355556839452) (lf 8707908141265799938108) (lf 1400875)) (node (lf 1071978770998018190) (lf 666607518017028104) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129454063665) (lf 1099005865245966440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 3457393) (lf 93463857463338) (lf 9731956871)) (node (lf 16443187379) (lf 927847081589604392) (lf 16443187379) (lf 16443187379)) (node (lf 990909030104334484) (lf 882786897200971796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 7748461248061741924360) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 878307492667850806) (lf 107757508788272) (lf 5838921751)) (node (lf 1423205656265465914) (lf 9150666020136072118318) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103053766869) (lf 115461539381296) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 846753699786522636) (lf 1056891) (lf 1056891))) (node (node (lf 221199) (lf 6862972500923845558288) (lf 8707908135768241799218) (lf 221199)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 945863680263340100) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 747678905225494548) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 9003074038853966594068) (lf 4765048839)) (node (lf 1941675) (lf 8043645193033766928412) (lf 1062957271447371844) (lf 1941675)) (node (lf 102157552558725185994768402) (lf 1004384090159480844) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 8117197971152999383048) (lf 7852679251) (lf 7852679251))) (node (node (lf 82208726765350394861289480) (lf 3219847) (lf 8560136020396645777450) (lf 82208726765350394861289480)) (node (lf 2007189) (lf 981901273039798312) (lf 2007189) (lf 2007189)) (node (lf 6510272597) (lf 1099000914557960212) (lf 6510272597) (lf 6510272597)) (node (lf 9445854497302812360888) (lf 8117450172732132589576) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87970997764232) (lf 1116998268757737507) (lf 120952453726256) (lf 87970997764232)) (node (lf 139101174472861) (lf 8265105215404137693238) (lf 139101174472861) (lf 139101174472861)) (node (lf 778327) (lf 891810589130145842) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 8560090967907697573900) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 9150422809263519252496) (lf 8560181064089500958776) (lf 1826967)) (node (lf 129207314800843) (lf 8855419053356566134862) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880550) (lf 122608834707526) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408159) (lf 8707628896098669903892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9731907719) (lf 3473755) (lf 8560090982201348735014) (lf 9731907719)) (node (lf 855780147877691534) (lf 8265105201110486532124) (lf 8707854103567829532742) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 891789698409218060) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 9002758780282980319240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 8707908131370195288106) (lf 3422724115)) (node (lf 1515577) (lf 1135030259721961512) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 1004423674323501094) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 8707854069482969071624) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 1008923977362178134) (lf 7231970451485188653106) (lf 14698111115)) (node (lf 96718788228421268288176160) (lf 9150539925943575281722) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942181) (lf 105015709139000) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 8117414146134136815628) (lf 8658034753) (lf 8658034753))) (node (node (lf 1581217) (lf 9298086833846011674640) (lf 9003074058645175894072) (lf 1581217)) (node (lf 7315628107) (lf 9150566961834990714964) (lf 7315628107) (lf 7315628107)) (node (lf 68727060930667) (lf 1044946171204460618) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244337) (lf 801722102901522452) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7453250302387237781643) (lf 3309923) (lf 8560172046994641551398) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 1080959575597105192) (lf 1044956066809086032) (lf 11216124826914795094032)) (node (lf 7852433429) (lf 1062972117002059788) (lf 7852433429) (lf 7852433429)) (node (lf 16712114389) (lf 1062924286098276360) (lf 16712114389) (lf 16712114389))) (node (node (lf 1243039678521843730) (lf 105557411561507) (lf 101160438923312) (lf 1243039678521843730)) (node (lf 16711688377) (lf 9298023799943902789678) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 945860936517435434) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180253) (lf 8707529812508821061644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223348365) (lf 7895909104260166680592) (lf 8117459203021131530290) (lf 88521223348365)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 990895278490615868) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 8117477196528920117260) (lf 3187075) (lf 3187075))) (node (node (lf 100067236438150) (lf 9298167898639304491024) (lf 909830484191166524) (lf 100067236438150)) (node (lf 12249124504285802430476) (lf 9298239994716249522262) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7449960527) (lf 134155384815696) (lf 7449960527) (lf 7449960527)) (node (lf 3277117) (lf 7748479269057321205780) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 990873288056635412) (lf 1204363)) (node (lf 10994736881380117200906) (lf 7822239228152575868956) (lf 891820483728162884) (lf 10994736881380117200906)) (node (lf 5436465169) (lf 909801897895477256) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 1099008059235991647) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892706443) (lf 3178869) (lf 1098971775351783466) (lf 13892706443)) (node (lf 1466517) (lf 1008911876090232872) (lf 1466517) (lf 1466517)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 8658034805) (lf 9002839845076273135624) (lf 8658034805) (lf 8658034805))) (node (node (lf 1761431) (lf 1116999922186387510) (lf 1062957271447273520) (lf 1761431)) (node (lf 12953559227) (lf 9150422830154240180278) (lf 12953559227) (lf 12953559227)) (node (lf 123709890928797) (lf 127556167467056) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007711) (lf 945832893065068556) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 7895990169053459496976) (lf 846777890384609336) (lf 86441664369572614215221262)) (node (lf 15637979273) (lf 7896161339924160348238) (lf 15637979273) (lf 15637979273)) (node (lf 66528037642341) (lf 1044942878508122180) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 747678907372978196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 801731996492890150) (lf 13355786375)) (node (lf 1548429) (lf 9298023790048298139676) (lf 9002956971651933814852) (lf 1548429)) (node (lf 133605092925651) (lf 105012756086796) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 6936642379230459625480) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 8707746001783609655338) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855638) (lf 1135023662652096552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956272724) (lf 860285396503117862) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410180968632) (lf 9002902895471056437256) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101165808386184) (lf 954876383787122766) (lf 990907372917112880) (lf 101165808386184)) (node (lf 16980091037) (lf 9298239977124063477814) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 1044957721042681906) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 7305739392490930634764) (lf 2023615) (lf 2023615))) (node (node (lf 1318945) (lf 7896071233846752313360) (lf 8707773031077955321912) (lf 1318945)) (node (lf 1053962173398212802) (lf 9150593980134220103758) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 1004423676470984774) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 882786895388868628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138699) (lf 3318163) (lf 7231952430489609371686) (lf 1138699)) (node (lf 8781505959233624260750) (lf 9298140883638609985564) (lf 1044946171204337738) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 1004413776973873164) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250681428) (lf 7305676339897124077576) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403094675) (lf 1008913528579162128) (lf 846774590507466800) (lf 10403094675)) (node (lf 66524816023593) (lf 6863008546213539004462) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1062972118746890278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 9003074032256896827400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537050976269) (lf 1008926176385433690) (lf 8117414167024857743410) (lf 33537050976269)) (node (lf 9445602264933595545760) (lf 9150548933142830039098) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942115) (lf 1062954527768805432) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 7453367388276404027404) (lf 17249050873) (lf 17249050873))) (node (node (lf 15101075617) (lf 9150539902853831098384) (lf 7748515319844572790844) (lf 15101075617)) (node (lf 7315529797) (lf 9298167936022699835476) (lf 7315529797) (lf 7315529797)) (node (lf 8389533805) (lf 1062972121162809418) (lf 8389533805) (lf 8389533805)) (node (lf 3309875) (lf 9002812830075578630164) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1946296333) (lf 3228009) (lf 8560199068592405823526) (lf 1946296333)) (node (lf 11289920813158002606098) (lf 864791188308672552) (lf 1099005860212703312) (lf 11289920813158002606098)) (node (lf 64327135043605) (lf 860278798225293332) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 7305712368694143107080) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 117660831105064) (lf 1062950674377408560) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 9298086850338686091310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 1098983323848310826) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 6936723446222775697420) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 9297861653864642740240) (lf 9002920932959310135346) (lf 121506572181645)) (node (lf 56630687948871) (lf 9298113881832055013440) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 1062972120223285308) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 990868890010124300) (lf 3326211) (lf 3326211))) (node (node (lf 1035927981531652230) (lf 819740897712603164) (lf 9002920938456868274236) (lf 1035927981531652230)) (node (lf 43435743043599) (lf 9298167939321234718810) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 1044957723190165586) (lf 16175194319) (lf 16175194319)) (node (lf 3408193) (lf 9002857866071852417044) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8560172037099036901396) (lf 155653)) (node (lf 57728185999399) (lf 981870486713860124) (lf 1098981670956695612) (lf 57728185999399)) (node (lf 131405532717255) (lf 9298276029010826690656) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 1044957723861254236) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771571798154) (lf 3244397) (lf 8707908129171172032550) (lf 85771571798154)) (node (lf 12550824083) (lf 1135007169977434152) (lf 9003056064037875679324) (lf 12550824083)) (node (lf 117112149942421) (lf 1004400583371014164) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 8560090965708674318344) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286293) (lf 138546787147816) (lf 103359462211632) (lf 1286293)) (node (lf 9224227824150619963546) (lf 9150539919346505515054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 107764957872176) (lf 6241820701) (lf 6241820701)) (node (lf 139104127525053) (lf 8707610877302113878028) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939732) (lf 927820693310341136) (lf 1098976173398556722) (lf 8117414157133615939732)) (node (lf 12027736550504384708614) (lf 9298122889031309770816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1004411581708681284) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 8707809035685718540300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 8707809040083765051412) (lf 4630585349)) (node (lf 15772115115) (lf 8264979100320919928860) (lf 8117477227315245695044) (lf 15772115115)) (node (lf 6510223377) (lf 990866691188293640) (lf 6510223377) (lf 6510223377)) (node (lf 1153054011731837160) (lf 6789032397843495747592) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 3342709) (lf 7231952432688632627242) (lf 1187857)) (node (lf 16443220153) (lf 963883575726948392) (lf 16443220153) (lf 16443220153)) (node (lf 118211661586583) (lf 990873288258060308) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 8117414143935113560072) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 111056043720752) (lf 14429905047)) (node (lf 16980091067) (lf 9150449851752004452406) (lf 16980091067) (lf 16980091067)) (node (lf 9298167940976811344028) (lf 134148203995184) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105595) (lf 6789203536828359393292) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 9297942718657935556624) (lf 7748515317645549535288) (lf 1826977)) (node (lf 15570878600) (lf 9298113889528636407886) (lf 15570878600) (lf 15570878600)) (node (lf 13282196222757368004648) (lf 1062972120760156228) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326229) (lf 6567806583544469602324) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3227993) (lf 91264834207782) (lf 1122313)) (node (lf 1433647) (lf 9298086840443081441308) (lf 9003074065242245660740) (lf 1433647)) (node (lf 133605361377491) (lf 860288693293219852) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 9002677715489687502856) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724123619464) (lf 3408255) (lf 8707773023381373927466) (lf 79724123619464)) (node (lf 100617327796375) (lf 1135024762163740712) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 846767995786592294) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 945830694042075144) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 963886881576763476) (lf 1062977062656868400) (lf 10537361555)) (node (lf 1581247) (lf 8855301948771138011194) (lf 1581247) (lf 1581247)) (node (lf 141302345474209) (lf 1098983324385181746) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 8560117989505461846028) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 9298023783451228373008) (lf 1098979471933440056) (lf 6509830161)) (node (lf 5436432453) (lf 8043744303011894837332) (lf 5436432453) (lf 5436432453)) (node (lf 16040943819) (lf 1098987168514957382) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 990873288056373268) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11476770955) (lf 3490145) (lf 9002839861568947552294) (lf 11476770955)) (node (lf 62126769446959) (lf 819750793317302312) (lf 9002956974950468698186) (lf 62126769446959)) (node (lf 46734814781461) (lf 1004418175020449804) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 9002776794681489833992) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 878304192388087836) (lf 990889780730806320) (lf 14161436819)) (node (lf 16711622839) (lf 9297996778346138517550) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 860288695306485802) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 6936642381429482881036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 1135039060579942512) (lf 882803388868755506) (lf 85837127663781805736280084)) (node (lf 581699) (lf 7822347334334842257472) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 882808887433527356) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 8707745985290935238668) (lf 17249018081) (lf 17249018081))) (node (node (lf 30239724216359) (lf 9150548910053085855760) (lf 7453376421863937851452) (lf 30239724216359)) (node (lf 7315628101) (lf 8855419057754612645974) (lf 7315628101) (lf 7315628101)) (node (lf 16980484331) (lf 120952655151184) (lf 16980484331) (lf 16980484331)) (node (lf 3309881) (lf 8117396136133673811988) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 909808493958610964) (lf 155655)) (node (lf 57727649128457) (lf 1134992876326158364) (lf 8560280145480326545468) (lf 57727649128457)) (node (lf 1071978770998051014) (lf 120959097626716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 1099000919389798492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 3375473) (lf 846770192460939306) (lf 5301739535)) (node (lf 133603213598867) (lf 1080966172666970152) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 846758100181942292) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 7231952413996934955016) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1062952873400696880) (lf 1237015)) (node (lf 68723839311931) (lf 8265123225404600696878) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890978005) (lf 122609103093808) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513899808129212) (lf 8560054939110678544396) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270363) (lf 1080943082922639376) (lf 8560280139982768406578) (lf 270363)) (node (lf 15503909063) (lf 9298140903429819285568) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 107764957970500) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 8707908114877520871436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3457359) (lf 9003001981259928535060) (lf 1105927)) (node (lf 1053944579064422538) (lf 7600923335263932383260) (lf 945863679390908484) (lf 1053944579064422538)) (node (lf 1728595) (lf 1098953083654496264) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 7453115184498247565320) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44533509398541) (lf 3506553) (lf 846770193803214890) (lf 44533509398541)) (node (lf 1548437) (lf 1117005965339246632) (lf 1548437) (lf 1548437)) (node (lf 1108007568553951382) (lf 1062930883168428052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 7453367386077380771848) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416360585) (lf 981891934036115520) (lf 1062960569982206000) (lf 12416360585)) (node (lf 16980123837) (lf 8855392018564662329398) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 882810542271004722) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 801717704855011340) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 7084387473004291375120) (lf 9002893914660080746552) (lf 1826971)) (node (lf 7181295691) (lf 9150548944137946316878) (lf 7181295691) (lf 7181295691)) (node (lf 16175145191) (lf 909835982755938374) (lf 16175145191) (lf 16175145191)) (node (lf 3490077) (lf 765693305882492948) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188972292462395396) (lf 3359067) (lf 6936777503711955402790) (lf 1188972292462395396)) (node (lf 91277957943850287122137102) (lf 9150539909450900865052) (lf 1062958370958999622) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 882810539720867852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 6936723444023752441864) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 107215269134371) (lf 1098971775352045610) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1135026961187029032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 91265841102886) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1098953083654373384) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1117009268907638868) (lf 828760193340211250) (lf 12550627475)) (node (lf 1581121) (lf 9298086856935755857978) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 1004410481391730744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 7305757406889440149516) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329821) (lf 8265069165716397735952) (lf 8707854095871248138296) (lf 12953329821)) (node (lf 6241738821) (lf 9298122900026426048596) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 1004418179181199434) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 6936777493816350752788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476885643) (lf 3195235) (lf 8560136018197622521894) (lf 11476885643)) (node (lf 62125695639569) (lf 954858784151683112) (lf 990907372917112912) (lf 62125695639569)) (node (lf 6241820693) (lf 1044957718492545036) (lf 6241820693) (lf 6241820693)) (node (lf 16443662549) (lf 74772159791112) (lf 16443662549) (lf 16443662549))) (node (node (lf 46731190509573) (lf 1008913529384468508) (lf 846777889042399280) (lf 46731190509573)) (node (lf 1581241) (lf 8265006131814288850990) (lf 1581241) (lf 1581241)) (node (lf 53332555816989) (lf 1004410480452206634) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 7748299120674179547148) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86322065875085) (lf 6862891436130552741904) (lf 7453376416366379712562) (lf 86322065875085)) (node (lf 1630403) (lf 8855365002464456196160) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 105015977574460) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 9002902897670079692812) (lf 17248821441) (lf 17248821441))) (node (node (lf 88859811120682653817520134) (lf 9298140877041540218896) (lf 8560181066288524214332) (lf 88859811120682653817520134)) (node (lf 12249124504285802479684) (lf 9150593984532266614870) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584211051) (lf 129749620613200) (lf 7584211051) (lf 7584211051)) (node (lf 3522875) (lf 7305757411287486660628) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 8707773011286746021908) (lf 1138823)) (node (lf 10994520702000933650442) (lf 8855220867485170778140) (lf 9003056046445689634876) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 105012487651336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 1099005860212703327) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 3482023) (lf 990885382684278826) (lf 11745239183)) (node (lf 1548467) (lf 954868679756480552) (lf 1548467) (lf 1548467)) (node (lf 1098999269653364884) (lf 1004410478975811604) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150697582724241866934) (lf 8117396129536604045320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237139) (lf 954870335600754742) (lf 945863679390810160) (lf 1237139)) (node (lf 1423205656064114716) (lf 9298239972726016966702) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 121510733455517) (lf 115455096930352) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 882782497342357516) (lf 1056879) (lf 1056879))) (node (node (lf 778267) (lf 7084333429808762830864) (lf 9003056040948131495986) (lf 778267)) (node (lf 15637995717) (lf 9150666030031676768320) (lf 15637995717) (lf 15637995717)) (node (lf 9076870068535266164902) (lf 1004418178778546244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 6789149498030877360148) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 765703199339659302) (lf 9597689991)) (node (lf 12684976269) (lf 8265006121918684200988) (lf 1098986069003206724) (lf 12684976269)) (node (lf 102158438002440724053245970) (lf 860278797688422412) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 8707493781512778776584) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907356971112272592904) (lf 3375485) (lf 7453367404769078444074) (lf 82209907356971112272592904)) (node (lf 1098981675520901268) (lf 1008922871206674472) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8120885333) (lf 860280998456541222) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284664) (lf 8707745983091911983112) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165808402580) (lf 1116998268757762112) (lf 127550328799280) (lf 101165808402580)) (node (lf 1548445) (lf 9150548930943806783542) (lf 1548445) (lf 1548445)) (node (lf 778319) (lf 1004411580500721714) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 8707664920497642422284) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 9297996761853464100880) (lf 8707755016679445807160) (lf 1564815)) (node (lf 120410416439435) (lf 9150566958536455831630) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 945864779774967878) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 801722100888240148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9731907719) (lf 3490139) (lf 8707664934791293583398) (lf 9731907719)) (node (lf 1071961176664260774) (lf 8855401011470265925660) (lf 9003074066341757288518) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 1004411577950584844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329300565) (lf 765686706665242632) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5570207763) (lf 878307490117713936) (lf 9003056036550084984874) (lf 5570207763)) (node (lf 35737953558569) (lf 1117024657037197352) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733373595) (lf 1044926379995160614) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 9003001974662858768392) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 1080981571400237142) (lf 7305757427780161077298) (lf 14698373275)) (node (lf 96718788228421268019740704) (lf 9298113878533520130106) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 876647) (lf 101161445752888) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 8560136003903971360780) (lf 8657969249) (lf 8657969249))) (node (node (lf 1843361) (lf 7896161305839299887120) (lf 7305793462074738245692) (lf 1843361)) (node (lf 6241738765) (lf 9298140914424935563348) (lf 6241738765) (lf 6241738765)) (node (lf 7584194667) (lf 1044957722653294666) (lf 7584194667) (lf 7584194667)) (node (lf 3162419) (lf 7748434233061047418900) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1155085) (lf 3342691) (lf 8707745999584586399782) (lf 1155085)) (node (lf 1466419) (lf 1116988373152940072) (lf 1062970465587003472) (lf 1466419)) (node (lf 64327672045637) (lf 1098983321835044876) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 1098953083654111240) (lf 16980549845) (lf 16980549845))) (node (node (lf 1243039678052057092) (lf 105557613084712) (lf 945857082320945200) (lf 1243039678052057092)) (node (lf 1531963) (lf 7822347324439237607470) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1004423674591936554) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 9002677717688710758412) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682645) (lf 8264843985735028801552) (lf 8707755013380910923826) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 8265096213702441074752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1004423675799896124) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 8560199054298754662412) (lf 3219847) (lf 3219847))) (node (node (lf 126456052433063) (lf 9150666003643397701648) (lf 7748542341442337062972) (lf 126456052433063)) (node (lf 1695823) (lf 9298276023513268551766) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 990907373118521426) (lf 7449731119) (lf 7449731119)) (node (lf 3309885) (lf 8117414150532183326740) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1044916484390387732) (lf 1597579)) (node (lf 12550791339) (lf 8855256896282189807644) (lf 8707755023276515573828) (lf 12550791339)) (node (lf 62128917192783) (lf 1004413776705437704) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991730552880) (lf 1099008066416705644) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11745222791) (lf 3195253) (lf 6936777505910978658346) (lf 11745222791)) (node (lf 2007219) (lf 1080969471201902632) (lf 2007219) (lf 2007219)) (node (lf 5839151175) (lf 81370236452884) (lf 5839151175) (lf 5839151175)) (node (lf 8121131113) (lf 7231970428395444469768) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159251) (lf 878307492936286266) (lf 1098986069003108400) (lf 12282159251)) (node (lf 1548475) (lf 7822284278442500816950) (lf 1548475) (lf 1548475)) (node (lf 139103322218653) (lf 129755190755376) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 990868890009862156) (lf 974959) (lf 974959))) (node (node (lf 1319067) (lf 8043564121643404345360) (lf 8560136028093227171896) (lf 1319067)) (node (lf 15570878660) (lf 8043735292514105196622) (lf 15570878660) (lf 15570878660)) (node (lf 66527500738601) (lf 1044942872669577284) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195157) (lf 8560036929110215540756) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 828753594659766310) (lf 11208351879)) (node (lf 1941693) (lf 7896134290838605381660) (lf 8707854102468317904964) (lf 1941693)) (node (lf 118211795902611) (lf 122604942131212) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 7231790284410349322248) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 3506557) (lf 9002893906963499352106) (lf 82209907429036952849055752)) (node (lf 93696104730989123407757334) (lf 981902372551442472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189122443133012) (lf 1004400584578973734) (lf 189122443133012) (lf 189122443133012)) (node (lf 2056315) (lf 7748542312855034740744) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 963883583041880142) (lf 1044950569250865200) (lf 1269787)) (node (lf 532543) (lf 7600923351756606799930) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 1062947375842582578) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 7453313345080875483148) (lf 1958111) (lf 1958111))) (node (node (lf 2214830097) (lf 8043645186436697161744) (lf 945857082321141816) (lf 2214830097)) (node (lf 981897982089117834) (lf 9298167932724164952142) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 1044943972181205062) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 891794094777827348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2885787659) (lf 3375457) (lf 828753596270444582) (lf 2885787659)) (node (lf 35737416622121) (lf 9150593952646429409308) (lf 1062960569982255178) (lf 35737416622121)) (node (lf 7852433491) (lf 76972189941772) (lf 7852433491) (lf 7852433491)) (node (lf 13724918087124272316500) (lf 7748398197666958622728) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 882803388063301680) (lf 12013707411)) (node (lf 1405189058732695606) (lf 7822239238048180518958) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8191345281055680184474) (lf 1098983323579875366) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558077) (lf 6272559594774731063308) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129237020685) (lf 1080987068958376032) (lf 8560136024794692288562) (lf 51129237020685)) (node (lf 1153027620231151776) (lf 9298140900131284402234) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106994141370981130044981282) (lf 1062950674377728056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 882782498147827724) (lf 17249050865) (lf 17249050865))) (node (node (lf 319523) (lf 9298113855443775946768) (lf 8117450201319434911804) (lf 319523)) (node (lf 5436383245) (lf 9150666041026793046100) (lf 5436383245) (lf 5436383245)) (node (lf 8389501029) (lf 1098989367538212938) (lf 8389501029) (lf 8389501029)) (node (lf 3326259) (lf 6936804515414115024916) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9887580933094851559428) (lf 3260777) (lf 8707773021182350671910) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 954863182198259752) (lf 1099008059235991632) (lf 11289920815357025861650)) (node (lf 121510330785989) (lf 1004393986301149204) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 7453286321284087955464) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 123158389325864) (lf 1098979471933243440) (lf 1220755)) (node (lf 94905178124558541550600218) (lf 7896161322331974303790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402717) (lf 105015306240048) (lf 8389402717) (lf 8389402717)) (node (lf 141304224522429) (lf 7231871351402665394188) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730837) (lf 783705503087001616) (lf 945853783786258482) (lf 121508719730837)) (node (lf 47834057990151) (lf 8043744292016778559552) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 1098983325056270396) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1044912086343876620) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061863) (lf 837755296490520604) (lf 945859281344397372) (lf 31339370061863)) (node (lf 100949364644900102929465414) (lf 9298239996915272777818) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194287) (lf 1062964968028889170) (lf 16175194287) (lf 16175194287)) (node (lf 3440961) (lf 7453367392674450538516) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 8707745989688981749780) (lf 286725)) (node (lf 57727112241161) (lf 1008892084880736284) (lf 8117513251714218213436) (lf 57727112241161)) (node (lf 113813078204559) (lf 9298276037806919712880) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1062970465587028060) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 3260781) (lf 9003056034351061729318) (lf 1140973579)) (node (lf 16308986035) (lf 864793387331960872) (lf 9003074078436385194076) (lf 16308986035)) (node (lf 134704470319253) (lf 860288693830090772) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 8707664918298619166728) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 878307492130979886) (lf 945859281344233520) (lf 14295474325)) (node (lf 9224227823600260169882) (lf 9298113871936450363438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 107758515421232) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 9002758782482003574796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615939724) (lf 954842291477217296) (lf 8560235103986494619698) (lf 8117414157133615939724)) (node (lf 14430101703) (lf 8265123235300205346880) (lf 14430101703) (lf 14430101703)) (node (lf 15638257863) (lf 909834889686761540) (lf 15638257863) (lf 15638257863)) (node (lf 3260681) (lf 9002956940865608237068) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 9002956945263654748180) (lf 1409392645)) (node (lf 15771984011) (lf 8855274910680699322396) (lf 8560199085085080240196) (lf 15771984011)) (node (lf 7583965201) (lf 1004423672310235144) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 6936606350433440595976) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898505) (lf 3252619) (lf 8560118005998136262698) (lf 44531361898505)) (node (lf 1515669) (lf 981897974504865832) (lf 1515669) (lf 1515669)) (node (lf 135804116066455) (lf 1004423673115541524) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 8560136001704948105224) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659209) (lf 927848738507571264) (lf 945866977925742640) (lf 10134659209)) (node (lf 139100906021021) (lf 9298023804341949300790) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232520860) (lf 860288695843356722) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 6936777489418304241676) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 7084369458605781860368) (lf 8117450199120411656248) (lf 1269911)) (node (lf 15570862216) (lf 8043744299713359953998) (lf 15570862216) (lf 15570862216)) (node (lf 13282196226605860044840) (lf 1098986074036666436) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375389) (lf 6936741465019331723284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 945847186716229670) (lf 9740061023700435124228)) (node (lf 26941189349415) (lf 7896161312436369653788) (lf 8560199086184591867974) (lf 26941189349415)) (node (lf 120410953375891) (lf 1004403881369075724) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 747672308155727880) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170764) (lf 3473791) (lf 990885382684540970) (lf 87970662170764)) (node (lf 135801968418983) (lf 1008926169741606952) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961290) (lf 882796792805621798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599019) (lf 990866690986868744) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 981901280086278228) (lf 1099005860212703280) (lf 10537361547)) (node (lf 1564859) (lf 9150449853951027707962) (lf 1564859) (lf 1564859)) (node (lf 140752589668572) (lf 860290895269298232) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067577) (lf 8707691942095406694412) (lf 8658067577) (lf 8658067577))) (node (node (lf 6510092321) (lf 7822347307946563190800) (lf 8117513249515194957880) (lf 6510092321)) (node (lf 6241787979) (lf 8265105231896812109908) (lf 6241787979) (lf 6241787979)) (node (lf 16040943787) (lf 1099000917913403462) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 1044916484390125588) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624254603) (lf 3514795) (lf 7231970444888118886438) (lf 13624254603)) (node (lf 62125695688721) (lf 837765192095219752) (lf 8560280153176907939914) (lf 62125695688721)) (node (lf 64327135158293) (lf 990868890211549196) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114419) (lf 828737101985349640) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 1044932977064558640) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7600923345159537033262) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817045) (lf 860290894329774122) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 7231790286609372577804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280076) (lf 1135043458626453624) (lf 8560172053591711318066) (lf 85837127663781805736280076)) (node (lf 614467) (lf 7896134310629814681664) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1004410481660166204) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 9002893890470824935436) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239321546759) (lf 9298122862643030704144) (lf 891816085681651772) (lf 30239321546759)) (node (lf 6241689613) (lf 9150566962934502342742) (lf 6241689613) (lf 6241689613)) (node (lf 16980517101) (lf 122610311200848) (lf 16980517101) (lf 16980517101)) (node (lf 3326265) (lf 8560117993903508357140) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 7748542319452104507412) (lf 155659)) (node (lf 57728185999369) (lf 6862972507520915324956) (lf 8707854098070271393852) (lf 57728185999369)) (node (lf 999912930287337614) (lf 129755190755423) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695729) (lf 1062977062656868447) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 3408241) (lf 882798990016774186) (lf 5301985295)) (node (lf 1089973376620322962) (lf 1116994970222805032) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134704470204565) (lf 1004406080929234964) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 7453313342881852227592) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 1080971124630487086) (lf 1098981670956531760) (lf 3691175955)) (node (lf 68723570860061) (lf 9298140893534214635566) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 12818448432) (lf 139103322218715) (lf 139103322218715)) (node (lf 9335178535360133824700) (lf 8707628891700623392780) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270351) (lf 1116971880478474256) (lf 8707854092572713254962) (lf 270351)) (node (lf 14430036103) (lf 8855446067257749012544) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 107758515519556) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 9003056020057410568204) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 8707908119275567382548) (lf 2617319431)) (node (lf 1548459) (lf 7822284264148849655836) (lf 990899676335702084) (lf 1548459)) (node (lf 50033618231379) (lf 860268902083624972) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663525096) (lf 630578719991365640) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44532435656713) (lf 3539321) (lf 7748479281151949111338) (lf 44532435656713)) (node (lf 2007229) (lf 1135020364117164072) (lf 2007229) (lf 2007229)) (node (lf 1108007568553853078) (lf 1062972117538930708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 882780299124572168) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416458889) (lf 1008913531800387648) (lf 1098989367538040880) (lf 12416458889)) (node (lf 12953559197) (lf 9150539923744552026166) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 882803389875388466) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 7748434228663000907788) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 7822257235954015617040) (lf 891813886658396216) (lf 1237135)) (node (lf 7181393995) (lf 9298122896727891165262) (lf 7181393995) (lf 7181393995)) (node (lf 16712016103) (lf 1004413780866187334) (lf 16712016103) (lf 16712016103)) (node (lf 3522845) (lf 7748398204264028389396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188972292932182022) (lf 3391835) (lf 7231925408891845099558) (lf 1188972292932182022)) (node (lf 96218744414351) (lf 9298113862040845713436) (lf 1098987168514834502) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 882782499154460684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329415253) (lf 7231871349203642138632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675923) (lf 107212047712272) (lf 8707809052178392956970) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1080987063388209192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 122606687223846) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 8707809033486695284744) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 1135023667417153620) (lf 8560118010396182773810) (lf 14698111123)) (node (lf 35738222010417) (lf 8265096210403906191418) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589668512) (lf 1004411580903374904) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034801) (lf 846753701128798220) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813469) (lf 8855364976076177129488) (lf 8707908139066776682552) (lf 15100813469)) (node (lf 7315480645) (lf 8265123246295321624660) (lf 7315480645) (lf 7315480645)) (node (lf 9224444023324234301610) (lf 990902975072010314) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 7231925398996240449556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624369291) (lf 3228003) (lf 7453367402570055188518) (lf 13624369291)) (node (lf 62126769446929) (lf 963865983540641832) (lf 1044950569250865232) (lf 62126769446929)) (node (lf 7852433477) (lf 1062954524816015372) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028053) (lf 990866690986606600) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1243008891726479364) (lf 1116999920441557020) (lf 882806686598234160) (lf 1243008891726479364)) (node (lf 16711688377) (lf 8855301942174068244526) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 1004411579963850794) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 8117234002149041668108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386186381) (lf 7084252365015470014480) (lf 891810588123512882) (lf 103914386186381)) (node (lf 1663171) (lf 9150512907644345892928) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 103360469008444) (lf 7852597349) (lf 7852597349)) (node (lf 9482761497348356702400) (lf 909804095912099852) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 100617059360903) (lf 8855446040869469945872) (lf 8707755018878469062716) (lf 100617059360903)) (node (lf 12249052440094292082700) (lf 9298167937122211463254) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7584211023) (lf 129757338239056) (lf 7584211023) (lf 7584211023)) (node (lf 3178813) (lf 7453331363877431509012) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 9002920916466635718676) (lf 1204359)) (node (lf 10994736881380318601250) (lf 9297942725255005323292) (lf 9003074060844199149628) (lf 10994736881380318601250)) (node (lf 6510223439) (lf 882810539452432392) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184944) (lf 1099005867393450088) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892722831) (lf 3506545) (lf 1044928579018031146) (lf 13892722831)) (node (lf 12685041813) (lf 963875879145439272) (lf 12685041813) (lf 12685041813)) (node (lf 1098995421161226388) (lf 891794096455729172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 8560117987306438590472) (lf 2039929) (lf 2039929))) (node (node (lf 1237127) (lf 963877534855512118) (lf 990899676335603760) (lf 1237127)) (node (lf 1423205656265465884) (lf 7084387493895012302902) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103053766813) (lf 120952655151152) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 909804095509233676) (lf 1056863) (lf 1056863))) (node (node (lf 778263) (lf 7600842263873569800208) (lf 9003074055346641010738) (lf 778263)) (node (lf 13356277897) (lf 9298239982621621616704) (lf 13356277897) (lf 13356277897)) (node (lf 1908841) (lf 990899676537126980) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 6936723450620822208532) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 7231889380094826070054) (lf 10134560903)) (node (lf 15906349227) (lf 8855301932278463594524) (lf 8117513256112264724548) (lf 15906349227)) (node (lf 102158438020455122562727954) (lf 1004393985764278284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 9002641686692668473352) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429028706310520840) (lf 3391869) (lf 882798990822244394) (lf 82209907429028706310520840)) (node (lf 1499191) (lf 1080980466318344232) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 105014500917286) (lf 8120967255) (lf 8120967255)) (node (lf 1121531563521933496) (lf 9002893888271801679880) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101165137297544) (lf 1116999922857476160) (lf 129749620490288) (lf 101165137297544)) (node (lf 2072765) (lf 8265123229802647207990) (lf 2072765) (lf 2072765)) (node (lf 1843423) (lf 122607492530226) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 9002812825677532119052) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 7600923328666862616592) (lf 909828285167910968) (lf 1826959)) (node (lf 129206509461643) (lf 9298140911126400680014) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 1004418178912763974) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 828743699055116308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122439) (lf 3539291) (lf 9002812839971183280166) (lf 1122439)) (node (lf 1071961176664260750) (lf 9298122869240100470812) (lf 945866977925791818) (lf 1071961176664260750)) (node (lf 1744981) (lf 909832137485139980) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 6936741458422261956616) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 954870333050617872) (lf 9003074050948594499626) (lf 5570453523)) (node (lf 66524816023607) (lf 1135039055815114792) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 1044957720237375526) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 8707908112678497615880) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1117010368419266646) (lf 846774591849726002) (lf 1286173)) (node (lf 869299194305118368) (lf 8043744288718243676218) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942183) (lf 945860937456959544) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 8707709956493916209164) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329809) (lf 8265096187314162008080) (lf 7453367414664683094076) (lf 12953329809)) (node (lf 7315480589) (lf 8855446078252865290324) (lf 7315480589) (lf 7315480589)) (node (lf 68727060930661) (lf 1062960575552520266) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227955) (lf 8117369114535909539860) (lf 3227955) (lf 3227955)))) (node (node (node (lf 15944059559947) (lf 3178857) (lf 9002893904764476096550) (lf 15944059559947)) (node (lf 11289668611578869858322) (lf 1135002771930857512) (lf 1098999263142838352) (lf 11289668611578869858322)) (node (lf 51132995510293) (lf 1098955282677751820) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863572) (lf 6936777487219280986120) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10182981046450943836164) (lf 107215269134376) (lf 990893079265738800) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 8043708253324154880046) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 1062954526829281322) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 747674507178983436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638221) (lf 8855139796094808195088) (lf 9002902918560800620594) (lf 103914654638221)) (node (lf 14228693186) (lf 8855392024062220468288) (lf 14228693186) (lf 14228693186)) (node (lf 7852564549) (lf 1044957721713770556) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 8707773006888699510796) (lf 3285391) (lf 3285391))) (node (node (lf 126455515504774) (lf 9298239956233342550032) (lf 8560199080687033729084) (lf 126455515504774)) (node (lf 44535523139655) (lf 8855446081551400173658) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 1004423677276291154) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 8560136008302017871892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 106662426919046) (lf 3342667) (lf 1062930883168305172) (lf 106662426919046)) (node (lf 11745452171) (lf 9150404801462079504412) (lf 9002902928456405270596) (lf 11745452171)) (node (lf 53331750412305) (lf 74773166686216) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279994892218925104) (lf 5460866824533992112136) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892706439) (lf 3228021) (lf 7231925411090868355114) (lf 13892706439)) (node (lf 16443138197) (lf 1116998268757737512) (lf 16443138197) (lf 16443138197)) (node (lf 7986667591) (lf 122605479264276) (lf 7986667591) (lf 7986667591)) (node (lf 66528306077753) (lf 7305757404690416893960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 954870335869190202) (lf 108857020432432) (lf 14429642899)) (node (lf 12685107357) (lf 7896071254737473241142) (lf 12685107357) (lf 12685107357)) (node (lf 139103053717661) (lf 129749620613168) (lf 139103053717661) (lf 139103053717661)) (node (lf 974943) (lf 1044912086343614476) (lf 974943) (lf 974943))) (node (node (lf 1319063) (lf 8264925050528321617936) (lf 8707709980683172020280) (lf 1319063)) (node (lf 13289160840) (lf 8265096221399022469198) (lf 13289160840) (lf 13289160840)) (node (lf 66528037642281) (lf 1044957722250641476) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 8707610881700160389140) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 846767993437683750) (lf 13355835527)) (node (lf 1941645) (lf 8043708243428550230044) (lf 9003002007648207601732) (lf 1941645)) (node (lf 133605361361107) (lf 860285394758287372) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 7748299118475156291592) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 3539325) (lf 8707755008982864412714) (lf 88520417976457)) (node (lf 101717107957927) (lf 1008923970718318632) (lf 101717107957927) (lf 101717107957927)) (node (lf 189124053745748) (lf 860288695038050342) (lf 189124053745748) (lf 189124053745748)) (node (lf 8389615707) (lf 8560199052099731406856) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 1008919579315667022) (lf 1098993765584617520) (lf 3959660571)) (node (lf 516155) (lf 7822284280641524072506) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 1062954527366152242) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 828739302619283468) (lf 1958079) (lf 1958079))) (node (node (lf 4362346525) (lf 8265006115321614434320) (lf 990893079265935416) (lf 4362346525)) (node (lf 1053955576127045770) (lf 9150666037728258162766) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1044957722384859206) (lf 16846266603) (lf 16846266603)) (node (lf 3424553) (lf 909808493555744788) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033517067) (lf 3408225) (lf 8117396146029278461990) (lf 5033517067)) (node (lf 26941189333009) (lf 9298167905236374257692) (lf 1098989367538090058) (lf 26941189333009)) (node (lf 5704933397) (lf 122604942393356) (lf 5704933397) (lf 5704933397)) (node (lf 13724936101522781798484) (lf 8117333079141820743688) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 909824986230177840) (lf 14161191059)) (node (lf 1405189058732695592) (lf 7084387489496965791790) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9224371956933029675162) (lf 1099000915765919782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 666609713886167052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 1117015865977405536) (lf 8707709977384637136946) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 9298167921729048674362) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 1098983324787834936) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 7748515293456293724172) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 8043744265628499492880) (lf 8560172059089269456956) (lf 352291)) (node (lf 7315628113) (lf 9298239993616737894484) (lf 7315628113) (lf 7315628113)) (node (lf 13429788193594314408036) (lf 1099000918181838922) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 7231952420594004721684) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731940491) (lf 3309929) (lf 1044926379995037734) (lf 9731940491)) (node (lf 12550856883) (lf 1008906378532012072) (lf 9003002015344788996178) (lf 12550856883)) (node (lf 134705007206611) (lf 860280997248581652) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 801715505831755784) (lf 7986896951) (lf 7986896951))) (node (node (lf 14295408787) (lf 131954482479144) (lf 882808885621522480) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 8043735274921919152174) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321693) (lf 105015708942384) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527069) (lf 7453232280287582666764) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730829) (lf 819734300642836496) (lf 990889780731052082) (lf 121508719730829)) (node (lf 12027736550504854511682) (lf 8265105220901695832128) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449927751) (lf 1099000917242314812) (lf 7449927751) (lf 7449927751)) (node (lf 3482023) (lf 1062926485121794060) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663433) (lf 864776894657396764) (lf 990895278289190972) (lf 26940786663433)) (node (lf 100948774286038799349235726) (lf 9298276025712291807322) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 1062972121699680338) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 882786896194338836) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p35895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a645588a89c3f4efc720815f02c2387a720ce4102b638ca9e0c5890b654efe71d8e2702ba3a929dec56b0b664c9c97f53bba012117c91d53b98e4e1cbc38353b786c600ac07a879506e94ed654f8a0b06162a3a228c64908a14ece1b8836b092d4ec60a3808103014ebe3ae85e70e114eb629d868f071a12ba9d5d11d1f96119489f53a983aa04d2228c0e508a14e9e1b785cd0ad54e962b1801903f14e8e29b81d50ebe152a181c34706054e860ce81a702614e7e229844d023e12ba9cec5b900ba157410c88750f971fdc3e5539b81be114a9ccc03903f14e5e29c853b08994e562c8858d0e854e4e10e830084f7078413d5391839204c29c7c26715e12d4e5268b5306162de29c6c37101be11429c5c6cb06054bfe3ae92fea7130dc422853878bca15aa9c2c57b00624e0e2d2804d270321fc3c4c85b0f114dfe2c481f490270d140e9832d06b51f3640987cc849b022c1264305868e0c129bec3470d960c129bdc1cb0106031a12cc34b04b14de61a281cd06ad4dde2b885a4842b077c02e8214a6eb09549b9c6050c0215aa9b8c49d097d4db60ef805d0435153e3b4854e9ee73dcc9b68f61079e3e2a9b6cf7326da0f347b2536f8ae20dd29b6c3d31ee73ddc7b983e51eb54dae9b58e6701563c429b5c0ad016238929b4c72f0e4a1ae29b3c7490dd14d9608d84aca54b0f541e8923c90df06740d38132901f077c02f821a8f8b216c40747a5833a069c09c47a390b61e8a3cac8110cff1fdc3d244118b264a9217ac537012e1042087c429038a1d5429785f10686022c17a885d10c6230c44a87b10f9a23043ca889326c2093405c80bb0c361874109857d005e017401085b90ada086c3e487c510b6229c3bc886f0f7a004c2ae81ed021e19fc0cd8723027a1af418253638eda076c1ae53618be20d0c133808b04954d7e45b88b9111d4d7604a80c686670ccc9adc76106b94d663a68350a6af14bc3aa84290a854d560eb835c82e7020c0408173007a007a9a9cf15047643fa9a8c63508e6034c07a827b269f032c3cd534da64e1d6c3a1534b86da14f429d8392a67f1db499f53498d521abc3a1534788e603d29a2c05f04314d0e10f822107811f5631a847301a6197c968827c819722c43ea40c581960684062534184c209ac4ca533f8a6e076c2a7413b827648cc2bb927c827715cc2ba9234826f04dc0cf813aa67b042424c533b81ca115215dc34105754ce63c28808a66f00940108f5ca6030cf4980403f86da00fc0508392a66b007c955828b05994cce03383bca663052c0a383bca65f230c3e6532d8a5e150c0b1932b90be1ea645c87a8a653074c08d8138a64f1b1c362856aa64b019c1df5323a26e0f3c892435f868a1d9c174835ea6334c8c919931924414c8e99183d1079e3dfa991d25d07d23dba990c34506bd4c7e0c980b8a63b1b2428b870ca6370504266531987ae0f3c7ae53178be2098430e53158be2079412652cd8a7a0284966531380ce0f02988c6cd087e137a987c51706761c3a986d30d24660f9c7bf530d87ca0fac7ae530ba1020fa478053099ef649d41f4922ea60f14bc0e393010a864c16400886590ce2192981c34105aa4c060e38354a5ff17dc3a152fd8a720d1c36a8742831719bc3854189831206740c552fb88f6034c07b52f98b0200cc1c252f783a204e297ac14d003d1e164598784a5e717f431546bb885a124235bc6bb0e4e1ada978c1c90269202e4058885914e2212977c6e10cbd1dde3bb88a10cbd4bb6349812505994bae095812703714ba631186210e854b9e23380d501ed4b96349812509591e8644587a0a5c71a9c3558742a5c317ec31552df8bfa096296ec6c909bd4b6e0d2819f095a1d0c21d85cb0ad54b6629b854ea5ab0dbc96a52d78b120b06160862f808207e2314c6290e5218ba96ac5cd00e20efa967d2cf1e294b4e3698300a593001c00292c881b3036c06c81b8a5a31f54458889aa59f08fc88d52cd8c0e1042965c34b0c0e0962948c34b04ad1c4629e8607082905ce0b68173010206e406c92908e1f1c3c3928710a523021400f816d02e64a42964c63504f54b1e29e84109037216c40d4813918622323b9c77310254b1600380010afa07aa412c89510494af61b592bc8f8322c43e052c387a6445a3f3c11b03711df63be87e6a58316e42db90b490771ddc41d48798b4a1dd63ba88788fb31ddc3ec48158eea20523ddc8b30f754afe789823d1e414af6247837684a70d2c12952bb8f7622cc3e147b991621ee295cc7d7256f229c3e252b58afa1692959c0bd2563218c957c8950f294ab608f8123003d4aae090811d003d4aa608b8115003d0d761a2835ca54f1b240a584dea54b010c0fc47818fd2230c45a4353867a0d4a3bfc5f108461d54298808b038a150c42e88630f021dfc42687951126133405c83d70c354a8e4ed89d7096e2752950c6130c22473a94fc19f034e061a94ec14702960f0294dc1a10352061a94cd2991eae0f9c907529987d20f947a952978e5a1c94111830491bb1cb4392814906052346468893111aa099c48348d191a2243c13188dca52b4a54308860d22154a56886861324254a4e94990e90c26464a949c6110c1a439a468c26504de2342948c04103714a3e132826f13454a3694684b9096a2f8a946cbf909662f9a811c45b08d2408a945c1c706a1) (ReplayFast.packedGroup 6 0x9bca1b546b82320b32a19c5ef286550fe1a9943f01710a36367814d051a0c1aa34c09528cf087494854478bb61d2428481410d7e0eac37594470999519637594638f5e22faa30c14309994dee04a937aa8bf06840d78132a8bb0464167545b871215aaa2cc03903ed4fd69fa8384a63f4c7c0b354578b1207daa2ad43f06a5514e0e792d8a8a3052c270544f832651362f78400a89706a406154498d7e1332a23c7f7117951161c384130c3f1cdc25746198c3e1c5430c544383820e12a20c75706a550fe3cb8800a87b0254948543b8a3a5092a1cc095282d50de3ac8353260b4c141c25435823204d2a19c08d080150c6449861ca85f445c1ee8f1ca85b0f6c78a542b82ce4cac1c2489990062262a14c46f21dd509e0ec92d8a84b073c2a6542382821afc21784caa84317bc30e541f870a50764328896a83720a43c85419812a0874a0bc5fd252150563039290a82719fc3db53aba7a64eaaa08ce6b08de39d2a07c0bb0f321872a06c6bf0995502e0d78138a7eb1bac450885ea78f4d5c95880baa7771f143da47cb8f961eda9cfd0fb21de0fa47884037839a4c8201ac035006e06e29cec7790f694e4e2c385b2a6eb074c99052b381d204c2439c42925664d5a0cdc19b10e54dbe05c861b0f331e6444c53598bf6104a9a8c57727dd4d1e2fd8624a68b0e1c25753438d7e216a9a0c08d01754cd62fd862ca65b00ac9f7531b8bfa09523f6c7ed10d1043e1a3810ea62b077c9ce530d86e24e7a984c34926691dfe274877ea60f0d2c9ba47d583c21f52981c1e126a14bfe0e0932ca5f74f4c9dd52a580464d1a945c2612629232e19e930691934c3498448c7868e4fd22a5c5370a95231629893c691870f5c95248b9804a4dba45bc6c725fd09361a1824c91670d2c9c948b184da4d02453c33d26b122562dd934490cf0dbc9a1485b8a624c6a42ac7592605150e01592fa83171d6c0c5427783c209da1aac33d06a9092e1a1824a842f077c10b421b83be086a10cc1df04310ec61b383b0870b14bc2a1437f86ca0dfa15ec365070907b61a082bc83bb07740f641eb83ba07aa13ec1e104f909e60f08278900b0cf49454351867a0d4221ac36908690e061b2838087070d941c1443186d210c2219c3690865132629884c8899b14c426644018a6a1002263c531098d200e40288028fdb20143f647e3900a1f8a3ccc8050f31066e433819a8f5b219c3d6482790ce209a417c867105d1fde43388548f2f219c3cb40138fee004a3c5c7f70f151f763fb87dc8ef3216c3bc484990b6212241ec85b1079224e44a8892905b225441647cf912a1f3a450c8b9116d213e45c884e904722e44114871918621c23bdc8c30ef52136461884c9053230c41447e991861fa2445c88b1141211e44588468fe7222c3f94859914e216241ac8a710691fc645387f08fa7229c3e9478f914e1e3a421c8b3108520ce45988328fa322cc3e8486b916221aa3b8c8b10ee120de45888368e47231c39148c191961c8a43ac8c50e4521ce464872290e32304391455d90e21572436c86d0ab921ae435855c8f6f21d42ae47b590e615720cdc7b703351ec63da819a8ef71ec40cd40138ef6004a3bcc77900251dc63b88012a813122ca0342fb867e0bea17ec33f05f9132e29884ca87ff14d41ff43fd8a6a0ff2201c535080510de1b48436a04711c481153c5868e4f1296ec53925b9153e29b854ea6cb14ec9b2538b868e4e2a9cdc3712735204e1768812a6af07149ab53018eb24c02407c5bb101d4d760eb935ca6630dbc998533386de4cca99dc64926754c4e1b79312a64b0dbc99252f986ca4be2988c53926214b7e1a592dea5a70d1c96952a78a2e4a9a12ac34b04a9096e1a5825a882b14f420a437786de0dda26dc53909b5501e1b5837687870dbc1e143bd86de0ef21ddc36f0775103e29e840e881b14f420644138a7a104a165c34905950b3e1a482ce85a30d24168444d86e21132183c347060d0c061a3830085ff0d1c17f445586e21152227c371089d12c629d84b0895f14ec25744ad8a7612b2164c34905910b361a482cc87270db41c943bf86de0efa1e0c36f0781114e1b88452895314ec25444ab8a7612aa1acc34506b10d6e1a2835a86af0d141ab44e38a72138a26fc53909bd137629c84dc89c314e4270529d86de4a722a4c5370a91151e29b85468a9b14dc2a653dd86da4f729ebc2eb27ad4e5e1b893968667073419952e58a764b92976c34925d950162fe862ca807034c13d934f01ed500644d865c84af07cc0fc858d04ad4ffe20881f90b120e8a3d9c7b303354ff60158374a7f703dc455c79506e91efe45587be8fbf22ac3ef53f9a5a209ea9fbc5fd0c4d4fd610e82fea7e7074406453f1829206029f7c65d27db0dd49f5c7c511454fa606993b6a7cf074c1ae53e58f46228a9f1c03d27b207da9f0c1d5027117862f0856aa7bf00e402183a2a7bb010c2c98392a7b71b2c362828ea7b3027404c801e86eb0d8c1ba53d786921a2408c82cc8a9714642a553d59f8a44240ad8f1ca52f054494b53d388ba11cc237900088a30dc422853d188e611bc7cc53cf82364eb29e6c1bf06164f2e09f8164a793070443481650f5f20143d753c782861b0c21784caa78b1b2c18053c3897212d45bf53bf897212d455f45f98bf217dc2b54e4186920464164486190c2)) (q (ReplayFast.packedGroup 6 0x566631a8cdcab2f0d241a58e138b26010c0fd4d599ab21a8c3508e129ab3356434e8d5eab2b16c435855938b824c4aac8c457280d563e00a8084ab1b15ec1bf558b899e4c4aac4c60f153955f6267852099bb1a74239865c99b318f433b4cc38912501a65fc347069232ee0728649051d32de2e085e8996b22142ef4b498006001410d92b904f9288639a83470e5a0d2c1a28a21046208fc11d8cb7196a3364661957d197e0aa41488cdd0e1232ec37082f715222b9412e8b48aafb288411d8cc3046232d465b823f068e1cfc396834b068a0d3cabe829d19760bdc56f8a8704c218ac5a2557d998632dc1a78cd90e6a1cfc396834b068a337438486e115e62a84130862b172d2886abe8a211869561e31a80d32b02561616b8c7aab074f9407a557f8c6a034cabf958184f61f6c3d180f4aaff0b6463dc0f527ca197261ac1b1034604d2510ccb72afa31ec61a8735068e068c0d5834b068a0a8415482911986060466e8cbb02b656044ff8a2114220bdc1308cb5146e08cc9d7957f19b156066618347069656041198cb505ee27f412e8a0eab03337466187350e5a0d2c66c87090dc2285c12e8a0caaff1b8451d557d996e0ab4661829b19760a9c65f82b3068e1cb41a4873b068a0d3cabe957f046632d417b8b1705b21ad45a3557f998632fc66e87350e5a0d2439d834519b21c243708b2705b21ad45cc557d855a330c14d8cbb0566337439a83470e5a0d1454382f7196a08cc66c87090dc22a829b6c2f70b724db2abdc57b2af300c415e53778af64ddaabbc63701ae10d2abac6350cb955ce31e939aaae30bc4ab7c109026955b61a4834b2ad700e40f9551d8be25472ab4c33f0d8221c2a1fc757038609bca1f4647889212c2321c6470c85559e36086eaaa03007c9ec95008eff099c3bf556580f606f40b355638cd24dcaab0c1a1258d542e2cb860f2a160e8aa59c08f2965557e96384130766516aaaec11b0265556e39387370c4d55660e98356aaaf055436a84deaaab1d9435a40918122024c00f54258eca509217dc13f0d820beaaa9c32526f955463a584eb0709553e27483ab082e4962197c32f06b954e6340811303d94d760eb809526ba54e4948554d8a02059aaa5c50928c94d76118935ca8cb0c3ca325549a556007c14082ccaa731ca4a9c5547a55a12ba8e9d1d3239e1a8494451d38d3a1a8c8e954218b3e5082aa2c6bf27e948967b988c3244a0fa493440e181c603840dc55438882149aa45ca8d15ae522c504554189fa13fc2748a5aaa7f10e4254553d8216060214bd46b02320a5c09a553b89fa13fc27b8a4eaa730ca41ae535b865a4d6aa9bc149063e0602a9ac1cf0a361522a97d52f13e2105c4e8552f884a106c5dd54df813e17eca6f49db9746107c4ed4c01aa5e3002a99d533180227d420f8bbeaa6754cc2148421177554ce4f8841d13a154c630380a1082554460899510a9830c9ca6054618d865182a97c417177d54b6a9689f1084627d2a96c425084e3002a51c1bd0e9201eca51531f837a1e5c3d6931eaa5701ec0de8425292e54a695880b8aa4f08741825525813a07bc12c40ff81fe007a3d8c7b10171548e21c84acaa27181ca8955218eda1532a8fc6bf0dd55476133861aaa371fac0b24a5d89fa142452e5519905a218a460c125095d1f8e3f188c0a7eb1d2c9fa5517a7b20962a8ac37106de1372a89c0a104b1544634082baaa1f044c340819aaa1b053c0dc550b808a02eaa84c7250e52541e270950583524b1aa81d46302cd1fae3d687eaa8cb04fc360946502cd540610f9290a9ff046c9a254fd83521382a7dc77510d953e63d187c8a9ef10e497254cf8636533aa0ac0a1282953d63ba8808a9e308e4979529ba536061ca7880c280ab015400f54f38e6a1c32a44c1cf291153c602a8146a9df1b4c1128304a9630d1ca5854ed806a007aa75c1a9019153a60ec854ea9cf1ea40b35437838e50daa72c091018d538e0aa8302a6474c8c88954e183b21d7c96c54df8716104aa6ec3870739536e427885e86a70d4ca6cc16729af1eb440054d5811a02e2a51c5db2945534e0d092d8a9a31d742f392f2a99f524c10e835d033a0684a4654cd8e62519aa65c1a106b9532607d8180a98f1dac9aa543b8ebe50ea17ec13f05f9051e0a28147003d531608d84ae85fb0c3c17e535b83ae4d6a3d8d2af0f61530e427882aa98305249be54bf8e4e1cbc38654bd8ebe1b2c38654bb9e3a3c541e68f16a9730f4488d54b78d161d0aa5ac3ab296717d420054b18d9e0c0c321c6430e8552be0e694ad8ed60d72a47c149291d52aea5583e707aa4442a55d11707a244a2a54c6d30609529e0e48138a94b1b24287870ca947022c2f8936ea9430874a3381a926f9527e09f830b02cd5276188874d06a5526e0de949728df0c3ca3754998116098c05c54978a0252563a58384a92708743928729060a06a4a33549190c6224c957885d265e09b404585f1262e093410380ba821f099c087548f843a5236a3387310609522e09f82fd8d820bf2a44c7690a991f9e29d87e6a90b1d34a4254878ed618b2a42c3530dd6520e45087faa90303ec00f547f88724d92a3ec193287d51ee9978790826306bc09854798d860eac26654778442173aa3ad2ab059d51ce36a84e2a8e301fc00f546f827e14040e0885f0f5201ec0b3546d8852) (q (ReplayFast.packedGroup 6 0x1ac425b8bd2ac3730a40d981a52c2b5854099561188ae11ecb08561382fa37541e58deaa51b1214afe417d82fa37ec6bbc53b0a7214f41de83bb00362c3e2b2845482fb14e429e817d266631b20bed613195604140be4a5b84ca2c3a0bed613195657d4708817d1c0a4a340848c290a72296c1568d7694b71b940b08a4f085e296a946d613195657d40be87330e561c36156870c82fb584c65595f50a6e14e4b0d817d0a46122c9468d9eac373844b0f961b2c39587e399872b05661c22b0ec5370a721482b0dc3eb07d238142458d9eac3314e429e961780e217341e15615893a0e5c6df5613ac2657d4708561381d230a40d981a5026612746df839707d2367ab08d4071b3d1c5638a8384ac1309bcb04560f8a7614e4afc560381ea57ee9f2865e818714ec29e95fb2c062eac061841f13c55816b028384ac1b210c404560b883e2752614cc290e7a1cac316528d8a7214f499995f518da0fa47084cd78a6e14ec29e8cd713c2105c4e44cd7884a14dc29d853d08362ea2614c5370a7614f4b068c291bd6108c5d4842113c130a6052960b00b230a429c853b0366069429e8133251a367c1d1802527ba335c01780490f162044b078e052c2257f45e2845b1bf5584622b848d06ea15dc70b560f8a7614e429b8be309ee13fc5e2810714a14a3629d85390a6e2f8c3958739257a1ac49468bc5020e122c52884ff1c09582e0d985370a76069429c853d2c1e2ea41d58dd5266657d402c8c6d1c220fac1f4960b1c09583eb0684230366069402c81332c1a1d5429c853d01864ccc6ea83ab00ea03a429d853d09d238140bd8a3d02824bfab06c5370a7614f45f58bab082e37aab05cd9f281204ca061c1b7034a030ab04c7570bde070c2109431a8620d52b03c75508524d5cb02d41d0c39580e0db853b034a14f420e842901862722afdc1b70a6e14ec0d2853d17522fac21089e1018701640615431a8621ffaafbd4830dd14dde12381ea9887580c159960318da15c463c846f0d3a4ddc9f795f71886312a9bbc53b0a7218c43198c6518ab037c22a4c438ae257ec14d8c471886315431a93770cba222c43e560398da15c4619802b08e20dd4406880911161dd4b018c790d3a4ddc62a8c472b320a44621560398da30cc015857108e20dd440487752c0a4ddc62a9602ac0b1a8cb01c2a9188d580637f8520abfb14ec29c95fcabff18f49cb55fd81be113aafdc2a705520a446198c79188600ac23d8cfb8c6a034c1ba880710222034065867f19f557e61b8933a98ab082c61e4c3798aa4f7461b55f780560ab461955f58a7214f4a3ec5c107754dde2b8853b0a7a4ddc62a93dd256a30da1a9c509084e01ec0de8749062209bca3e8352a9771b540aa8304a59315dc44d88a301961f149648374a95752aca5d55f39dbe3efc1e88fbaa717074c179932086430c849c555f18ec61ae29a7c0d30c6a03d49a7827cabdf1a8c10285a4ab2f0834acb544b833a512aaf6c56f19b957ae01981eaabd320dc3cd55e7907a1f6aaf2c69d0975578e0ad92e6abc31b2426d55df8cae176c2d055dd8d3a1682aedc55f03ed57662e683c0abaf183c7df55d58a42052c29555858296138aac1c0310705386670c87daab034bbc0ad88a30f464b9a70cc7a3254935f615f81f89af319fc9524d71907610ca6afc39300760e9a3e9c22302a20bfa3dec1eb04e61f4c3de4d57899e4e6a67dc88b19ef09f42a1830f0cbd31be1e78c6e99e706fc1a9443781ae18dc21b4c87801e09f25aec355115f200c4574a2b96ba2d7c2768a2a910f222c44347b784fa1f743db4c7f81961fba63ad3ed0cbd31862b286769873034c0159580985f30e414d8e19197e0a541488c75185e35246438d5719ee351a617cc75052a30e414e829b1c3232fc6178c4d1ac608c467495c91a0930be6308c2f191608c463f95c91905318639685d10e6a1c246308cfb01aa11ec0158cf3189133ee5108345046233ec6738ce10dc207f41a78aa099f70354319847b005628841a5834519ee340c0fe824719f656145344cfb86920d2c5324cf781aa11ec0158cf3ab064bba630cc611ae208c468995c919e531d61488295053a31d46be8d5f046233ecae48d22987330e463782911ab60a546bc823119ee3474ae4c34f144207f41a583452b9130e611f8c390522311261cc295046630e4510834b068a312461d81fd048e0d3c5344e199c3215dc2b98c4d047e368270cd5d50aea0a7463a823f1c31575614e8da6aba7117c07a55d180360212ae7c4e30a4d2c5e1878b16a5df119c31992eea6df176c9b755cd8d3e1972ae5c47106e957261238a68ab8b15ecae255c780964e042d155c58c26168a5a4c2f716913046608802500423132608cc1700523042ae1c57b0b45570631e9388a6734ce41ba55bf804a0dd499c804a8f6b206c3da47cb8b761f2c40755bd8abe17a2addc6772b7315942f455b784de099c57455b585aa2cbaad9c5c1264956c637f8676ab5f133c22655ad88f64fa2ad5c0a9009556a631e80df090e4e229ddd3bb06e9569e018804cab4b0d1c1a595a38b9a01c411655978c1e168aa7dd4fb0b4955b62dc886a94432884ab69596ab43034cacc959fa7ca4a92accc56f2b31567615e85570869566e15e8435107720ec40c477f82861b0c3bf5597ab2e0d241a5937f07494e162b7869d2709) (ReplayFast.packedGroup 6 0x1ccc39589eb14561c3451589eb0d760acc52d8e1d1c1a1b946bf4a5b94b61b7c37195fc94b7382437082ad1ae91aee51589eb000e05f439e87330e5606940d68627187a296c35d8c691c1208ec118860f06ba35d467a8305172e2d841a782f71a51296e39e81b70e56069429c8bfd0c1e31cc11d823106ba4a4452d8b8c8d7730f429d85391896183c63986bb047608c469d8d7b19f2376c62381df06ce0dc499d928d184e350c6d2863105ee15c43e54c4b8a6e312a61ec5390a7a30f46908d1907a64ccc6864c4b89d2300a623cddb098a37fa515cca713d632bc0038c330a7214f499983d3193527ae00389eb047e30ca4f5c9eb047e31a24f5c2b3055a1ccc395870b13d60f340be87390a720a9c359823f18a2312c63c8c47251a1b8c34f8c65098a2ffa4f5d5f5055a05f4399872b0a6e1ce429c8dd11ad60acc153870b1bbe1acc6a886e30d3e30142ddc4e917fd002606b86370f6d001e00395f5001216ec003817d145627ac659869d2c3232042dc81df18fa15b46cc8457193211f465183690c66334a515c0090b7628ac6b08d99a80e32626b0c4891931336e23f95fe99330fa464a4a2b8b7600244f5c3eb194d00260be85bb0ada001cb0c85390a7a27ac5158dbb001232646768cdf1b2a077c2dc836910da4c5440a8245077a0eec00a855f2696361424e92f903ee33222e9c5d30b4132661f485ba80130fa46dd80091b29301e36f8656945727ac1f483eb1b3127ae95e9407091627ac1f58e0c93d74af4a03807502fa27ac39c92bd0e561ac4399848b0e0e05f439e8627036e14dc0d2853d018e54cc6f38d110dbe183c60349eb854e35822ddc00700ea05f465785bb0ae227ac6d245bb82fa001c6578d771bfe586467c86bb00ea14e429e83bb0b6a27ac6d280290b76201c1ba84631c2d16ee0ef85ba93d75864a0489ea8f7b091c3de49eb9c1233e4399872b0a6e06940d685390566387438382ad05360c146bd81871a860bdc3718a2a8d7714ec29e857d0af6336a2ddc36910d618dc3198d43053e3872004c6370c6634c414f8daa800f1aec64c8dbb00ea05f47028007001200a49c194091b16365466f940113d6115c2468dab0ade18cc34e823319da16ec66949eb9b7650246ca817d1a1201d40db81a51b22031c30980ad13d54e0e0149613281200a41eb8d8a93d714ec29c89ea9c0b1aec64c8dbb02fa38149c1959b1bfe18cc22e96112c2750246d256118d3a15bc9f755fd855a35eaacdc6bb193250240be93830ade36ecacd8d8b1b2a337c1b38633055a359c1198ced03be1f2c17b829b1a61566e1ee83d11b9554f606b827ca80314dc0d281ad0a720ab42f385212a7a149a9c1c6bb1932381470b93832c3a377a6bfc2ad1afd4e0e1e894092c3a36aa70bc2b31c39381670b83d7280e38126cfcd9f1011385e35d8c9909160f5c702c3e91b1537ee2be802f040e07aa4f5c9d913d610bc4f14dd5855a1c2266dcdc327ba336a6dfc2b9199136ee24095fc9933326c1e58c9e8d771aec6df4c7d8a7614f42be857b18fa4f7464c46bb8d760f5469c4d618d3a1a8c6b04d3987c2372a694c29b054e34a266fc53b0a7a15f42bd8cc927ba3612669c86b2801315629d853d19be4f746e34c278a7614e462a46bb9baa05f429d85391ba238342b78dfb08ae38146138d990d7637dc1b8933b1a7218d434e93ee8d7737446ea8dfb02fa383470286bb184f05f4706856f0e561ce49468df70d621a746f5853b0a7a385c24e8dbb27ba0e5c6698c27005e081c9c152e78f12013270bc53b0a7214f4708cbe707562eb2702c4571bd60004002802900423664613928d072e37dc6dd8633093a566a6fdcdd1280e37ea6f5c53b0a7a15f42bd8cd327ba36ea6eacdbf257a37546f58dfb87a236626f5c3d51bab37441f38d8a9b7f326c1ea8ca69b3f1dd42d04d3b8a7214f49994c298ee620dc21a84330aae0eac1bf4bd3806616041c144618c6657ec973417d82fa37545e98461079e367a5eac03b2695118623094091b7d11866148d3b1bf6587c70b8bd30ba205f46ea87330e5614e4702870708c2131436f8bd4985334ec6fd961f1c2e2f4c2e8817d1baa30a4399872b0a6e1ce429c86b11b7e122c7028707098a1b7c5ff84b717f536fe6f58d3b97a605f46ea940708fa0f4c7024cab890657fa636d2bd02652f4e61481b3034a2f4c6368cab2c2a367a655c37318da2f4c708817d1baa30a40d981a5195604cc69d847f079a381269dc73d0e5637ec249849d0dfe36fc01d934b0abe18b42f44cab82122f4a636cbd3021231b23bbc777101931b670b8c6d1c0a58446cf857717a6115c29d85391956584c1b8933b27d234eab09cc6d1c0a584424b8bd2ac232f4ca04847d1bd7586c6fd4c6d82fa37541e38dea97a714ec29c8bd31bf60dc499d95fd089e4e5caff8d3b195603343188e1718da381423c94071b3e58062bb93b698db14dc29c94072c2214842918d9f0dae055c2bb865f27ca150a5e9d61318da14dc29c96011c2e18cc5e98e05280e14842918d9f0dae055c0bd857708c632ac01595fb01f12f4eb008e1702fa375461484c508c22f4ab00ce1102fa375429b85392c0238142628459179e15046f556018a6e14e4b00561f985206cc0d294072c2b120c24796151bf5587637f85370a7212342904bd38a6e14e45e7872b0e72)))) (q (q (ReplayFast.packedGroup 6 0x2aac20b8ace9c97574c74b82011c95574e10681ff20c157365c7841716d94e76069939cab7f010c0fb538181324e024e7c9cf082e27baacdc60f2465565e39487370d715626208839e84e309c43e887c283d74aec0f55315848e4c52ac0c1d525b155ce05895bea7030194129404ba702012a0ebc1d7264155b60a48302aa9b0254129554590c6224c30a552183960602a86c02b08f652d631a9350a947032c13e549f8c6a034c13e549d81a632029cbc14501cd00261b4800888c3119c23047cb86ce1f2a986d39726194c262b493089aff1a2c6bf54998ade5732603c573180d525e2b99580a91f15b4acb547989d65512a36c1c12a990a5e1718296a847109ca51540188de36da67ac1c519e94fe62b893fca7df009caf153b5811e52d29c5c323291d4e0e0a19478a677070ca4c532d838a51b2953c4ef28454a2e1a1928a8c8f1a2c32342fb861e0bea94dc1bf2939385e0e094969c1b1d7c2a548b986c622e244ac1df112920163ac8804890f121cab94e05812e4d62409c761102537fe29c92a69bef4324123907e9bd706740d480c69bab01746e1c5b9043136de2bb83749b33133c1e04d7f8ad24ab400f838f095d35f60e5929a9af7026c20748c18d2623026bac5830b0a1d0a197c1cd065d353e28a8d4e857719f415d4d6b864635a610e94ba9ac3019403092909aa30e14a8c84029a9f10e46a1c14b09bd34d60e785489a531cdc398864b0bf10ffe046841f07fd34862be81ea9a3314bc2998bec9a1717fc2b54cf98e624b1a67ac267011610a4a94935691971d644654cef811a10842f7840283b7076ca904cdf8e521cc43834cdd8eb61ac2669c5392a1933463b3938a999f07640634ccb8ce61ada660c5ef2c0d32f61788134997307040b24caf838a107caa84ca78382059a651c1bf293d320631a827a98cb32046558c651946330c6fb4ca398ca0afc6518c81093a330c0db81a51bce031c66b4bcb97960122632c2bf1946320429b853b034a06b429c84e518ca127495e8183194e13fc2798be2994f14dc29d853914a213a45294c65994632046558c6507c2378a651cc8119560afc2cb8d3b1986328c6538dcd078e378a653ccab19864af46518d3b0a6e14ec0d281ad0a7212746538dcb098a2f8c27f83d309fa29446f78be90e020612653c73d0e5614dc29d853d0a822ea420c862d17d5328e69d8df71ba2127439e872b0a6e14ec29e8de707ee2ea4211862d1755326641b8434991f1274abb4c8985ce04d2558cab1096e2ad2642cba117ae107c4ec4c81857e0de42cb839c98ab034c31a93f92b31312e10e9552988710645544c27984e11c42398daa984f117cac884572bfe11c46ca42bf857e165c35d8bff81d22f560d981a502651d06a0383a6857f2f546658039057e06cc39581a50e720aa414e82af184e0d6c1668d691a1607cc3a081b70e56165c105834f04ae08cc6e193f72b112f5629d853d27ba333c5ea861319712f5629e853b27ba0e5c66485970d7611c42b8802b06ea20243ba82bf187a168435182a9184d0afe15f85630a7614f42cb8c550ade2f549ee839719921a745ff4c3781d21aea5ffcc5508de2ffc99686ba986714dc29e8bd900b2276a5ffc53b0a7218cc31a8c33267630da5eacccb007231545ea8c270b2e1aec1488c3701a618d462195991136032c13e8bff05ee33ba5eac5970d7603a46658c550ade1cac39c82d30d3e1acc62582b52c1e30cc1b4863308ce19745ea889a98971d040db81b30e720a5411782cd04ad2f5634f85970d7603a461e81a5035a2ffc6778bd50e1a060411f8dc297ff586411982311b5e370c1eb8bfe97ab35a40d282d30e560d6c39981ad060a4ed41058d0a857f165c5ea8ccb00720afc61b960f189630cc61386bb27325164122829d18aa1a7c3198281050632042b784670cba361444d836b0f82007c2b5805b043e16d410c8cee990318cc2b8802b08ca4fba63ec0d52ba50afe5ea8ccb007206cc39c8275057e0b340fc42bf97aa332c9cc8c81055231542b78ccb0c6a0afc065889b19b9312e5ea8c84986f14ec29e8c3698870a846b442bf856e0afc69a80d304f530f62bd857d0b2e310c6258c55187a337c63e86ba987b165c35d857b0afa30f42bc80e90366069409982e3072e4e646654c85999600e46be4c818b2e1aea63ec69d0aa2155c9964c798f0a1e72625c2a91879311e0bd8522988715ec2be8457188e3154aff8c431866116c66f4c478b2e11cc35d4c4388ae15ec2be95ff186611646618dea987b165c35d81b3034a03a409a4c379a6a4f7465e4c338a7614f466893dd1b6d309e29d853d1a9e4f746604bff8a7614f461b4bfd83be091c44a4bcb8f1620724f5c49d17cd1aee5e5817d0d7627ac5fe823f195e330c64a857119b6328c63e85390a7a4ccc64d85b706d20abc14e8c8f190a078431b80d70f6e0bdc1188c8097fb2f2c4f58bfd047e32ba5fec5d1179614f44f5853919664ccc64d8bff02fa1cac39c86b10d3a0a845fe4bff82fa2f2c4f5872b0e721acc6598c890d3e14e429e9333193608fc11d8bfd995e32cc399872b0a7214f464787090dc22f0c1d58bfe979727ac11f86bb13d605ec399872b0a6e14e42918527091a375252dc8770b4127ae35d800713d630ca515c45d179521ce0e2887293d7310ca048c508e1b077c2b6956c8d77) (ReplayFast.packedGroup 6 0x444a621ce970846310ab8bc6352e2d20ce19b93ae8f1b20cc3c64a7d85ae29f2545c141027e2a2ab94c2b3026d5c6eb8d8b3985aa0b6c59c57278b1a07d2b92c21d2d85226644c96f0ae0b5c1412e826b1621507e3aa941f0c355c8e23e940691ff23fc54d572184fe4f12aa2c7552a8a0e12b8fc90f1539399e73390f9040e40f2b8ec4191775226644c8616ae372e4416c8b2094ff2a6c53f82d715a152d634e94b4ae33117c236927eae1b5c34062571788ea4d42b86d70d16be5ae2b8ac3370e115c4e1729588ae2343bc87d83cf21e15c3e06a8465276d5c36b5f86710b0619d43a0570b8b1a07da722c02526a138fe31986351d0138f6b858e3d1c7e118c722570bae1611ec2328ed0ae173adc2338eb0ae1300349db5707a23a11cc7dd5705971e0984576490f951a0c2c50448ff959e099453848f191e223fc4988261120d23fe135825d121d23c647f88f104ca23dab81c7310e521c2433585f8adeb0c2cb7a570195022b52b7fc67119b95bf639487372cc14a06940924508ba48e2940c45b08de4a02b7dc02b08f64d42b5ac6492d695be61e483db22215bde39887290e1219ac68554d782ca535ca2056f5827e33cab79c6750a4546ee7a383cb23755bc63ab8354a83b507430c46178eae185ab77c7570c2e2264a2056ed86da0dac1d14b5f86da0dac1cf4a2596be0c341888a2496bf2d7c1858a5eadd7039424b56e9843a0524b73c32306095b9619b821d050e4f12b71c6bf028213d42655463a8c61baab70c0df0c955b7e411885eadbb19ac9b947ed9c2e1fb417e56dbaa46149ab49c14f2d252d8e2118c0094c7298c18683111451298e531830b16c55b6621f852aa63b0cec98e5659ac7a5962b6bc4fd07095b364b689c4ad63069c0d780732551297639f873d0b8e08b452e8069037150aeb66826f2d6148960e2942a9ee712dc58548c39ee6489446183eb07ce48a2b6ac8a12acd50ae03d84ff28555b4e79f80a91d215b461d58f6ead9f042c0c4496d92da25bc18789acad47176cab347818f020bf23f0c7532d451f3e3e787e092db0c34188896cad97106c5dc55b7ab6e5b2c5bb56cdad62098c58a56cb84c62c0ab63d6c713715b268e0869d23895b1e4ec826513315b162de85e8ad870c7418256c189d628cab54d6a913895afe3988729047e08ec38456bd91421b9ab5dc42313814ac69588384ad731cc4b4485f8ad6f0e1c46056b581ca114ab59c267142159e613f967906055ac65cb826715e55abe3a58d50ad5b007404256ab833a1532b54c9a504ca27da585cb0b2d52266a9c7d38f2d552c2e585826704c62e029c7d38f04de5ab2585caeb04de2c2ab55d6ab13dd5aa64dd826513c54e3e5c7826316214a3eb54928f172a098c589528fa51e4e3ab54d6a913e95ab61338aecad57267c13289bead534a3c4e1565d8e6e597468556a7890a192aa9ec6352a795a9619a94c8ac5b1cc439b962cad471d1c5c956a19fce184c7f1569f8646090ab47d1cf1e8a0fa48d44a5d80da5a3a2ddc5bb14b930163a98350968728d45a1830f1725297652e8c048b7729742dd569d8b160e4ab4dd2030c1e4802a3cc5db28f15a4eb4984e2ad33176c9fa5697812e103ab4ac7510ea62e3ab49c4e1088214aa0fdc04103f55a4621e84acad1f171c116568d972e28dc1878b44ad1728ec2768b8cad130cdc33593aeaa8f5944aa35669833e59a2b3ac63f2ce95a1e07f8132ab9b5734211841916d54cae0e0932aad0b1cc439b85690c96110c00f41fb8e7e1cc439e872903f55a0e2e283bead03018c03081b8acff109420b898483f74e540fd567d89662e0aa75c19d29d559ee13f83212cf3069c166567786e20dac2485675ac9e125ab39c92f082e249ab33c19f2ccd1e063c09566aadb0cb49b1431f863e0a1cab656558a2a5952b38c4b7152d357e6af839cac8b0b8cb22566f888a192ab36c19f095931fe63f8314acd711146ff54e3850e538a090c2cd059604840fb5669835e0322b33c1af018d599621d84acac53141cb145663820a04dab30c6710d6900260f08008a54f09fc18148758a664a9c35f884f10e9160e2c185b2acbf0bec187813f2a3559761c3963a9a17180c685565b850e0c0ab2cd6510ad5595e812845b200d595621f8d42aca7042409b565186e20db4254564f86e219242b5564d833e187ab25c2e328d5592614182ccac8f0bc435a5645850651aab21c2e50d65590639487370cce0b9435a563f84ea192ab1ec43b26c958ee21d84a8ac7307542a756378ca61ba2b1ac0a3037158ce0e0896eac630164062561d895e5874254562fa706530c9da562d89c6069c258562b8d7e0504b14c6e928c7518c0b254518a2e5142b13c997082e267a57cc42508362be2b12c27f25d952be19594aeac4713fc03d8f7aa6eb0bb49ba53c9a7920e12a9cc75115a91f8e1a086810fc654e2b10c19d09bd587e28c8498ac3b047c229561b89c2136c0a79388a60b1d649828804ac2b143c27052bba5762252b09c155029a114a092c125059d4ac695880b4abd71604af548a7837e0c444535611909e1feaa8fc0e108a506360a095032a3d05ae426938282d305a40c6816aa657140470b932b02d500fe9ee803f04a52c8e16c8b2295032a7416b8a80abff11ec15c8635187157f64c689852bc710744c555d3a542470c30791c09d2f)) (q (ReplayFast.packedGroup 6 0x211441b8835086210ac68a4e0ba9ba37163b988372b1a10c46da4dc19b723576ac697ad2bc9347e2df85c109b533ae6758df49a0f34942184c2588ae3094af2847d1082386c6114c1388e6304a418c5c10ad5205e40b8e07042a30b4299852f0d3a11ac25d88410ee656346e08831072e30aa418cc2d0a6614bc40b8e0708d61a7425d8843113a08544208837086237f44259407090a32b4acc8d410f1620c410782911ab920c668f804e902f085461685330a5e5024656869d08e612ec42088372736501a10ac21507ba085440b8c2d1a0e20c41e28dd890630f641d48dfd0ade381c6e284cf0aca3804656802b1c29205e61683dd07b208fc1e2881718ce20c46318d0788c633ae218883910865792418c56f0b2e133c2378e151c1600ac2408c30902f08fc1ee8c588f1b210c44e42159b4608fc62782151b06563440b88351a0e10ae29a852f0c2602b42154215847e313c6168d070a6a14bc30980ad085608cc11e878d106233ac6b28c930f82032c10a4e138a6a14c4299852f17c60e1c5d8478d804e14d42978233047a341c6758d650c2602b402e815b08561e3403e4215842a0a6c69742158c6a5e5c17b8279198e085415b82451c2521ee29a852f01620834215887b0b515796299852f2bc95376299852f1082579252dc57b2b1a1a743b98a5aa737115c23e84311bf934d62888d349aaf14cc297869d0976115c239845d1926355c6c94e1b906e10c270ac5330a5e11bc34e83752c1a12ea68fc0b11a3d382e29a85310a662e74a6e8bc49c0312049cd4dc59c0e31c46ec958b1bf910c629885330c6610c26d4c067003d31de032801e985b30b4bcf8da8985b31dc1cd8c2d0a6a14cc2979407072a115c6e28cb1897a00c44208773070131debce8cb118ee38046eec5330a5e117c25e97a91a4b20dc4204c779c2a0dac299852f1a4a5ebc63b940708ae11f470583df078e12f470d8ddd108a1704ac9932500ce20d422084392f415ebe1f097231c155e8629a85330a5e10ac05280851a6a5e845f557ad908e2062bd5c06100ce4b1aac6c5350a665632bd4c5310a6603542194d258c263492bd3c485280d037e06f801eaf4b1da42a357a38d0e4d92bd0d4df003d5e76bcf8da92f4231dca048e0b07be5e72bd0d79f1b520f84a048e0a90f720d443d579f87ba31dc1ed979d847e386abcdc63704f55e663b08358af2f0bdc1238214ac0b17bc27d841d2c095e563aa8384af271b842b985dea60b071c982579186921a243a1578f8bc615aaaecc0712bb15586ab08548af1b07542a4578b8d1e12ba3f5c13f05fa1facab2551b827e546c17e5789813a07e2bc3d2d52efe0efabc2c50909e22942bc1c6450c821d0abc0c68b0e861914258577f81324a42bbec58903f15dee31d86390e85320631a80d71902579c21a568792a60114b43577997de0c345ac54f18606039c36a86cf0899333ea1c876929e2333abbbc5f503ca0932341c6850d0615aa01bc76705de00dabbac5ef0842186aa07c1c3011a1d5c2f78421281d5dce34994c52a165dc61718124aedf0baca2e576d8d0e5dae1c393452ed306bc20957678b6257c2357c6ad0d5e165c16993490e1217ac2e88898ade309bcb7853178b5e4c9a383c75b0e0d4a2e1c395308f9b167c3a7808b262e1f349454d539aa631141ee8d48aecb120ca0340518d0e12ba027c0510002013abb1c5770a8618d4afd4ccf812a333abb0c7650a8d5d7ebad8a73131a098c54e56c7a28611a488e55b7ab6e5b1abaec58f0e855d6ebad826f04ca25f2badca6904ce260abacc7650a995d5e00f93d900720962a2aca9f131e09bc56a40b383865154059543f884250fa89ed13d223211947e3513ba22e44ec2328fc4aeab17241dd57538a3e1c3aba8c7310e4a189aba7c5ad264d5d36392872f0d615d2e94a9104ae9319c4ba3c3370e1d5d1639887250c553196632817c81f30754079c76525b1001607c800501e5310e2af85bf269216ca4c2cc4308322614b2a8aacac0b1d540e09604ae870eac2f787490bb613c435f8615112e1fdc41784cd2e83064c200573f93f2282413289feae7b082c100905a93fb0c344fe573b82ba05847dc4f7786da3dda59eca2d167a0c3c5b84b4393fe2a841878a8694c30c345304a25944a2d0ab82c7550e962e5a47fd70511fd5ce60fe820b20d95cde0fe820b20fd572e01195caa5df15cc9775497804e525aa11c26728454fb611193ec8fc31d443f056658d165992b4ac74f2d2958563649614ad131b14b4456498d1a5922a71c6d529c558ee345963a8a9707542a55401804a5002b2ac765284d59163469644ac7b1b34b2a431f8d9e0c7aa28c6c928a156fe345963c824b1a4c092550b8b2656fa323c11f0c8d4c66306950aa5b7068c96d47b783c21eda79ec3e307923cf27bbc58b0ad53d6e98c8f7707b60f8c1e48f5aae6b5cd4b9b83db07c63ce2b9bcf3f07d2468ab9ad1c323560f747a35733a1e643bc1ee8f10ae631a843519146ae0f5c1c23784711f955c362e283ba9eef3ddc1e583dd24513dde7b283c51eed5b9617b934eab9b5b949b953d3825206e297dc0592e192506ae689411885409e97d93d308e2116c813570b80725c2ab97c7310e6e12c4b96c1a709bd5cae2338f5ea7db0544b614e978aee00ac23d93ed0cc125061358941082e25721f3c3e107ce) (q (ReplayFast.packedGroup 6 0x365c2678d92894b14d42978c2d03f631ac1d3839f0b0e14cc5d4838f1b3a2e7c6e784a5177a194c5dd88b785e204da252cdcf0a6a14bc0fd8c6b074e0e7c2c38533175224fc70584450ad6128c252852d0266068c0e888b69b9f14d4297893f18d60e7c1d385870a662ea40fd8e0b09461294616838f1b3a1b44709815309c238545de8e1b1b9d4b6e29a852d0a5e04e497b81a3116f273445b92ad884e2ee270dc75b2c8d385627280e90a6a14bc5cf8533175206540c88653177616c45dc8aa9020a0bc452092f7265227345b5826d0622535a44cc26b1131384e29a852f127e31ac1cf8533175207ec7058447071e007a705c5350a5e07ec63583a7073e161c2998ba9071e24fc700c6d109c6374e0a98dc5829e007a6cec52f0a6a24fc3688533175210e424884971a9e144c6ce84e32d26054c00f4d9d8a6a14bc2898bbd09ca367429a852f127e03fa6cec52f0a6a24fc36885331752353c52080e9087206441dc856b0856192c13a82872cbe2d2a635c5350a5e24fc2998ba903f6036c6e28dd3198e0e646ce8ceb07b60f7470795b318d5374e61680db03f6371429a852f173e2cdc1cc85350a5e2e7c2998ba9023630b40fd8dc5073a14cc2978535175212bc02893ad0e5e2eec3298bbd1b9f20cc2d94dc58a6a14bc49f853317520e5c67cd407198f10e4b1d953f09561cbc34781a7255a15ac1dc84e297ef342c2068413076606bcbc5856a97cb069c0d78cf909c52af60d4840709c507ee29a85310a6614bc0fd8abd17c62ec47098bb3895612a40d7873708252af62988533157a2ecc07c8be6976714cc2988aa7157a2fa46168653178a10ee299853117d2560499f8b7d2a6a5e1421d4af781e61a1cb364abd83f64d943939580842b178431541fb8a6214cc0fd8215157a2a9c5f44abd83f64cfc2998531042a2df406d8c2d0e420644ac087650ed22f9c5f28653178a54d45288311157a139436f85492dde076413789de957b14cc10a8531185a07ecac0876517ce194c5e2933f16fa10ee29985312a6a2944188876917ca1c6c0c885db290a09ac55e421583f62fdc6168cc7070e10ec57b80f904292bde0fd8aa78ebe560221dcc2d03f62fdc66383870a6a14c421d8bb70a971d7c2a5443b8a6a30b40fd8bf7198e0e1c2989535147e4cfc5b48311154e07644e581a10876128c1b881950e2e109c03d8509176633cc3b485f904c64b6ca0b8af6954f14d41c385312a6a28fc99f8b690e3606442a4854f1c1a13945d98bb70bb60c44a42826b154d331e66381d50a92153c079847d0b660e72663c1d501e64b6439387290ebe12bcbb4821497ef2fdc96c8729279e15842af85350a6214cc5d384550712006c1e0840c97ef14d42988533033e06849d68ba7173b0e243018412842b14d4298821517392cde2378d9c83f714bc2988535176214cc5f183711c2607ec5e7843d2cba1034209806b106907ee29785310a6a2ec47099531161a14cc5f188c1166e30b422b8dc517ee109c4f4809708261cdc25781fb280e2b1c0f2846f198d371622b8e130a6a14c42978bb10a662f8c2fd9359081a5db40d7806b07822fe49a285c90b82194c3938bfb27721c2419c85229b83103420787371b7306bc2584dad881a103c39881a909c5360e299852f17d614cc29796971aaf109c4f04d4b8d92138a699c40d081e1cc4a7e4d2f89b6137439895049a2f0554a394c418a6a14cc6204c978ebe325a68acd8907b2373a683c3c5078e365a675cdd3078a3672650c9d5084e2f2210ac5350a62085264bc50f2d565852649d62d08191b4636686d10ad5319e2fd92c698c7176c7034c5993c2109c5f54c53812e104a620cb9b175a194c5d74c3190760e02612c9e70ca6279252dc06f0781205e39b840509611216403883708f610c42428dfc88571614345856a842b2ed43298bb681b730b406d83db0c1a15bc10a83c908560f7c40b8a5b1b0636b423e8376902f15bc52d8db88857085461680db07b630c46128817085530962358e0a842b30b406d83db042a30c461283df085530c6299852f1b261a7422e8d070975309610a881690f7019c0424817985a205c239845d2812328240bcc2d0d3a036c306856f2bca211c421887d113a16842ab865c885737d422e8cea842b036c30683c9185a1a741ed856f07be0f8c10a8d891b2e313c267958b0aca355c70088471086324c43e889d08e61684acc85571a5e52641488d4a842b036c1ef8c2d0d3a18342b79407072e11f4612887b1a2d036e10a88170856501c616845701b611f4af28841106e10c4242c23f18c5036e616845701b60e5c6e0836b0d3a579442088430ee6371444e958d090a314c64b95991a6603943248c311a2a10e4ac983c71b5930c6685840d0826019c41ac09f003d036e22b836b185a1a74af28841106e10c4618849518c6371441a8d1f18820e2c1c4856b0d9a4c4426d80db00de007a620cd15264a136c26e872f034e12b2618cc2d08ae579442087732b1a210c44e869d06d6165c2428e1518ce30c4629959918820f1c3248c590b8215ac1c683891a2938561b583a5106a110421f84391a2a0e2c68597ab003d345629a85330a5e2eb4bb08ba8906b14d429895931c26151c39487652ac22ed2215c215185a501c22b95e51a2a211441a842b07c2345a68ad40708ae30b423e95e51082) (ReplayFast.packedGroup 6 0x65c29782bb14a6346406d867105e22fbc283829906a20c441ac8b7e86a3065cac08d190a5e14cc15d8a5301b619c45f785070532115c2958d72853314cc29780db0ce22fbc326871b0e2e0c2414c86e927ae22fc599880306a20ca45bf435183221c5c299852f06a20b5455f42bbab0214bc0cb85331a32254c06d86710cce041401b8d0b16fe0aec19a81c90a6214bc2998be3029606146468cc308e23592243c5030dd10aee299852f12a614c45f183092ef252ec112868325f9065e0cb81a1035e0aec24392d90a6214bc5fc84af8d0e4d12243c2bb032e028404b81af0342115c06d864d0e3e14c40c887170a5e1a5c25789e9161a0e1c9a28bb30c72135c24386770b2e04d440982d3170e1a941318b5c89af501c1ce44afa9a6065a205c3dd18e10aee0cb840b095e135c258840d07661a3c15d80da915f22bc3524a4386de2fda26bc40b032e12bc5d984b18e5e128c55e44af836a06bc2968743070e12c426b840c8817065c0d78737081612ba515ca2b1485291e4c58427159d29162968a2b106a1d0c2698a439b2e0f6c703483598160f6c6074199a58e20d42fd96c5033128ae1ec83df1b45261606d852d0f9f5dec33b43918c060e44209419781b6065c17a87cf0c7a20c61c38bb28f9f1cdc22b83872c391abe1b78830832f065c17ac38708250aee1b7863d0ad50a8e6d1845b08d237f42678e06832f036c0cb863d0e6e594468541fb906a06666ec83c51b45065e39b8bb3095a10145f240db8546560417a82a303f61c9c392965101b615240ce819f09c2137c9d684af071e31aa06dc1fb05460bd439386cd0d5e1d7c3b48765267e036c29a819716ca2e945d18ba10bb62264551419783f60a8c28884e50d5e1d7c3b487650e4a4cfc61687210a6a06540cb81990e2e28ac4c285db07c618445b88bc3148a33cc184830b169a0554181827f297635a413a8b2b04262bec16b82bb0f9e092a4c2c535185a0a8c3b2875f0d5e1da4515933f01b626145b88bc3155e2266390819105b622624c2c535185a0a8c3b2875f0d5e07ec3b48a2b084e144499f80db0e4206443298b6f14860c444c2826b2ddd28ae5e08653177d20d61e483db1b111b362869523033e1522357c2f5094b1ca4393976a890b15841c88bf685eb0a8c0fd8c2d0a6a14cc24284a50e521d943b4875f175a2fd45f884270bb627940ec82f50a92133c65b850d145637f2252d5810545121615181fb185a14d429986af090a194c252854725b2143c0d08baf0d9a4b1a252cc2d090a194c35782a303f614d429987690ebe2ebc25282f50d9b56446c94485854607ec29a8533090a2e6c28685470a921da40ec8bab084e2722242c6af054607ec242850d2cee151c2a49509033a06841d9931128b6104a242c1fb05461abc99f80db185a1c6c0ca81910e2e14cc5b995810ed21d7c5e48bcd084e176c4ea809703b20bd42098549099e32dc27285111c1e291c1ca83990622368c615946328020f7424246af8d2e0a8c0fd8c2d0a661ca42a394270a1e143462085fb1942129634b8653184a0dfe2138bf2854707ec06d8c2d0a6614bc252837f0d9a2cdc6c9883506e230641c383890da2304c96385fb1a162fac1518bed0ca62fbc97d84271b9d0a8e1c385330a5e17ec5f587290e6e364c9668b090d6a2afca8582612e0e14cc29785fb17d62c2455f82610e7e14b40c8964105de0a8c5998b7f29c6079435797791989304e60984a50136306441a83710716037a609c1fb094a20d41b880971b9e1b3460c8c2d01b60dfc59b8399182602c4b834c19894a30b40fd837f0d9a364c206840f0e6e17ec0d793451b0520d661681fb06fe1b346c984a51b5a30b40fd837f0d9a364c252836d07160e2470046cd86fe12940fd85330a5e20d4366836d070e0e2c1c48bc70da2124424b8abd09ca144c28a80e917de294c60c83b501fd3066299852f0322345c9638b590e6e342cb1f965e8d9b20d425281fb0a6614bc5d98bc70d9a0ed46bd46cd83f612941bf839f0a5e14cc5d98953092e306c3668c1908264d6439b8beb0c96109c06e805513c13066299852f12a6306260dcd0b081a104c1da8c19813e03fa41ac37f094a07ec29685330a5e0dc441a839f1b3a2f1c220843f1a16103420983b509b206840da94ec906b0dc41bf84a503f6036c299852f070e0e2c1c48bc7087e342c2b583b3258e06840d7809b19d60e64b438c1b078a30621bfc4a503f614cc297836b2b220dfc41a838707162f1c220843f003e342c1da809b258d20d61b585330a5e36745e38441087e11f46858d3308260ed441a437f8a6614bc25280db03f65644616837f19520e5429a8cd5107210c46118cb11b693356299852f2b22210c25e4ca986d614cc29783a51bf237741c3838b071232a45e386d1091634bc26f83b51b890dfe29a8533072e0e6ca988dbd1bf210c441c881506fe4be42bc945919a9382e394840c9b9f14cc29789e1070e36762228bf6894b14d4297893f0a662ea40fd80db094a3674a038439198e0e341ca86d11bf2136c6ee848b1951367625285350a5e24fc2998ba903f6036c6ce8b9f0872331c1c7838d072a1b446fc8ddd1952502426f806f1b893676ac884a498d7111c222856b0772007a252cc6b0a6614bc29a8ba903f630b41d3839f0b0e0e3c6ce8b9f094a364e237846b08ba))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc1bf819912a6075ca8483b30ad622f45f5872501b6121445d814b1a86042c24181850306090451544858332036c0cb83910a6614bc1bf895303ae54241d9856b117a2fac5f7876b16fe294c2848311055e35ca1bfc533072214bc4a981d70332065c394872501b6122423f837f076615ac1c881970e5214cc297838908260e7404b85ad18b110ee28686768723075c0cb875f0ed21c9406d83910a1a54242a483b3033a17a426f848314550e460cb875f0eca0e4214cc311063d075e0cb82990ebe075c252843a83af065c14c875f03ae1a5c1c8c1990cee036a14cc1970a6214bc29984a517c5075e0cb81d70a6214cc2978be30eca2f9a0ebc4a5032d06660cb81990eda1d7c3b2829901b618fc393864d0e3614c40c887170a66075c5f48b7d17ce5e342728391063e0b4c16b946b16610e46298853306120c441868a5111ba2d5a18fc6e9290630120ccc52f053214c40cb87270e52036c31e853303322f8a14cc0db0c7a065c39287270a6614bc14c84df1a86069c18f8391095a2f1c52985051bea117c22d8ca5257a365a1c8c1970e4a036c31e829906a3137c0ce8548863f19b406d429981b619b40cb80db0df21c9438d81910e2e14cc29781d706a214ac14c8bef178e19343b1876b17da2dfc18f9779090e22fc4018c0505ae5914599437f881a2af496342998a6614bc5f58bef178e18f42b295d50bd2176c14c84e286a3075c0cb80db0df2139431e85650e52065438b85330ed21db428885e906a254c42068413012e2c2c1bf8391170229544f18311081301ec679439181b614cc21385db053227521bfc37f13cd0d460cb80db0a8a18f42b4872d0e521c942968abd258e13541da92a903710a661518dfd257a117c65641d7832e036c31e87290e4e06661c38db90825065e06d8199053218f40cb83871b81065e0cb81d706a2066214cc199032e0e44296829887230dc41b7836d19250a66685848517ee1b442b583b3258e06d42588742832f075c0cc8299032e036c298852f0e022f3a0ebc199070e066406d81d70c7a2eca0ebc531053214bc0eb895b0332065c5e78d0b082606bc1c880db17665e2c24186af14550e4614c852f0a62075c4ad819901b60e446e0840d0c7a342a1c8c3870331075e0cc81d7070e34ca0ebc19901b614b40eb81b50812101cbbd8a4283af06640eb873105e9075e0cc839106de036c29681d7070e104cb9784d90f9d075e31e84df034e06ac40b977a83330a640cb80db0a6214cc2978be312a62f1c0eb819917de19a43648d0b2a0e0ecc2b588990a5e14cc14c8953032e2f1c06d819917de19a42988be303ae1b246859507076615ac29681a9036a101c26f8d7509060e720ccc2990a6614bc38f8beb0dae075c0cb8bc70a622f8c06d842713c2025c5228d2f09060662522c299032e14bc2998bc703ae1c7c5228beb0bb622f436b89530a622f8c06d852d076610142f48c0f2ef615aa522c52f0a662fac21389e1012e176c36b853117c6036cb4b841307661cc42f48a2b1c0e120c2848d4314a522f629785330c06109c4f0838918a51c7e0eb8197053214bc2998bc712a614c45f1871f14a658f40a587cf021622ec19a8184917717ec0d088998712104a3e7c6d10ad60ecc270471f81b6075c14c852f0a6614c45f1871f055e14246b941d7832e0a642978533178e14c45f180db0a2614545f78a5303ae1c7e1848311061e2dfc5ac81550daa0c0c149835883af036c14c81970a5e14cc5e3853117c6144c28a81d70cda294c5f7848909ca193438d819503221c5c37488bd0f5a55940b389e107ba0f8c1e58e05266a368c6c485870d5d075e14c85330a5e065c5e3853117c6144c5f780db091213944a9864d0e361c5c5f585db084e1b9c4f088bb012e22a40cc83b3157e075c68c86650d06342c65b8a4483af1c7c38b85330a5e167c352889905a6075c5bf42998a8e1f3c14c850d0a9610ea14cc7cf032e14cc14c8bc9084e509c4ea429981b617ec29981970f9e14c45e285470a1e14b455782992ef52abe2fd86770a9e16c40d0934709ae4b1c1c486ae8f9f4b640cf81a128891c0623f883086a3133c418429983464b620cbd58105321a5c0cb845701b614c4299852f17c60d4438087cf14a619dc4c2c63b0c7a350a3e7c5330a5e2fbc22b852d0a0e30344c285fb0f9d2616299852f17de2facadd8c628e03065c1a882990d2e115c06d87012b6214ac29785330a5a0c7cadd85fb066a5dec60483452ef22dfa380c0db08ae0d4414c86970cee14aca0385310a5e14cc0cb8be301b618f431d958506a22fbc14c869708ae20d44c285fb17d6176c15143518a6214bc299819717c6115c06d852d0d921c041a885170dfe2abc57d92c7081a06d404b8abd2ef64e24ae894071eb52bee299852f01b61bfc22b870112a65bda557c5310a5e14cc0cb8be30766036c22b870106a21bfc36489530cd65bdc2b583770a6214bc2998be30a5a20d45228d750b1e18942098beb012e355a1a8c5310a5e14cc5f186c912a6115c296835107662abc52985051ae62c24aab8afa961335cc298852f0a662f8c364845708a213641818afb96b20c2c4098b7e955f1b240a58dff0c7a56a42b58d0b030a06840d1975d08251c0606d87030e02501c5154351ac3618f469742f382aa1b5418142bb85e60d6214cd5810a66) (ReplayFast.packedGroup 6 0x576412147178abe16ca380c5630b651b362b385e88d5f4b9420846659182542c09246178d120b322a2c281059114b60a3818084e715141398c2f1a5a313468286650a5a33a41a3834b0476358c17b8a668a8b09cc6178d2d189a3414332852d19d215146d08a210e6a0d1c396834b03fa352411d8d6305520bdc6d387090dc22b92139c6650a8a34145108075048609cc0fe82a11a9109ce3328ce90a8a3684682852d1baa1f243c48075144209cc60b8c11005e56aa139c66519d215146d08d050a5a37543e187bb144257ac6c087d10732366c307861704e519961a583472b46361c2a28da104620f5c62645458a8a0c2468281a303560d2c1a28233047e33a42968c4d0cca34b414d8c910302056c508834f05223522332cc4d061228841a381a303560d241a582f715b60ae46a482a7192206040ad8a0e8c2f02b46c64545847a358a296ca21048e33a2242c37311920f741ec8f8a888f595c238845f247110ee171945c881719c470d439185aa0dfe0f2903c86a35cec76f815f1e2507762be82b9040a169443b87b901960774006827a8557379c1558d3b2bea31a41f18e08855737441558e090792379a155c23f1bce0f2c63442a5893a55ea151c4232f2907ee0a780e683d707ac10c41d78296073c2888184839719942b54197869618143a141958396020c0c341918bf218b2079c2b1054a04d206dc0db01e6330c15141538c7a4d92079c153267e065c06d864d0e3614d4298819503221c5c29981d7174e2da41518351176e0aac96c80f30a9e1c9c1c880db2b760dfc0fd439188fe4d921bfc19707764ccc2e0840a86a3065c06d86ff03f64ccc20542ab839e28fc0ec89cb09ca0c4403d819885475e340a941d782a634d414c933f032e036c38d853503221c5c29981d70c7618f41518b67147a0aac28683508547036c31c81530d9a0a8a155cbaf17361934283831101f22eb4b22831f05ae2ca2151c0db0c7218f431d856502a60a640cb8af7095a069c0cf854f09c64c94add840a85331d7c287854683af036c0a981d503ad085628792dc83af4b642a480f30df210ea0a9c1970a6a14c4299852f17622ea449f8215071e374c29a852f032e036c1bf8533175208541c681d7072a29041c7839902a6046c14c84ad0c721a1c33b881316d624fc5cf853117621b4427184df0d5e4e9c15195530e060f6c5a5830b1ac90a66299852f0a6a065c5d480db06fe08541c681d714820e3c1cc8153023624fc296863d094615ac14c867725b60aac09981a327790a66299852f0a6a065c5d480db042a075c1cc811b0b621ab45dc92f7084e27320a9c5350a6214bc5d8893f0da214cc5d4871b03221c5c21c893f0c9a046c9b286871776054c26f84e5091a144c0998137177a074c169829916d5054e0a980ff10dd075e06d83910ce60e4406d86670a6a14bc0cb8b9f0a662ea41c886870a622ec449f8215071a1b441c7837f1482036c326871b032a064438b844701d212146e9867105e20a7c1588bbd2652075a242c0e9173e290449f864d025a374c35c8671053e0ac43b381d71779111e299852f0a6a065c5d4853117620e443439365088e08541c6893f0ad61b441c7837f1482036c326871b0e2e374c45b8059003e273455483b909c2139433882f1177a5d9c35c8bb90ece09b45b5929b062257da1c8c2150a6614bc29a819717520e3c49f85311762374c1c89407090a0e9a205c5450816368a242c1970a6a14c42978bb1127e14cc5d48215071a1b441c780db0a5a0e5c02c89cd090a18f422384a30cee15ac00f83b909c2109cad886f90e062ee441a97030e85121602c8215072e14cc2978535032e2ea45cf8531176224fc1c686d106fe036c26f84e326ca18e42b595b107720a8c04285448723065c29a85310a5e2ec449f8533175208541c686d1071e036c21c8391074e56fc9b280590e4e1cdc4e68dd309c61abc31292ac872312246e984de842b14bc0cb85350a662ea406d82150c7a18e425442158a5e065c29a893f0a662ea42988bb119f214bc0cb8535127e14cc5d485311762036c1ce83910236531402887270e6e331c2d982150ced0e4629a852f0a664f3c5d4437f8a6614bc29a819717520dfc2b0838d0e010dfe1bf85350a5e065c49f85331752036c2b5863d0c724d921bfc52f032e14d41c8853117620dfc28b8bbd0a2a139406d864d0e421c6c38b85650cee00dc5b58701090a0e9c2cb85b117722aa42ed826b0dce4d7c30b47018a6a14bc0cb80db0a622ec41bf85170a2a19dc2998ba90cd31a1ca6244858a6a14bc0cb8399090a01644e644858aca14d429781970a622ec41bf851501b6109c5dc85f7090a18b22a2c3e307b6313a26ac11b09630724099437f86fe0e4629a852f032e24fc2998ba90a622ec4a038d4f198e0e34368437f81b6065c29a85310a5e2ec44c2814b127e14cc5d4839114560dfc25882b1253e4eb2258c1c903050e4606d81970a6a14c42978bb1130a052c1c84487853a0c0a1c8c5350a5e065c49f8531176228ac683837f0abe4c9468a437f8da21abc2704199aa061ba20cbc197094a06620ebd629060628920ccc533072214bc4a981d70332065c39480db06fe12145f5842713c2025caaf44858ec61d7433b437f8a6614bc1c8895303ae06640cb837f2a120ecc2b588bd17d61d740cb83910a66)) (q (ReplayFast.packedGroup 6 0x4ea409a89ef034212dc12c8c1b13c530b6612836d185a540407e8115275204d45c781a1096e096460d8b80985b1cdc39486010b16181cb4e8c2d2b022e3a616c4b92cb22dda615c25f04ba2702611c9a104d22bba5f7c27100b200ec5f78c232ebe309619495589847308c39b87290c02162c303969d184a56045674c258972596455b4c2386da540407e8115275204d456781a1096e09645608c1b88220a049764bef96320b241cc8bee983304149784bef8c522fbc5e291c097df18a42b8869d047e2fbc1ee8f4905660a747718be51e492fbe2b891c505660a745f78fe2982f106c55444ad86564de2048c36d071a0e1c2b5868b181a12b4048801f088a304ea3e8072981b0db41c6811f1819304657c9626981f11bc8e84c0d895a11242b54bb9977247022cdc36d0b26166c2084c0b8eba18b2604cbf307b647045fbc20120b92fce8e7820120c52fc61948a3c9787260c16b897e85931a8c1644baf848a542a164c39905921a8458c8397053a49ec5d783db047e474a164cb1907320b248c083db07ba464c11f8f3285932c641cc82c90d422f0c5fb8bf3056e0ae42088bf097ef3fdc157903097e7034c23893b70aa630e25f8d06d055e2fca5e1c6a105660ab490a42c987320c241a782c917e22f0c0fe8bcf17e71a848434bc387323564074817d00760db402c955901fa049c09586a11306007cb408bc324f52fc615982c8894f1c9c39b862c85930d3c1848b1904e20e6401d82b5179e0b245d984a71f392ece069802b08e203d49db879b0aa615d40658c3904fa0ae417b907f1766421411c9038963309c41cb839900762c648d486a124860a74157916723be2f3c1a790730592129e0fe82b9094e29ea58cc3970d461a748d6829d179e2c6259dc2f7190e086a58cc3970d461a748d682712e7a0e5c1cc803b06da0acc1578fdf1632466459d823104663ce4314815b14112cee8cc905b2296429412382f716760bfc3e992f496772a3498d8a6696330e5c8cc914b073200ec1b68147143a08c417f90a505ee08fc3148a8c943b00ec1b681c90a59129ebcc835906ae4de4392876b033a28741818b19061e2cea164c36d05920b2c0d792ab0e6e163c31c84a70ad60edc9634bcf86da164c208950b1762087c11092ab0b3759242b54271872e0e64138859b24621a8c8d1459b84e20e645e7859b0d3a1a8c8e282b3053a5a845f7d14d17cb11c49f44bcf84e20e648e086a124f60acc14e901d230211c406993b70aa630e415b82b9082241fa138c6110c260e5c1cc82712542474c92082b3053a40bc949847101a64edc2a98c39056e0ae4208908484e3184c1cb839904e246a43098bc5847e2ee61ee8f4484e3184c1cb83990d4208fc5d78399072e2ee435086130c1608cc11f8bb1047a2f1485c90731ec6477c8b38247015a0d3c1389796978b08fc1ec83c507ba3e247ba8f8f0dfe32da5e1c0ad1f1e0acc7784bb98d42184c0fe8233047e2ebc5d88bb7a0e62ece1ee8f029763542c208941525da4f725d7c29d1f1e0f749214baba6e6540214bc2e103a60a5caac4ba78ed650125d0c5fb2d392e1e89c846f22252df6136960696bb0704276838496b31064ba14b578ec616c4a024b4d884e54725a5c1190c5d077631a81dc915722ac0024307844a1b4c1834b3784424c1a599c57d2bdd03c607883e907c64592357c6af27b901de22f807696630ab4121486d88fe2caa40ec24714e5195e1e085d32bb5134e2e484d30781174eaec94150779156e2699754857b07e49bf803d252103c607883e307d6156a008c49d0af60d9434e845d0c662cc4008800d057a20643b98815111621dc43685d30cad156e8bf94091fa503c61f180f10ab646041ca916e8ab715b41f583e3280e156c22b802722fe122459991848ab745f423e917e81e3501c22b83e301e211f42ad881d22fa0354598c6330af615cc24e869d086a20e441b87751136577a40ed17d00ee46041cd8e7e8ab7501c078848907c64612078c3e307d645fa03bc0d506d2009c018849d1662156c2ab82bd103a19fc3c5801301e201dc0244b3181aa009c018849d086a2cc441f4433806212742194b338d3a1372219cc3108652cc633f878b01e201ec0244b2b8c7a133c2294b29ac8a0b8c9eb867705692c36344976e961704fc1878166831b13d40c64b09961226441378aa0961309ac13689c495f7091c6ea4af78aca114a56dc53b296d2afe3a4936e831f0eac36181432706290c429818f105a100255ec4991b32125a26ec63301aa31ea0a7c14f08821372253c4a707252abe84590d905ee43b252ac31d1ad102de05b818f0179294e211947894a311b42358fca8ca3068c0d881328baf19442eb86e6948b1d340a084f519e5290e1c294db099929061e792c2947f1d9c15d4a3d8ed60d62515c6cf2cb5279e212922493ab0cc4bcc49cb8e925a8a4c2c429283a4d5a46ec0a12f06547a45fc26905b64c0245ec26d03ca022c2f8824d28f602ea13cc63505ee09e245dc6710d6d1f3e3e78f911ece0f6c7c04899a23a3c8c1ee9138906b0f841ef8f64902f035cbcd47d19dfa3c041e28efe8f9f1f3c1ee83e924f91f3e92283e324691f0e3e183dd07d249e23e1d24107c648c2167c7372e160b3a1c8c25d07211eee1ed84848e6b15d42b8857725111c8622d846f1f0d1c7e38b85e88e37) (q (ReplayFast.packedGroup 6 0x183c1b6803b003e1f442b885c10afa168c43b85a50f821ee459b869d08e221b47d682b3219921b61cb8bb3178920763e184850c1e17043e885710b52169443b87b90f820db401d801f072e116c238881d10da019443f8b3705663eb243fc2b31f3521b67ad83e9119221b47bc481d8fa21f0c242860f0b8215c42d485a508de21dc3dc87c1072e420c59b90cd17661f3a2d2c87f0f8a21dc3dc848506da00ec00f87c30fa215c42e083e906ea0f3c2d2930b1ede4b1403882471e1516961b6803b003e36a403290792186091c962448586da00ec00f87c30fa215c42e08399103a42042be8b2b176e169443b887f0f821f1457d8484976f1a8c34e95d3055249f2595c7c3103a42042be87d10ae217042d1887f0f8a2edc242c5711efe00a41e8837524ba121422b845b08de49c4595927c976f1f0c2e0881d210215f43e885710b4621dc3e0836d0076007c57dcda900ca49745fe90ca903b0db401d87d1103a0f747828da9078a41f240ec7c30c260db401d801f0fa20e6431485c1072e0f7457d8da900ca4e0430983c5103a431257dcf5b00e201ac787825310391f461cb803b06da2bec3e890bb17662f1400f47d1872e2bec83a82470f8648cc30983990c52170401d836d003e1f445394bb380760db463b4b37848e16e4690800b04312bee3e185c10c1e15b45d9857d0b4621dc3e0839700760db400f805b15f636a403292c1176e0f245dc8b36976f48845fe90b695f7183c2b6857d0b4621dc3e08bb71eba2bec5e290b6976f016c5db8bc580e23d6a5dbc60f0ada15f42d188770f822edc1f18f091773091c10c4bb78b720f8c7844bb3872e00ec1b69071079241bc6d487d4966f00ec1b68da9003e019485a47d587c63bf23e1c03b06da007c3e887c30b820164612975a8fa34f6410f82528f8701641b6803b003e0e6431485c1072e1f5459b87c30fa23df259bc0652702019c5398df7143b0f6c5db47d58c5249e4842898d015a3e340329381103a434a3e8c7c307b63d8a2e0c5c1072e0e643e88bb9178a1f54920908503fa2fcc15382a905420a4481792892426464c0158cfa8fab0e5c2e0839917721f5450e8b3707b649ec15491c0966f30240fe9087166e41b414e8bb320a5302615082af210e07f48e84a1d87320e5c2e087d117721f545e28a1d181207f41ed907e943b0a9c150829107b6480480e91810dc200ac31a8c748fab2f1450e907303fa46a415382a1052240148ef91670dc21f5417b90b90f8608c47b14bc5978a15d42b98a1c978b4904842873503fa0aa45f94bb98b820e5c1008bb90ada15c483a4bb98b8208045dc820b07320e5c5e28a1d181e31341ed9082989b17041058399072e2ee45e28a1d05523022607d063055242225e2c69d0402082c5e2907520c60a9c1488f9f2a1a41525e2c20104162f1460483db054e41ac7cd8bef8dc23a5a5e2c2012e7a41c483382a705220f8c3708f99209e3bf43ea82f7046240da5dcc20b0b820e5c1cc82a118125cf25dbc3c9244d1f463e8846f0fa22edc83993d1054e5cf25dbc1fd040246a4153847320091f463e88a1d943a07f410091a90552490a50ed07320ee0aa4b9e47d18fa211c459b820b143a41941538fa0943b0acc1548f948fa307f41008bb68b830e5c1cc85c10fa208fc50e81fd04022edc8d482a7055240142399242976f2edc2378bb9055211c47f34bb988e240c25dbc2a70566303a50eca1d20e611c42378b379f3a0acc8434a1d84162ee415382a927a23c1c1ee90768fa308cc11e823f178a082c100907120ba0a9c2388f9a8b830e5c1cc8233047a08fc2e08bc504160804838905d1e0200a41548291210652d482845c1807608cc608823f047a0e5c1cc8bb7040217046128c4f0bce2e8431687250ed21d8c62c82a705520a4450e8301166e2fbc6268499092e1f44267852697df08041cb8bef18d12cde1008c63166e0f74634c69d20ed318e531906707ba3bea62cc20b072e0e645dccbb92e79313e01d82331822309402c859a8b8300ec1198c11176e080411f8397189e17043e8c7d107ba0f2c8374c4f847e08cc01d8c250122313a612c2ed18490246b338deb0121313e1648c4098230db412a941504a62c6439b969d181a4f625e2d2311efa41fc90090c903fa470415382a90522407493d918102b65e5ca7c8542976f30441cb8399047e2f140fe8bb6978b2f148d44c4d960a09745bc4c11847e08f41cb82a70552287402c82ed05e2166c2f185e718223106620825f04ba26e2620cae904d22662608c59b2c720db499e84970592149c21f856b0712304412f825d137626fc25b89c2987314ac2938c31899e125a616d5430a5530aeb49852697df08fc5f74c2388362daa5f7c2710732016409682e308222fbc23884b908de4f0c4df838716d6106c154902097df0aa4150829104662fbc1ee8c230d3a08048414c23a4f640748c08c1b8aee56b25f7cb371e1a3bc47998f551f1e00acb724b378d3a08047834b198aca2cda458c2332879166e4588c2b18450b261b6838d2b7e15aa138c399007609c458c82c900b22fbc60d86290bc6166ca85823f17732ee4100905d07ba3be22cdc36d0bfa540407e8115026a166c0d08258983730946158c23185a09a460d87370e5218042c586072d3a30c425c958113dd30c6b2c89d898370db4a8080fd022a) (ReplayFast.packedGroup 6 0x1c541f883ed00f2179c49c85210e96554435f845710ba217c414884d11420ffc20084c70dce15fc2f986330aee4eea38ac821104a20a44318715080105ae60889271926139446a81c508361c8c046816b19420e1464b885c99431d143a893f70b6224da64bcc11124e0eac414884d08024e0c38c891d10b60874b4f88e682d723540e28c11124e106c391801d010a05ac9794c939822324c493416b89d2304449387450e4a0e14b74885d02d62472649c8d5083600741b7954f125a2a5c47380852c45324654b892c8e471c8c47b4c8d895624aa643c8d5003a0dbca1d8c9711ce0214496807b2da114462888a9698f72f144954c71861e559a391cb5f126223541368c11124e17bc210808d008a1c8c49c8c71125a31ec497943b11ce06f41d580bb2836513263dc26d18e224b40e2875501764abc3cb8863112e4d5c30e84e509ce167c494893718eb19bcb3b4c7186de0dc4a2886c911ce136c272850f125e316603d88728e4724c41368c11124e17bc210853506da0dbc1b8874918e224b468b891d067e1b0463a8c590e4624dc63bc6790cf653144954c758e9231d2638c93104da30444938c5918e131d644985db0c3531c649889370b3e2d6262ccc1118b2249a608c607182131660228c5901f224ba635c91d0d7e345c4964c59811a10840e280bb255e218c9ab8caf1c2e13944968a9711cd30461b6836f01421052605c12d0d6d2f163439650974f0db41b88ba1823612aa562c5fb08192a5e0a5951486bf23a41af8a9695670dac1b788c286bf2a8c0d4835f1292052c4a3836d06de103caa7893a86bf020c55180750292247c0d488d726c624a41af836d06de50eca44840f129e252c49d830d287d0d7e1b6836f011602341af471181421c42551c1c9020a061254bc10503110d7e49d871112110ba61748689059a067c1af4a6f85d650d2521c4112a2521b60a18a428f030b94b12468b8df61bcc3a145c1adb614aa242c76b26e90e36bc18452859329bc4c842c7838213b49e44297823655ba11bc3e907a2375a071c50103824fd201dc03b046e0e643b180918c5a1cdc35882a92b2d00ee0488297007630440488237052e00ec1cc836d043e4aa400f80e301fa0b1a071c34b00762f1412c80e30e7a565c09781b8858f068465e4297858e334411bc05918b2302c04885c1090a17441b6829715aa0b24567933f2f1a075454e975f09ca4b643a987290ebe0964a8b825515ae06a4109821d046e2a34186878129922822164c03b090a02442e08c0b18b20a5c1648ad50ea226340e2804506f20db425b84b915822adc1c6838702365994555808d270e2b5c27e96af256217ac2fa807b14e62824a8b81c9028e5a92164c0910b82302c14b898d083e2aaca89886c852f02442e0848507320de4b1c82970d1658e44c582c9096e2622345c4850bce00ec04885c10ba20e6463581c50d16544c5d3931b2cfe087416484b7152e2b1454484fd0d820c349fa468b890a02442e0839900760b245d094870d16098cb384a6f94ee098c550468b896e29ba164c387071a178c2f3963906da0b24bc7868b26ca1114a3e852109722a8caa78ab298d7179cb1c85d106da2b4c3a38c6b14e2098c54d94870ed652bc39b8ba10bf24f9c5039365088a0c2403d81bd031a2b1a635c23326350a5e568898f038a17442128c6b174e0a5c98d8a9f15b21d6427e821d070a2a3c42f830d2da931ae4c78425038a29d4131808b0bce2a7c56c94870e9613f42f585fb1aa22ab2634d6812c69318e176955898b308fc2424c0b984a02446058485007608cc6084c0b8c160b1e04885c100b25d7a14bc5fd1815024662c841100760db41718091058e5522138c9f704d22e5a048cc59082202441cc803b06da0b8c14b93d704e25524253886698b3164c208950b090a0db404c9645017d0a5e171829703a6313e3939320916309ac4dc46af84d22e3a05fd3730ad6170c9484091807612141b6950b0d5e02fc458801f2a02087c303809127b92cae392864a91631214a8588b12a16121435787370c0e2caa05fc4112a1600ec1b69471023a02fa5b0c75b0d711abe2de85c3287902fe01d85932696006c04a834b017e334c0708657259a1aba530d68d14c2289c1888b6094c30c2c5304c09aa265a0c6044c4d9556107c5674c0f83421ca49484c09a5aa09523b2c76528a5198e331856a979f2f3c309959a979f48c43089240975703f409a448580b21212433d45510ce09b413589c290cf27d41348b94890b219c1cc862900760db41388c25090a4a3ca2a85c10b2610445e78b4b2c920a045d54485984a0e64314886706da1adc33382b3053a2f3c2e084852ebe04549b9825917fb068409a486790ce0b8c2084bb993b22ee455b487f90fe3fac2378ffa90ff11c423991e290cf219c118803b182221fa433c03b025204bc43f839706da2ecc10f801f10ce3d6c5f9d51325a92f1612c92cb0e6e4d94b4e48678696164c127934b01c2334c357886725992ee61348b76976f09b41378a9497670a841214b2b981a4f7257dd2952d3521fe1cc86292a16170402c887e958717347ad487f85da5d7a436cc252ebd207653a8267131d1f4625c84b315851f0e8d2845d23591696804846b2005168e238846f2065121624287d107b61f0c40e85a30d461a7482e82a92105168e40e87c3090a)))) (q (q (ReplayFast.packedGroup 6 0x352a071c8d502d624bc65281c50dce1394071808f12721d7403c89070bce08b449693b52c5e20a448e885d0d960c941c287090ea219c449b422d811e24e42f38079003a159c1b5836f06e2345c289822d1252090c38182ad204d05ae0478939031e05ac49346e781c6023c49c85e71565038e047893911aa0074042833b0bce038c494861b8a3e144633a870e81c70dbc047893928a224b407197a50c3624ba071c0e3126e023c49c851d097224ba071c08f1272179c03c890706d60dc4ba4867102f623dc12f93aa811f0dbc1b8808f11ce144449788f101c6561428a872f0dce24a2071c9cb192e038c2e8836b06de3d6a4e5c92d19523244288892f0e9601e448388d5038a0e1442e882913964ed449349cb831e272c07148f181c623c4648c511125e023c47384e509d63242654c511125e0db41b78ca511aa5a5cb394ca58852107c4988c71831e249a4e5c5db126123c62e88511125e023c4738079120e2a5c559892d00ea325c46a8cf50c3624c2373c4b31949186e1b7818f2a9e249a071c511125e038c498836b06da025449b83ff8b620e72071c0e30c1601e447840e38dae182c3668511125e31c42728c6b01c601e448385f10e96023c47383ff0c36223c45089cb0dce041c6574c97811e020c4734c718c161444497808f11ce1b5c54b892d09d631ac36680831565038e1b6836f083a038a635c079120e17c430588d511a20714214941e8a23023c47381cf0a9e023c47385110a361b5c49886cd0bb6272e494808f11ce0dac1b88447820a111a288c08f11ce144449684f1039e1b5c1b6836f0a9a522439489310d9a10342ed9253124e49d41fb92689187043464b43ff86de0dc43608c6a812b12dc5d3892a811f1b5c04a86cd1186023ca7488d4811f0dc41b788c30dae0254366818f124e0ffc68b891d00f2241c0478509037a01ec20d88210f564abc05c825f11ed230e36b80950d9a0db41b78ac518e102561b68095118631c44e58e05126131c649781c10e96142403c890706de0dc44939673070a217442f88290f5222849da94b3125a345c48e8b0b07ae31c2461c095125e07043a5850902ae1b5c00e836b06de0dc446a8085084a230c1c2852710be345c3d488211239272e03c890706da0dbc4e5409580f2241c1b6836f06e20254187891d1a2e0ffc493818f1262272ea11969711a90ffe496850900f2241c1d5934310a620b49da841b08322354a748930812b055c00e836b06de02544988f5b29d202120c7c36d06de2b1204ac079120e0db41b7942311aa0254071d697124d025603c8907284623542f887490a120dbc1b88535288e24b468b891d139622d41ff956880f3304403c8ca9031e4d7449388e7127214d465e89310bde1d2404a8cc5123a1b0428485db1396106445a80e32ad224bc1ffc3ff2caa24da662c095031e01e4654935d127232f44988c11124e239c1b783711a2e511c496409580f232a40c7935d1272239c04a8309061e2474a34821d04a61cc4180827f274932f66548079031e4d744738ccf125e50e41098939197a1fb4a0c891c997b01e49ae8ccf182259ca657c64d2765063e03c935d00f253840c74cad8a1e1c8a0c7c92f1822249c20b8ca911ce13fc03c8cad123a0dbc1b894d1126217bc3aa818f125a1b24271805929d532b697d946899534dec03c4ca5aca224aa627c4b712010cae19582ed26f10b0e16181f880f3309403c42e783a60b9c08c8c4f0599328639b8254992f0db41b884aa9927055c2934c87896e237a63dc4b711b531de1b583710216124a466c3cf24b11c8e1b783712bc11c56212841b127d17ce2f985070a0225222f9c8e909f223b203cc0790bfa1c8a1fcc21d04850d86a2694c310b501e603c892f2c721c8a0b5c8d50836321a03cc8d51822249c20d856906d60db41b78371038a324c2728079125a345c48e816b06c224e43a586c1070a217c3d488a10be60fe438a89371042239c28a89290cee194c37383cf243d208603d8b0a8e2b1c8c2d887231822249c64984e511aa106c0e2836112721d2c1c2885f114221741b8836f00f224b468b891d011a14d438a891318f60dc41b78d17123a0cfc089877b096604fc494851511cd1c5634487148be7324c27288d51822249c20d81c506c224e43a5838510be228442e837106de01e44968d17123a1c8c29a95690cf20ffc49b85f312561a0448985b10e2b1d8c38a85d127ed1c5636086e70c9a590a2f9c6792ca10ffe1b68c7686c30dc41b78079125a345c48e85391926139446a81c51822249c20d8723011a0d2c3ae8dff0d92144c473874309c624a403d813f033a069c1b089370ea24ac497f804501d204ca1b0c687096624aa0b5c079125a324c27288d5038a3044493841b011a00741b783710e2a05ac1f783610e960ffa1b0c8d51822249c20d8c9309ca02340e2871502d60fc42e883ef00f224b4391801d06de0dc41c2885f0f520d841ffc9391bfe144c042892908b63dc21b0c37106de345c48e84e51616239c28a958512521c949fb85b1097224da0b5cc11124e2354046841b038a324c272871500f224b41b5836f06e201d403d88e728a21454ac2893912521af43a5838510be22840b585d11eb505ae1b7837107da1b9c231925680f3324c27288d5038a14fc608892708361c8c04688cd06c2130c1d5816b0ba2) (ReplayFast.packedGroup 6 0x239428ec23d11cd08b6223879111ca111c25a8569045a24e446f88e700f656c4390422d845a116c2378471120e0acc28e490786de0dc480783d11dd914764898720845b111c3c88a3f011e055c1b58371118a2434185851d0ce2409c48382a7045a469228ec36f06e214723c8c36b06e20ab41579026888f2e9c4a296390f22111c47542bb85762e9c4a942bb929212d44af82bb12c22acc15782b305520a7459488b7147e246402c808f11fa0b5446d826921da0c444964ab3929212d44af836b06e2409c483892b055a16c451f895d11fa023c135913f0e0b11bc88a42bb9292239c25a895f0eb60dac1b783710dfe1c1481389070e420aec495808f0b62257447e826b224e0f4488a490d86120c4451f808e867b0cf41a18079121924fe2f785f1127e3044486491184de099c03c808f19a22442495c36b06da302c1d148e786d60db41b8892b1566239c1eb8c6b1ebd24ae1b68371157e24ac1e88f85093a3daa635c49d1eb1239e1b5836d06de0dc44734ab387d20f3c5594abf86d60db41b89239093a4872559c36d06de0dc47b4849d1ee1247620e85ef2a891b362a78447a87625641b5837112aa1b342ed84468f230db41b7963912aa24e446c8791127a382cac04791884224740de807b0f212476137826712391e462f7808d157e02e44ac8791195a20a44a883ab289923c6461893d16be016446c88fb083e0b549824165838212e44ab8a3f11e2023c0b2875911861ea449e885f070a107cb1888d89397254c4ac874706de0dc46498d17124204fc4f388d9127301645af414992b2254c3a589570392041c0c093b3034e21bc0a4864d026a016449082d305da236404781c5061a0c7a498c9550d9a176c940492d925a24c42598937896a257a498c92d0dae23a4484894c925f2584259894e925b28fc047830d125a12cc49788e8925b23b449181c9125924be0e4892e924f257c4a4810b0ce64eca484c4b71292258408381c90302069c0a4813512460bb4186808e87fb023c3ac81c712960a8c211885d10c620a442692af1126249c484893b289e0ff2484c08f038e252c151886311264abc3ac836b06da304407189092b6e235c2f8808b169a4c64b034927875624ec60880e31212235c5a683d726752396553892911ca253c25a80f912cd2396494836b06de239425a88e9039e153c49348e5925215a41b5837111ca23bc4a68677020a409a472c4cd12520dbc1b887650a5228fc68b808f061a2392497ca3f011e0c3448f892d820a54da495c36d06de0dc449549298a3224a2495d263093a4922494c36b06de58e4493c6cd1eb523561b583710ce60ec242dc7010739133626688d510b522f621488bc924b19d49d9491d80f2242a28ec51d124908b6116911492270dac1b7837124ca0f4491d490786d60db422d845d093a487a390c36b06e21c847af845d1ecd23de0ab836f06e2241c4a68a3f011e0c2c47b891e920f055c1b783710966257c51f808f061623dc49142c782ae13941b78371128a255c4a98a3f011e0b1c185892111ef345c29142c7947e023c3ac836b06da230c49e88f111ee25440a082c7083a0e742d8895491ef07041b783711a2e248409f8417279123c61b5837108be11c48ed48e7a446127490c48d587a223161b5836d06e22312468c36b06da0dbc1b8895b1a2e144c4918961061e133442d83d1118b476c24e91d491870db41b788c32d2e2362461d32d031e255242dc36d06e23d3424e8f50909f01ec67a482b92aa531c46c44cd86da0dbc1b891e5093a47d2264c079011e28fc48843fd899a132438c849d07f9207e1d59342901f345c48f416586de0dc49e681651242345c4a84165837e05040b247b1835a1d0a3c9c0d70eff0bdc13e92b9101d0ec608484968027004c40f83b08e270dc41b585668dcf0dbc1b889470e46545454b84db129e0674392854d0be5159e08484928a3b345c2944327821e10a4a48422d86120d3c04781958ece0d620b5c72f0e4a1ad20b3c75b2cc102563978708811f025404780e386da0dbcb4b408f82ce24b4047893902d6069c39185131252038c497836d06e212cc646416781c659cc493892f012a023c49c8079120e13a41d593b52c5e20ac414891d109e217411688e7064e05240ca851f02ce24a2116c85b0e262d720b3c36b06de48841b8845b24ad038e04a808f29c224e204ac08f1272038c4978095003a50ec04240e3811e24e40b38723125a025403a807901c624c448388d509d233d20b3c09500ea038c49888d500f2241c272816719ea24ba04ac8d5011e24e404a892f0ace1b9c28e822c8dcf01e407188d106d60dbca554567811e24e404a892f195a24b403c80e311a20dbc1b885671e2e131478d4567812a24bc0b3807901c6234478e4167811e24e4656892d0a6201e407188d11262241c46a808b0686139428e851911ce24a421381bd028202e43d887910f26230c997884d0f5224ac9b08167118a044c1098309123a5c84489409581c624c446a8079120e02542728cf511aa023c49c83710ace24b46ff822c8acf23542b384c300f2241c071893111aa13949ab885d265e4d84109853f011e24e4291877f298224722b3c08f1272147c116c07b11cd02560718931011e24e41b583710e462acc49685d118d6139c04a8929092219bc49b40e381c631c20b5c36f06e2)) (q (ReplayFast.packedGroup 6 0x64389408f82ca00641b58371096612dc04785671299023e0b284b3017a023c46a88e8811f0594259853f0032038c184890d147e023c18581db0eb608b448f86710d961c2a0edc16511aa24ba071c1db00320dc41b582bb0922193424980e9065e13b40a08cb90f52217c17381c106da038c1ff896481c75e549ab841d11c2038c4a1432f89da07043a5962a8577076c27682e703820594259853f125e0aec529894a85cf0594259801906da0dc411688f905e2059c4098689011e245416a91c7093a46c2116c01918e9076e0ed8165096600641b5836f06e212444a384db05e205aa0edc165096614fc00c836d06de0dc446a82f1128e1b9ca8a84db033a069c0d487a50e5e1cc49b480f300b25d9c20a8597147e235c4a5893b198225048ff416580320dac1b881650ace25120b2c0bd11d600642b4836f06e2115c0b2895303b607542a6808f2eb21d14392875f037e255c26d89590cee254418885070ca65c64b154165817a23ac00c836b06e213ec0a48165246e11bc159927e82cb02f447584fb029200641b5845b08ba0acc91f414980320dac1b8818e817b00641b58371152e052405e942502ca25444a2895309ce04140c7d0232006117c91b4165820a0064a128a9706d60dc40b284b32046256c217900108da48da0b2c0190292055c1af83390576052400c8a97128e50944a4892f09d600dc1fe40bd8292006405e8447020a0594bc6894882cb111c00c856906d60dc425a902712be4e8c33b4149803231da05ec0190ad20dac1b883b1128a254c9d1963912b219dc498407988b2400200cc079174e00640a480bd031e25740b2801d11fa24e446d80850d2e244449f833d0a660dbc1b8817f02e208b451f8919011e1a043ab81c305aa0d543fe87f90fbe21c4a8886bd04ea5614181895b0d86248a0c7c0bd174e006425984b7031e252c46a8962831f052403a84e506d60db421182e70a36158c19783a3008a0164439818e8ac724e403a84e5003a02140bf817b045a28fc04781c711965e541698869026e200c0228873119e2154469451b974e006425b89110a36063c66888cf04d6023a28dc14900b25bb41978cd1011e09ac04188e2865f02f438042e7829200740ab893901090aee1b5836d07fd063e03c8ba70a36006205ec93900f22e9c00c8149003a0dac1b68085017a05fc0bc94ad0a3e023c5af8045065e063c1ce85b105761c5463d952e857701e45d38019029201d427282e70576146e64388da857709a415d432f8eb21d344b042e780f22e9c00c8c4f11f90aee0e180b7255e218c3ff838506aa23f416d895e817b01e45d38019029201d4272801d06d60db4042817f02f252b404782bb1292235c0e38759088e10941c285b110c60e8c47c92af008a09a405e42bb80f22e9c00c836b06da12cc25a83ff12bd01e6b1c807902cb0dac1b6885a80f3052400e96550eca021200cc019011e05941988019011e05943b08079029200749aa808482cb01e40b28019011e052403a82bb05ce0294415895312b21d2c47581c109ca0dbc1b885270bb6345ca32892085cf01e4b56814885770064194808e82cb01e400c808f029200743b69427010901e60b2814902f6006403c890b011e01d42728953065e0bb43b5813712aa016467a88d8845b05ec0bc8a6e803305242b1801911d605ec0bc82bb27660aa409a88fb046206bc08c8b4b04a608b448b42bb803223ac0b28953029205e40b8817b02fe13941b583710762251453790270462245c338829d05fe23c44ac830d124105960a481790a361b344a240198292055c0b280f912ae07541b5837111f60b6c00c82e3023204d408482b3128a1f0c237845b2395006611d823111f600642b1836f06e2245c0fc82bb12160e4412e81e5052240fc81d9047208640d4163c6370f250aee00e954d010908b61c8890a82cb13940b2895711aa25143c882c682cb254c34b83b1021223ec9d982db0cea0aa44ac813706220164461930511b2107c49e4149845a14fc15d8165174e0b9c25b814911d61c844ac810912491c8636b89cb0622318c0474149845a0b9c25b8697174e059415d853f09ca147c28a814912b21afc4a842e782ca0aec116880f021224049d9829d055204dc02c88df05ce1c8447788d1839222f60c084c9834e04d2173c1c5008a023c2648a3d05ce258c45e891a8e43203c5d3895702ca04249d9867512ce0aec390480f91aa0592390c311099914769b8849d01ae18dc692843482cb08b40b28447174e0ec2223c4b3096e25321d8c9450972255a0b2c2bb147e023c34b822d0a7e139417883b1020a0acc49585970b62059425988e911ee13320b2cbc506da0dbc4a288fb11d6255413581652c0a0c4449e89592dfa10321d8c2bb147e023c5e2822d09ca0dac1b883b1128a409c338829d1652256448b88f106220c344758921039254da1d8c8b700b2011415d8a3f011e08b427284b311f2235c134836b06da0dbc1ce85970b62252ca078b7d127617ac20642bb86d60dc415782ad2766409c5d3851d128908b615d822d12522e9c4a9845711ce08f426683b111da242449343b1845a24a45d3895311ce0aec11e815711a2130c29342bb845a24a45d3895306d60dc447386ff076108b615d8447045a1c8447284cd154e055c1b78371129e14a4187880e91cb14742234721888e) (q (ReplayFast.packedGroup 6 0x34441ea8c5f09ca1cac29b81a5035a14e42f28241148a0d746f1938f251a0614aa043af8e6606cc39581a50bd20904636870a857f0f541e388ff12ca08e462f418391fe060c1e383cd1b22259c47f818307aa0f1c0be83af057e317c6d9839702fa3084688823919e2091c95d8dfa875f23fc0c183c706ce05f461e872b0e7214e429e940708ae13146f986b10ade1a744b18de32c1e1aec69b81e10c6a566444d886b075a0ebc5da49638a7614e44b144c598ca1aec6558de3098a035424e8d7125f1258e26289ea91ff57d44b14183957e294c0db872b0a6e06940c1855f0aca25946e583e118b61504120835d1a1a006447f418382fa060c6e586131a19060e52984e50e661cac29b853b030630741cb89651b9636bc1f08541280e17a462d8beb0482127438584831b99060e52986bb186e259402284e5036e06940d6823f1a1a316c0608183015205744bb4a6f847e316a529ca6f0a7a14e452983bb15662ac255fcd8b07b2372a559c73d0e5608fc3154ab19a72316a537c53d0a72294c1dd8a6f12c92a5e11f8c5094df0f541e3823f18bd294e2af8565120e259a420c0311081291629b853b0a72131424e8be909fa2f8a4e5c6330c6a26266ca960f1a61259e4b1896592ca0f7c1e98dca92cb376c1e38dee92c714e429e933312c631cc1f08dee92c70f7c1f58c5e92c313f446548dd8c0e14f41a588dc92bf01b409793d292bb107c2108bd692b714fc5b14487855e121a4acc109116d255e27e930492ab1d742f388fb0c55254e131826914e1210624e80d5097a21043b988372b39254631a85730dc216e432f889b129f1f040658b3a929b026c04f80fe92970354232843492931d242ed8b4c8f6b16043da461d8eaa1872410c1bd0a122082427c4ff109d251e21c84aa928b235c09949438b5e15aa4a0c755288524fe03d931e927b055436a831d254d24ee27e82a2865b1d8433a832d0e1524e60e493a1030124de04f801e831711640c5493185c650d2497c3370a2124b616b8c04925708942b541078a2a052c083492982825034b0888a6924f10a40e293c6924b1084af1404b806202c402595c48003000400680f48f6b1ed41c149238d921c22079c4f10bde03ca240c48127192486286854d033e548a48fc33b0311220631e848327111aae2c486ab25c65dec2d4c5cb0ad5169e30980b1009e1e2c44085518b5215442d3458b8046013205fc58b2eb9006600c80be8cc70064331491b8032545a48cc0192db9245e00c8b1881bf006406f41cb8032072a48ac0191b511b4600c86d08857006421549138032374a296c0190a59064600c819092230064bab41478032051a486c019262d1a0e00c868292170064a3a490980325d3a483c0192f1d240600c970291fb0064b5848fb80325ae247cc0191a1523de00c8d2891e300646be48ef8032558a476c0192a0123ae00c954891d30064a4040ff803203fa473c01926e5239600c93e28bc300642f045f9803217e2471c019260d238600c938682e700640b948df80324d3246dc019264d236600c92aa91af0064954401f8032007a2b5c0190ad5134632284d108a91ec6398862c835706ac3d8444785b6111a1b5c46b06d5207e278881e91ab0c94a5048d386222912467c25f2eed15160e196f0823b04742a248c58eb25c1206dc0db1939230e06d8d8e9163036c60f487581b637a242dc0db1bc9215606d8ccc9057036c6aa480f81b631723f1c0db1bd91f2e06d8dc88f87036c6f047bd81b637c23c9c0db1b611e4600c93d88edb07049e44757838a4ac23a2c5612ce913d627a962a8e4714cc3f1472183be1f2a38ac68d261100fea0a803e8e27008c9a7470188e222aa375c0f11e511b9e09f95648d9b1d7ca52468181b635ba2f9d5290709041e0e48107030915a622b84528acf1ca4a6545638b2e0e921b0c501286d0aee16d859f0575024e1d5836080ab108c27f943680a700640e8809300a60154a3894e48127006406293f3012651c2223c26b0b3e111a28dc0192b9913be3039682899b263c4c484b71315127e2c49398892718d4964865c892300ac2bb957e88b30064337872f262e3372223c1c7083a17bc15d442f82f621ea1ffc0310b0207fc3de43fda77e2ac21d8c02b27f50dc65288fc486df00ac06a93fa86db38fc74486371da10dae237845d246d0d7e235846908b248ea1a8c35127a90d6e7a791ff02ba3fc219ec1c1037e06f44df43398a021baa197c59b2ebd0c6678b911107d244b2173cbb9176e22c44c342bb8eae50c2158c7632b2908b618c955883b700c4024416b8d960c949d74165a28229048944149a042118c7ff40f3905e1fdc20c83ab2e825122071c30f279502f664c889a811f0bfc180819d0e4a0d6a00ed6bd10bd00665d380e311aa00640719761011e02f44a4816b12c217cc00e895d127e03cc3a4819d03b654544ad401d817a023c00c80e32ec225240b589610be60524476890d02ca00742d8893912560ac404284cc82d7023c00c80e32ec2252405e88ed02ca0dac1b8872312b610bc277923708de19c493f40f38032038cbb0808f127e252405e88ed02ca0dbc1b885f3121a1d2417881db12b6545426d81a702d603cc462845b240d076e047801901c65d8419e80bd11da05941b68371085e21d424f925081c70064bc680e3011e059449b894881c7) (ReplayFast.packedGroup 6 0x6924e4c06f00d6190a4c4c2b92605259e36884e092cb097c1348aea92bf16e4004495b81c2007a0a8c1511297053400f484b913a15463ba855082db049c0958733109602140b6803492533c5488983cb2221249e99196f9225a0f1488d4131834204c247fc349023206e246fd4bb2d6922fe07e8790845308a40a8948c90971ccc4748084853f141c14f481b95020b6c591481983aa046c09a425b8f22096a3e8c041007a06e23dfc1a926624a742ff84128f2b18cc4a542a59ff23aa48f787950f061e2c3b988110f7e483c3e891e1054a5c8c90547d19d5215c4ae547bf9d521e543c588110f7e478423b93f88f7f1e543c18773041e008c152938524165d9490b47958062083c2c546ab8ade4ad20eec56f03b90496720812508a119762bb93fc8b530adc62a454388f6150c3ca8db680db01b40dc42e9868a0ba432e853b0b51001e00386aa817f001c05f4743800e257a39ec00718d10e36003838c8d17001c3454197800e065a39cc0072f011cce00396808e57001cbc146b1800e5dea34dc0071885197600397908c87001c975453d800e35d229dc0070c85038600380e08a73001ca584035800e00d229bc007272905ce0038172891b001c9a443fb800e237a1c9c00725c50df600392e881b3001c06c42bf800e1d0a0dcc00703710aae3e88ab8853f1d1cb1b4199827e1b040cc421184ba097c4dd41a58d061ad20c1c56f1562197202ec5590cbd001e003805d07b60f741e2818314de376a0c1c00700ba0f741ed95f51a7631ca061c02926a10176061805d093a378c00381830556336c6dd960f1be634dc60d8c9e818736cc522803b1a21017600380c300ba372cafa8d3b034a37ba0d9c03928ad06961f48c5e8187030c29d853d0a6e2ea45228183036606945d684b90ea201645cd89c9154a04240e28135070a0bb44348b67100622fa02ec3fb00b906de16d8b7e82fb0c4498240c383060aac0d98537034a1ce429c80c280bb001c0c182ab036614dc29d81a50e7214e41e883ab00ba2f9c061d5710816148202ec53b0a7214dc5f18a45008a060c3a8875700b2277a003ca4503060aac395853b0e7214e429e800700ba0e5c061947d280e0e6c23e817d0d6206dc6f98db31b96378c34e849d1c2106de10881b7034a0a7c06342118e56001c39c805d148a0e6c358817d0a6e14f466b82110d3a54ba108c18305560174522940708fa0e5c00382111b8d0a7e11f80c380ba29141cb8007073605f40618df31b6637bc14f8de3002315bc008429f80ba060cb9182aa81870174522839b0e56001c39c86b10e7a18940be85370a7a030c3068e1d0d3a256cb8e40c380ba29141cd872b000e1ce4358873d0c4a05f41cb85370a7a300434e8dc71c3a0f246ef8d3b1aee030c108c49d1c0506b62148aa880bb001c5598dab139629140d6805700ba36141c9817d0ade1a7432e878d0981017610881ad000e2acc6d589cb0e561ce414f84c11096210c33f889d0cb6591c02e80071566060c0d985370a76069429c8bed17f2042424e8c95026a0b4c176800512522e4214fc05d000e2acc6d58a450d42353409684971b2210b41fb89891b165864afa8ced1b4a254414f4211948a01640d6805d000e36ac02281b30a6e069429e89cd155255c40848bbb026a1a8434e869b05da2dac0e1826906aa1ff43df8210835b0afc6c88417148a1cac00387390d620e646c286b50d2e2acc6d589cb036e06940d682e505de127c6648bd31032222c32e85731b4a0a9c150823f030234240638732857f291429b853d1b22016466b84b72a5d0a7e1508d6680bb001c5598dab1396291402281830e5614dc29d87390a7a01740be86b10ade1a7432e8bd91746227402c877525460afc47f808d04da249a02ecd91148a0e6402e829e86f71604435429f800e2acc6d58a450e561ce46a686b50d4230ca02ec0071b563614559829f07ee362cafa8da50ae634ec628961919da01742dc81df148a14dc29d812d192a0164013837b2c162f1a1bdcd8513d6001c6d589cb093a0dec1be939d13110a7e522872b0a6e14ec39c853d17362e7c25b96471865001e0c182ab036614dc0d2853912ce001c62882a9026a1234623400783060aac66d89671b2a29140d98739169a325400383991b0a0a7c0968965059a1f6c24f881b098a33225a6c0e90366069458cc2a902692afe9c9839e9567060c1558c27156636ac659845b1b76380a559cc2703060aac237845d192a36ec6ca4ab190f2227254bc635057252749689498948b29140d981a50271294e16d8a628e1b18cc3864a45854e2f52399c18305561cf439981b70a6e14e41199291065e20cc29349eb86c60d946c2404b841a012a4b3c18319860aaa15fc5370a760afc1fe87d18fa22b424b2cd4d03661ce41668d31093e36fc40b49638aee0ae424943938a7614f41c9495d83fe55ca1c9c587072520ee24e84c5107655da47fcc3d2bb922ae2af94588d7700ac45544c5893a4be21d7c2db2b690d764ae8b9e857f14dc29d83fd1571090625b8be0830723fc1208abf0482060c47f8a530a6e14ec29e8395073636bc6e5854117fe326cbd38dcd093a2ea420c8bea84830f341e3818304820e6c6c84241879a0f4c1ea8241152e3692120c8ff030625941ea83c718be0e546d982bf14a6139439e81b7034a032494883af078e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2692589c9f704be2c52492c92504c209b44d149259626097c4fa481d903a2b520d6d5fd189a57f449281ac9afb23e42094d7b91ce09626bbcf15004e3eea6b3cf191f82056c6b34d758e5e1cc42ca4d73aa4a23b26b8d73f04ba28526b7d73f04c228426b3d11321c244e42a18fc09acb43cc87783c521e134de0f8856a9a5f542c2c9803e87a3447489783d11e4534562b88d9f06e934460cf818092bb00bc4ae4cb388ce32ca2d3c20d0b4d0dbe232836e8a8700ac2a1449188f6124234dc5090d3532b623d97628e8b15943a246cf8d9e3442114c0990451326e21094328a6f078c29b4c8d8a66543a009c3670025137623384dc829b0534a784c738e9e508219cc74b0671175e3a785d68fd70c3ca8d469b861e1faa2dec5bd0d3530ce48385f90b292f4ea9d8d15149124a66468929224a0f4478c4b4988d231ca2d2cc330b49253e0e493b115011ed6040801e83bf2d240ef8575276e0f6c7e98ff11f5a254481041df86c6326c65681df129e3e7c7ec9033201618d42bb80330f69253e9db80050aa615dc3cd894f232d2d265a48d2f17a600147e7900912a23ea25e9c79b0f3e1dcc442979320ee2f4c90f4d2fa152419c7f591d522a6478c0ef800506ca160431a857328252d268f09007248a42ec8b4863516925b9258ecd371a5d0ebe1d78b1d05b22de23a1c0690e8531ce2378c729ac7127c6acd2df1aaf22fc5fe498798822a544c3826314d933c631f8cf08c2f0b9430b4d55a4ea431c8bf895124ed205e21b95e7102d353e5c9850316e9236646c82cc9a9b138c270847d0a55352e507930087db0fb4b6f8384910f221c2ef4c97992e090a6a4cd491e4250b478c4d499a92444c1f491369a930f8c1ee911a9a6f34dc1ec83df235534ee900820b220934e67529109041a48324b3c5ad120d0c7e3a3831e8903138c24089669017202c2ef4d37a386468c1f291be94fb2ae453e8a949a670cdc5db4d31a33e466c1ed91989a5f47348d383db237d34b68768e8b03fe4162694ce9521ee07fc82f4d25a0d607f488241fb899e07ea690cd1d07d230ea359c7630d6534662f18ab2943328e416c8a189a2f4674876820d1d152fde11f96309687392c7334a17ae7240fc102910a941f285c5074ae5a0b243b4100919c952347045fb90f293fb2a444fe4a79950e29e416b8a8e942f0974188830b15c9283e12e8a0f061a285a548cb4306220c2c54849fd941a27f44ff4d158a0a14245ed4d11850e0c02491c70f1246148a675c6d10c95324664895a2995f33ac9b245cf8bf2173a592cb251c5a0f3c71a4b2587d20f4476041d195e20794592405383a20164b348caf00a534361878ade9a1719b448344d189a21262684c4fd09fe28ea00ec74b003a0e12683c4fd09ee2dea682c66902360e6409c4cf984ea0bea347c68f057d33c631e80e699db17f4b934ceb8e5e1a3a674c06f077918b62d8862c81231d8c2d8809099bf1b2415f4c698e5e31a266ec0fd003d336e084940699af078c0fa8537944214da0c3c147030d33560d3807311b1281627484ff14092cd627e8b3494b7244c52d4ccf879647da666c27f2c95332627f84f71401331e56384f3140d33163588676966b14245034739966a0b545c1443d8e725e2c2b5411f823e10f24fdca0b13f60b5c4ff4cbd87923dd2591c207164532e62b086769967008c26e4caf81fa04ca06cc8d7003e036409a4cad9f66428485d8c1b21ad32ae018802f20d132a60178048994b0efc7ad4c9f869215ac613853b0241327679e91ba9937485c8f08ff91836457a542ca8515420b5c56c4c9989fe232a64bc29505420b3264ad11921ce306c7e344d189a2125a649c75d0e11324651593a6991b24a41ee83c51e2d321e2b8856d223531ee61382cc981b309ca354bfd835e2ff22e7c5cf0ad510f621e84aa8c8f35fc606864698ef5b642934c758da61b3c4a14c73986640b2638c06708292d060a08b4098db1ac4395849698d71cdc39486b487f7337c1fd4c698b9e10aa632d53d2bce55da62fc72f18bd318e28096c098bf173c61347b18eba189a158c683056103060d181b501810ff639287b085570ff41554c5d8fa207ca62dcc27057d314601e81f88e0300ac3804c2b9856007a627c41107392b6e01d839c93af2644329898e8d1f2b6c347856a938f271c20e89d6988f02a40274c438da259ba61ec46508f63e1a61bc0e12711118e7738ef508c63bb2619c47108e611b491f4c278d221a342b54c21884610944e7422b845615aa60fc5c30ad53076225801e9823039c3c84c0b91b62eda600c06901452f9e5f386a30d4248525ffc1c903012fe6afd80f6854b0a948cf4beb85365a9a5f4c6830d652f9e8d0869d2339077634f81dc97c7512ca904be1a5aa3d6a5e2cbc51e9d2f5634e8182978f1d744848708978b02b40548ea0858716441614bbb8eba24043134bb99996501a152c2a524252ede3388bb58eb61c225d4c1a9174f06840c24ba3ace22a7a5cfc17902e206e25bfc7870f4200125b1c76b27cd1546a00869d0aa220225afc68307f52d3609781290e652c8e017857d2b8d18b63b195970c592ace34195f095630a1400f4aa9828e06e2552c6df0dca443a540c8d725e129be48984de818f068c0da80c6948b1c9c39b862a93d71b94371927c93bf267c12e89be93971da431541cb8396) (ReplayFast.packedGroup 6 0x2eb6319818294fb0f6c1e491d693f728644fd43af875e29f250fc9ff00f6260a29dc53b074d286650c82db05aa287a593c9c50a0225ba58bc53912562fb24f0cbc5015a02c471349018eba240431549d79e2644140558e688a772fc45cd853b19aa25545938173046608f42d689070d9e2c5cb298c708a772e6c0b98233263608f42f38dc117e2014c29d810905665ccc4f0898713ae2eb229dcd530c46188429d8966964f0cd45934b17962e2ac6558820903fa393266ad45d0d1a16144838a44995f309ca2e4c718bc6188c31096390b5a241c6e3872b195e0aaa593c10512712c5e5318a5305b2286458b8b2698130204036c8d7272101a6034806c97db14e46de4bada38a3d241ee91ac973708fc0b94b3fab46090a59cd10f221a1b7c8844ab1a07e080c7344a8b8486568c1438d8c93e347648f983cf240527960308c7093c32ce44f083dd1759278671281ff1df1276e0388c08921306bc66a453b8a761ac415a48dba5323d2c8f083eb23b920ce2208d428edb4fb455883008e73098c16b8a6482e705cc31447338e6602122e0c8db106505ceb1c81370212501c0b9452594a65b32222c1b7071e3a2c87680b123350e3e95189e513c212d44f84173826e05cc14d9589148a51aa0b9c5b1026e0424a038172836f232451284b914c505ce09b8105021203f40748bf100a6170439b87310bf623eca2e817305560e7c9b2838f0bf2007c22293ed13fa06dc4fd8a7f150a1404545874b2cfe1db20dbc2ad1a6105ce2e0873728ba014c47d85fb0e625ca409b81050212371496f8bf10f4a0a6c15685f911ee0c0c39c83af02e611a42378525036e276c25c8a631a49149622285251b0d1ce659f8d2c8b835ca409b8105021203a45f887a500a60a6c1568e410b820aac484862b0e4e1c94a7f830313fa34c44fd8a7f150a2fb46e782428b8304dc14d8e412e5204140848bf112122e6c1d7817308d211bc31585c1036e12cc25c87388b831c9c08d85c11b0f49dc1ed928697db08c45f04b3f919228946c384b9141e2cfa5cdcb39173614ac5f64dcf80ea59fc995417382e607f41048e4e82e739ac1019040820304040b94dcd953e098c53a4d2993a60974b13490b8086242a5f6c3e51a51202e2ba880b06e92eb674881ff20b92e6e74c906303fe43ea59cd0ef1d1a07fc82d41b7836e2ce45cd8b9093b7276c4f24b9b85b612d45ba41b7836e2fb24edc41f13b612e42598bac93cb12e425989e493b7276c20f84b71735305eb3f8c171315372e1f58f3e87730ee42934a6394c62cfa21ec3cd2259054e08d868f087a1cdc0a98f769b93046c460978b03f1371e0d181b1027137160d0940a97872f0c4c7409f8826027ca2b4dc1a6d65b4c8794dbf8a7a15aa6ded4a90ad50af62c482bc9b77309c1654db9a23a3eec9a790dc9b6b04849bf4db3800201226d8c025009136ae0149716984715c42ba91ce9783056c35d45cb9f6e43bc87e8c1b21b1171e4a185c70b960e4a330c8c100a1059e5db872f02cd196e28995f88b2319842a9865a80a31044317805089574b9420884a90956164431741238cca07cca8581f502465e2a5aac8f908192d3e5688429131d20d64fe8a61106a167c59f4a4994922dd41858b4e969331d41804b3f9b562d1c1878b98831f19c4ba68d3280f3408c0c7846d00f1288e5a485a491932d545118b7b061e2cfa275cb9709d62e2241ac9fd14c2167c53147bb91921eec41a4bbd884e5b2a5aaca2306220c2c5aa490992120cdc64949d393a6109420b89b693a7308c4df4835906a48f41f18f6088432894530842912d910765e0841d13e610845de441d883a10a44e94ccf999e3d526d7d26d218e4964163917e9b5b1d543a48bda9b57298c51c4da988522892688c1a71a21369e11f89269b4b244c2714177a20a44e4870909312a244da0b7c17702de06e262fc73718bd2f064fb8c03083e2f02587cfb921fe443c2a190da957b125c24c8abd099e2c3a270cabd092e15941d984548633138418c4da388e2116c7e14da18b8a172424687169b3f31ac2c14d9da1de11c47db4cdf884a2f5a3b0c76119bd30c6618849885a3292c4b8842914910a2e14582d09aef35dc01580291dbd291e523842508462632378c6f12e99366e06e96ea94bb103c2069531034206bc52e4d7198ee125a30fcd711f7510f630f843c9b2b366c6ce8d951e4136761f183c91e2d366e78c912507ae44da6cbcb132a5936561e5912c9b273c641ea91249ab73c7c1e5912a988b31141f48d5a9b232a1c1328a66995b056c6564d8f8eb61c2a62dc34918b530ae8ff8f7b02b6406a0d2c75b0349302660482f289c3363ca5c8f2080e7244c27080731855363e1e78d8e9ae3117c88a4a43948654c26b7cd711ade09acb9f4d8f87ae3c5228bc517031134de1108d36892332541028490992b32548a34491a07641047c98491209532461178c909b0b09b46c24c4f893e313a6c6cd8d2b450bceaec82f32b4535c66b88a369b1b0bccb0b4d8b8ac216ca54aca9515760c445004d89872e0e6c26bcccb09ad294652896c69b0f50a487e4d8584d626fa6c1c0e51976088c00f4a5188de11ac88b4a239446293c1868a2e86e329441b8847322853606822911f21c220ec8984d7f83460602626cd6722092076492881c96275cc487c869d21f90986589826104da)) (q (ReplayFast.packedGroup 6 0x152cbc68cb72d8a5c8c2068d8107962742514c52d145217a422792d3144d28a629685e5278a289ca9689cd14520f2c52d8b0f126e1cfc0dc4a5b8036039c22083c08797356c34e83ca945306a452d840e944f438489a8fc12272441478c909305ee056c34e8a289367053c153803f047e08cc1489407182a115c197945f10de2ffc17f8a270a96075465b89b2944f2e9c51389cd1b160e546be4ba7a1c2424c7e09139220a39b417b8712944f2e9ca968a47189a32546c98a271f96056c7914ba7a1c244d482291391cda18d42be820717a906ae1378ba2829f4f046b381e314420a9c171823f1b7200e49cc956b025e0b0c2af858d2b7a290c4768e0d0a5a1a2c4e69787029e34644338de3198e05840d58ba69bc749dc34e92729b7310441d24a27989a364c8a3909b21d6167c17b8a269b271a7478f8fc7212e439c01096e4977f281c50584b71405273e2088711139d293e7e0913922662efc23c8a4e9b1f24dc47c92c6977f44e4371913293a32744213841b177d27464fa841913a12e36279850917190f2e89783cb1e4535fe14793db2d8535de4e68d0e86b713c4519416182c20d6a584c1d5026509c6584827115ad35d673780ab1e39359ea03803e9aa725342094d199b2644ca656d101207e441c41d90da858f43ac89f909b058e44ba39ec73d13853256885869d221d313673a869d1ce1113eadc8cb716aa273201fc2a9089e00fc17885b30b0a362c2c193c100b20bb40968399047e0a84119829104aa0cbc626871f154e300e4e68d7d036a1a2c1f34c019aea15aa4adc7431802256a227c2f1089d27de6018423084a27da587c9370825113e22795bd007e0164154823f046608f42f482a70b7e30941718291025e015c3b681f90a5a2c3cb838c95106a350a5fdc21f1bb51c1622e8704957f24dc48a840e889f0e74178844e913311bc139444f807e01645538337047e00fc096844f0dae0aa41488c4d2a5a32b444c444f807600fa172c26114ee2b5c1338990851b50acb54405191c60a346ed403f85ca00fc02883a72caa1c7a202c47f19b10b961d3805105ca1ab438f42e5847a0b9434b803f26c6014420242e5874e1c7c028c03f0ebe509c11f82a9047a0e9c01f956d0ebe2afc354890d1b1e143c028832f25b20e7c0d182bf1a3224a2028c03f074e1794119823d157e24344a1875f00a2534c12940518d52363c28785af054e587c17282910c9607e40288017089d27860d1854c885710aca62456784a6159c12a403f847e00fa060c4f317f500fe0608345007e16f41d349d793c2275a60acddf18212e9e4b7826d146d06ae134826b12ed03061d3803f035603042de41ab874e06ac3568697007e1012587c32f1842304443f8ddf05cd10161d385bd069609cc1978d23182a0a442378e450c6a33f21e8cc210c8a0b9a0d5c03f0e3e0e9a0b0c15f02c23baa01fc813047e031401f40bf88261efc5d3403f807e0cec0ab85e5074e0a9c11f82331942062437986fb03561a5c35489430c625c4c129832f073e35dc37f97070df61b5c1488de5161e1a2c05f840507a106ae2d985830b0a14f40d58d7e81334e3c7b9928e807f0b8c14882a9046608fc1d382a7066e179436b8de30d2e1aa448689430c620e7c208803f065e35dc6a997071ace37944e6848d080a24a201fc253007e026432343d19aee57cc1e88e97211e437417b8db89bcb09cc9a88d229bc74f042d985830b0a095419797070ca21a2c99e835112712fce5f995a296ff4e3c94784b92b6d01365bf804c9bc33adc0548f669bbf238c2218ddb8f22094a6eccad915a21404505498584da26126ebc07b13f1113622690269ba744cc7bd80a91d8d37464278a749b9f1bfc9d14dbd941601ec4c748d5ac9a4b6228dc51b11a935be0408d6e9b1b1bb437b866b0a6d04060f18a21020135be0e488e912892b866b7830b1b1a5c7c12e8ae09b1b09ac6c84d879f26056c77b403f9a5e00fa610ca6113fa2c24136896c939b30844e6403f91c6158401f4d53a21e3ee474b90fe923f147c48f43e787ce50bc89943e787ce3c541ec8f189a8735dc887910b21fe52d486d4c1184a606a40d78c10994306a40d08180851732841454d3184aa238c12987370e621e4406e96e09a5b1e449484cad8d3a3f1c88c8f1f21ce32b4885428b91c6094c0d7828b0f213496a5d87d307812ef61bc8cee939f542c0f99727007a10524e6cbbd139a10644e74c0393e6109c6014937813624da68cc40528f9331e5028cc699ab1ca42ca49b391fa04ca304c9b312d114de29b88e0817f1bcc34580bf0c1126be55f83a692e326e44b8830b135d31e6a5d88c8978b56f465b8bc4987b01ec97f46458c8a30f2638c15b1f11140e18082ff0e4a5aaa1b5c5050a0628321afc35f06d51916234846b23c5116ea5d96b50c890dae1b5923f08b649fa61ed21108de4772322c30105fe1914b0946198b3e1862604cc79009124e61688938943702ac8ec49b393220c3c4c040b780f602da2dec5bd0bd125e639787370e761a3a46fc8df197524e65268a4b1436284c4b887cd140109065e6824117b51cf64d9830b12f11ad613f8ccd0e5e0c022e4c5c9264916ae0bc81710e7914ee604893882e716ac29d8d1902e516ae29d87630b5605cc31085e3120e1a0c35a8dc70d612f1636884e288c7118c61e972b1ecd) (q (ReplayFast.packedGroup 6 0x4c6c140849907ce288c4c342819ae214aa0fac2ff0fa6252a0c3c19500ae08fc096812f0a5a0a4409482e3046605d45b196390bc600640fa85fd2636505ca0a97871a5a06a40738c2d189e0ff46a682810796274c60b952f192a09a40c382b1a41a1a74908428194c62894aa089b51bc507d60ca8057047e04b4097852d05220b8c119817516c658e400c956b094e0ff40fa9407072e531461985610c960694221843f003e0a0403582b085030a041e58ac5182e54bc64a82c71a510f2e8ff8f4f07aa47ca140c96d14c627f451285bd096e378c4b283ca83eb0e7401d97071a8626d4513419582ea58e40ca41cb8422266a0cac1750bc608cc0ca81cb053604246e38dc5181a501ca0b817326fe31320e5c137032b05d411f8233054e0a440ca82812ab906560ba8233054e517ca0b823f10de2ffc14882ff0ca20b8c5b182d30032190c0ca86230c421cac0e594070a56409c4c383e683971caca0b856103ea182c22b8c6d092a0e5427293590c8e072c4eb89b509b5072e4b681cb1a5232b20cac23f0e82158417f84a7034a4c443238195030e16f44eb464382ea08cc153945f282e08fc4378bff05220bfc1718b6305a6006448385ad1082190c323c9fd13ae1332321c64713ae26d4513864309b5191e4b686472a5e34a464a4647944e48041068ea08c8709a412f8d0915d916f65128a63096e3424507835109fa295a26dca2514c612dc0e28751070a2174434932f10061b4459e8aeb119e2c7a140c5e3050206740cf81a1275a4d144838c431826191a240c26314c901be26f8a6f09b601bca6f83be832b34e40ca896c830f061c4f484f113e50fb60e4894486e307141f642d189fe2b4a163caf904c6274a158d35928f9072e88291e71d4242b41ff906a834b149c63b8cea832b374c32d8d74830f13f427489ec82eb006402a4103919243b201fc2c7221d006600c8187007e17943ad8175039500fe00c81a5032a00fc081839b2ca5040e0d2823f032a00fc2d795b9183e32dcb6280190206125c15a868d1829040e0818d2d182906561a285bd032906960ba86b6803300640c3c5e30561006600c817599a200fa00cc0190bca069200cc1750032061c119823f280e062415a819506e203e4168437185ce0cbc3469026830f00640ba81950d2e174435b8c6b0b5e08cc11f829b1692048415e8d31065e501c528818711924afc87f910f221236ac86d41218d120484bbf88d8803300640bac5e30b621a0c359401981f256f4adc85212baa14ac0ba8c1f178a08fc650801906e20ad20bac52b2baa1484ade95b902ea32dc35b8d0509010586321816113f526d6512842512d9072e34186b90b5e072a0c3c1c9253e061c02b813890830e246be483388be2102402c201166d030627f80c08ecf14544194761868a1d82193c755064d1b466a5880489031b4424042e98ece0ba24d9c73718d125ee2478bea92f311c49db434186823232249c5770925242650b8ae491fb5c6c53f47459b5e47fa228cacb09da2b421c5cb55081e0a2449b437188a2199446f42d186e20d4416889b286bb32141ae89c686b30e2c587435786b2303c1ab473da99e2072346c0e50c9215221aec42906b905860b08c2a8cb702c40568e328c873cfc8db83d5237d16fe48482cc8b771094b5d405592f601540e49663020a015c11f852c8b0b158434681208a931e441b5c8e725210d7e02b852c851b015c00f42818e4e25e202acc2500a901ce1b58bd280ab08cc11f8549007e0d7c15a80550e3e17a465b85bf05020cbc47e8b13026e04d402b81a10eda01cc14685270b764422140d5b9122e0a044da40558dae152401f835f056a08cc11f8a29065e1614589952d0c8601547db90fd1d2e43ba321d40708ae3f0489c8f190e7a441202ad7070e8a0674aa98055267a190c32d849680ab2d4c5268bdd16f201545ec4745926204d41d781a7022a1d146bf4585826e1b5c2d985830736362c2c2858718063f0489c90f322261a8474b4a29a82a27341e8868b10ce3f0489c8f19220a11cc39ec15b0df70014379d3e50b211a2e51496c887a34f046c588e286bf0a6c119835f0bd24b4c11f8549021232dca03852b07a252aa1afc23305364f142f280e9047e152401f8109181a501c62c832f06be2c4c34590ed21fa43bc2378b528d170cbc01f8b13280e08fc2e889fb075e14145288bd50df61bcc66b8a170e7a01ec967846f1e450d7e19785b30b06362c2c293cf271a0d7c1d789391e2201ec1c7435f86be1a2c689845d1a4531661a58d31117e4f04626d3df04ad30f627f8c5897ab27ec53c813f148e29fcb808bc30eaa30f2514c6a10d4649ea4dac8e71ae523860e296328c874f3cadf88e0851b25b45318a61162609bc133828d1a1a28a22a4d33f007e2a9c2a4823f046632dc4da4549954e1c7c01f95810e5a2f5402b81d502da042407e9407003e1524489864300d61e4460ac32f12511526294854897ab0e9cb299406974f0b6c16c89a6971b0cbc58949b591fa4ea24bdc2ed007d030628480c092db5b344b689b5061625ea1adcb8d06b628ea527cd6125222ea40424a2984de5aca4d9ca4f220900fe178803e921f09bc48749178bd256f4adc89172f1200620a7d2010d3a481201fc23d054e00fc0a789b307360e5c094812f00ae501c22b823f04660a4460a832f1452) (ReplayFast.packedGroup 6 0x7340c28057028d073604181a1039a096429bc32f124d0dbe0d181b10a6e05ec58c413b867602542fb851701061c3c0bd808111ae1c7c98787172626362c32297530c3650ec2588399081a2734986813a812b1c9c04a413b924e04ec0ab833305ce1a540a4836f08ce48d228bc61b0bee0cec0828517194223c402c8019119e0e6438b8d8b1afa0eec7ad48f18676041468884b091ab00640b348cf921a2eda30dc61b119e501a30dc33b047e186ca0348cf8a3e0cec48f848f07361c3c46780548d631be437786b11b7d233e478940917c5233600c85108bef16b42fb96890ad517de3ae85e70bee18aa45ed74519251136b0e844c91573ad40ff90748c4f5c9c9bf862687cf0f9c80183d31ff921067e883cf1f9d1d067438e770dc23a22386c3690e1912963a084a482f3014c0bc411f823e24da343c3ab1935102e343840a8fab015431347778c6a034c5fc47458e92176cbba44a5870e1294a6984128e830e1c39488d48e6b1cd43aa95388e6b2b3c3a78ad08e5741c43ea90748e3f24345da421b8b72086a11bc23718de315a0f5c58103d51c26919922107a648ba37bc3e5119916662cc86588ddb143421c89210a9a1cbcb1046d180a60152227c1a9089d058e0de807b02c51ace1e7912f21be25448484187830e08341008e4c83b31c9c59540c98a321c3a04bc1d9012e032234ad22d24e20f3c92b46638dc62a948a4465ba2821b848a14651a20e4434880910b0022443a325c15b1ec907ae123803303d5190671180f11d0d128e251858f0c821a52323c4752035191639487310e11190e08a8baa8c7f2becba546238d9618863af870887ab2c941ea445188a2282a0a6c285029917a65489737226a081482245e3abb2273a2dec043003d167639a859d248615cc920459d8ada15bc92245378e5a53ca296cdb1004a4ce2292d27b219249e48c089512401138e22c8bb489c315dc3bb44db98be592a253ce41115631ea183c303060e300223fd11d211e43744a8911a889f06bc0738936888744248a1914121ca254484a41df948a53120d2cc632d15065e02b8d8282f3113c2d682a7092e05e40cb8c31274e01c4b0b844329be007a0cbc179046201547ad417980aa291417182a7092e126415082910c16115c5d981971862019cac581792666551c2e98085157a16d41cf83f52ad6055c06681de832f01545d9844f2e8a16b42e082a7092e126414885cf088606940e48081032d069602a97450b9e2914b1c81a488ef3dfc80f815b240505e661884970932019c999808525c20e1c20384e102f21cb4070444f80aa18a221fcd5523fd0ff674383e51d050f9e1f283cf20210f5675a8ead07ae38a21e5cd071a9d0df6a0b8c5104a90d4651c8a35096e28c2168c01706b108e612f8af0832f007c0bac057128905867668f81015244e202ac23d0033006402a81750bca1bb437b82d1032e0df46e785e72f321bfc6c6866b1232544c6bd88e32f0e27340d488bf04722a8c0b041978cc61a0c0cb42d180aa179400c817505a2006402a817506a20df637b86ed0bca3034657863f0a6d0d4602a88130bce0cbc0ba80191b9e1bfc11f82b303120d444fd90f71f6e19d4a03893908ee43ba168c6630d0616bc5b04121833a04d2037c8c9106a44f202ac055280e015403780192b763344adc95bd183e32dcb628175053a08fc090891718290b1e55890ec80ab00640ba806f046608fc159829d0ce632dc38f82c709061224b67978d0bd2347c65b80550e8a113c1cb8136858f26bc1ce803b12510a063938cd480df00640ba82c700de16c43118621198a068c0d882b3026901be00c82b300320b1c0ba85e3156632e433b94070502591402b81f919b218e49b296390c7628f44a7852b046601bc1ea86cf00aa0aac48488c912da289489d84b312c90b1e00c82d1003219b40ba82c7257a04dc1cb8057094e30cc2f18233053a0f5460681f2858f006416382d18b5a342a163c1750bc62acc00c828100ae58e40228457147a19b40848907129e129c1fe839d0b260e2401d843b058e08fc1a889fb05a10b1e22b84e508fe149c4898da5264a121c16889fb11fa0b1c60b89b512110b1e88282c713f90b4687990f921da3edc8778f11182e54bc2ce8bc0858f24242928a5314c601ec59e87e1011a1d5a140c17303c6288414089070c7218ec1be83a6850316b42c983a2832b2cd41688a0c830f3a9c0ff906c82eb0aa400c40c1880a039a02ac0c12a82297c2788a58803300640ba85e700a905d60ca81750466061c36789670795061e0ca823f030e0f9c0ba823307aa2d8cb1c85e300320b1c2d6839b0c46188464f8281021214ac0db8645075e261c5e990f685030ad4b27828087cf072408288bc8797015c1fe876c858f05d40ca8233030e0f545b196390bc60064163829b024e042463d94070a5655ac0db8be70c8a242455c42c782ea0654119818707aa08fc02b8b632c72178c00c83cb184e24c421d81a12a164d641638be72a5e466c7a78d3b1b790f566ab941687970ad465d8b632ad60a04a038397092a129c1fe84e50a4e30cc48984e30512007c1da82c717ce2424568898f153e54bc6e69436858f25b45318a25084a1a2a140d027092e261c5e988c90a5644220c3c23f0466065402b817516c658e4171812f025a0a4429681f5030e16b41cd977d120e)))) (q (q (ReplayFast.packedGroup 6 0x32ec11f81af035233c498d954d04765afc2b382b505e2160c0f58fc718423fda0f5c8351f723e9c7fc8f971fda3fbc2dc820103d51e3e4718ddb05123042010c02100fb03bc3cf879d0f1e1e14024800b00f91fce47287f307a60f24939495b81a618d4b0148e58fe60f241e7842124611dfe06986350efd10863f983c90842330cb91927b281249bc2b9901d11ca3b24011894b24020a8434584dc92970354acf92ee91cb0f24a04901d2e4649bc06a940708ae330c93d839724961274614889b25de08ec90047f38fe6496a470c0d5093a10d46bc883e8fe728741ef92670fe6502480947f388420f2450e83df24ce330c935972324c21fcc06a863308e64bbc44d88a3106e1e8c21a92a5093a3afc1cb92468fe708ec8fb442188420f8c65e442188423df23b6c31d0ed91bde1ed86f68fa31da497040fb822a03ea34ac0390d291efe1b9892683e707e42b0836b03e51d9e0e3805311c10c9e0e283268eaf0d34570473985b61ce2374d2d31a49153e2fd84130342153a331c4710aea5c24296465b8cde1c1a32bc6a10dd117260c989e683af01d43ab41cf81a64362080c1cf03c628843df81010fa2075c32b40bb81761e6430e4593aa26164ca9843eda0420fb477a86d107c640ca1f6c6d120660fb480b83c9204110f6368862887db019c21e805307da21ea21ecc251f96186c81980530cb6198c02b80531f9600ec8109531087a0f8c1e490091dea405ca03887b0b924ccc3b389148e0b309402986638c520cba32dd0210736402421ec3db07ba40cc11f8ef488430f5c92d41b5836a1cfc20a404183c62884ac7803d00822e7a20ec1af059a31421b7c2f71cc90d6659c86630cb50bfe1f2843c858f16e412382f7042d0746300836e82db4f0438b8dba807f0a9c14d823b2ab20acc0b68231047e0744082810901fa239419782c72782362c2d98e410af24f3c9c682ff075e021415982310476019c01f8cdb0e090bfe55787f2858f336c11d816d126e074408281092ab208c415980fd11ca0cbc9eb937f047e059c3d282ff1b3e03e416397ab06b23372163c94b170e291c20e8421058d252e1ae817691cb367c69641d185661adc0e847f3a1b243f484590fb21ea15cc4af439183ea02743f941d1926e08ecaac82b302da08c411f87a51b8a0bfc0e8832f10ce094c9488be70202191461041d1846208ec1598cdb16261e9417f8dc52ab2041408483a31762390412988e516a650441c88a9f03a22d0c107904887230e44557830b13f50e465718a8f07222c6a472c90921b643b481f82b9150505b6153829b047e2394aad946b113205b466d81730202563c9ff48e58462041407e894b0b122394a0b958f28ad252e08482a7280e05cc49bc16d11330ab449b88988133014c04c4937926e0d2c1a2893980a60cba44cc2b31a46252c49c8898929701d449c8c2f0462252c67e8d0319c2254411f8d1c92970acc691493980a650244a581051271252e39689e0927324dc1a58345065e1cfc04297ab1aed24de39f872d12631b44315492988da142a490c00527ca55d2234c2f11241062623884691f8906160e48185031221bc0318145051924860e4891f826a235c48bc3352761241e0e4810505e204d4480c1c906464ec446b44f189d213c456948f18aee197a325c64b200d22ce489845280235cd40088f3f11660facb9191be80230f8c1ef8f451e763d247a180112e463d02459d1c31e7e466c8e28fe3292e46f243bc15126f90866005802d043209140fb48059b0a27ba3f9d4cd11651ec668b820b04123a9a363c5e717751ac62f3890083d7017c0f5465daa5e274c16d8c168b1b531426644c588f61972253c46d02be0012161c119094d095e10f87151a6d010e16191970086095a047cd5704b1010e02982310476010c15a8d4502da3a248b0915121d60d3c104808f01624612161c2c3047e3cda161c61b21d6010c8a8823d22c20d3c1198e8901520824029808f930612b44ea808f0c11010e021823f0c36031402a8043a32e010c12bc0f11e6d093e26795d88087010c8c2404b8062008c23895cb0a5a4edc4038811001e1f043c5821904be569a021d19700864654875824f1d120a9c7ed80230542458405883db22d60e548bb83c9009645ec3c383770f42115c00280f501aa462c0af847d2321012e01181da808743ac1278e89054e3f6c01191970b2e08342b6860f04ae45ac8c286290162012c591917720ae010c118898d2cd201fc69785bd280e0b0cb484257a32e0f6c8c2424fa32e04b47ed8057049e46541cd82a122d645842ba8471079e1aec9db917b02b6033448a8f36849f015c8cb90eb00a604bc26290570d2a00ec6e49177025a3f6c09482e305da0a840fc91610abe1634476801b04ae06a412780a101ce090c1df8a4f22f65c8c1e7916a84af43ac6a281b904ae03840a2823123163cdc24e815b146225cc1348a028d2b0b8c0f944c5807645dc2bd860f0ada351401982012b8621dc3e087730f7220141c184c52bd6428c1fa918b048a256a30dc05900a917de3e8977c8b574db417b87c70fe60c5228bc6330c6a46221b7c6c728ed073604185aa828f19143d840fb81f64e5a09dc33b0a2e020c00c8147056604ea0a3c13b0ce20cec2fb861b0a2e04ec1b787170b0616cc9e086b10b0e0cec4d78147017f02fc99241478676) (ReplayFast.packedGroup 6 0x76602c887b02ae019c6cc84cf0aca4ccc2e9833300ae05e400f832f0e2e03340ec859d07610cce26795af29fe129404a8520828b019c02c887b08ae409cb83803b028a2a8c6cc84cf0aca174c2268a45065d05160a284d915ee4a7217ac1b705e61b445d942f385420a44aec92d500e20bccad28129025e13bc0508cd312210b963bf922884f315dc069863519ed076623f90fe836f1b4449386d11eb60a9c15486d105e200ec1ce82e3189e015c0978c2505420a4411881f5036e4c6c1e841b780a60cbc4aa97452c7205e42d689870b9e409c43f81b7030a4ec460e852081af1dac49840c389c236da004c2f1001102fe2b786e308ea1572004c6d10066002415482a707da40bc7e48c2500a61a74314886680671b44019408388de030a019c2a9054e0fb400482911fb20a847fc803320160e541cc90071c86407c2bb85a32802201c0658083056e09e47d9823107ba3bca041d01f0732390c1ca900708223e7c4ae8fc8806700cc2d682a100120a9c7fc82911fb20aa41f68083204a23dc22e849d107632046328f9f056e0bdc9bf8fb3044215ac0ec862a81070aa41508033178e00241538ff907da020c80381792c72407c1e283d9202a55f4815408380a60e6c721901f2e4640acbd286e30a8227cc0588fc880670bc4153800905223f6415493c10e2e16cc7cf8587201600cc721839b200e407c2d1883b204a0f741e283d91de64054ac5902a8067002415393c11f3e16cc2c385790e2e160c15482911fb20a848058ff90066401ca03901f08ae20ec812972320560f841e38ef3202a019c05f932518a60212019c03306ca0fb431a81e10aee168ca00883b100e2034812877310d6222c1c183ad0cbe0fd480a86e30776133c815400985ea0fa4153829100123b8417a82a907da035c0418edd08de2542041c2a70522002477082f506e6020c17282a907da035c37095d90666118c23a84cf1ddd0cce26183ed0ae6197c44d8837086e3bb426783e51ddd0bd617a82a700123b9c15483ed01ae0a4477081491dba0b0417242f5854e0bd419983e31ffd0cce15482a707da035c0a482e507c63eb4160c5cd280e0a8414882a700e24b54aec82f313b6164c30382d12a62244c2de82c114b50bd614880f08107002415482a707da0a4431a808285cb002415382e507920f5c77542e5854e002477483e320190526ac88950810703c4770400985520a9c1f680d70dc20a4404182f500125c8ca03823108ae05241728fd11faa16dc31985688013020c15482a707da035c150829106c608c442083c30b72254422b82f70c6a1b842b983330fde220c44d83132f2619641a6860b0d2e0f442d985790e4200247df900f04d6116c6c843c39f560f3c7d4436381060aa415383ed01ae0a443f98841046218d4370857306c63ff47d492c105ee0ccc390888311361664bc94363879e3eac2dc83331106575cbc943338f82032c31a8b3a85eb0aa404182a707da035c14883e7280e115c118814905ca3f441e98fd685cb1b8431a89510ad216dc7d54149878618447d689511fa5020e15482a707da035c2a8940704621804041878f02920f6c2d241498c8e3ffa041c5510292221c30082a104620aa415383ed01ae1b842b985d100ce133c2e9958b0aca114c00b95af266617142af85b509a60fb431a940703ee020c17a840705ca3e8c7dd8f931f7a0bdc2c0836285cb0ccc290854f05c90cce6498333065d221e03387b780a602120a4c2310c021544a0382a9054e0fb406b86e10f6e16e44a882f72756052480c83db200105261f68573029254f4308884b996a1f5a3dbd4071f520f6c7d6478f92a23ec41f28fa88c030a9c1488551280e3f3c1ed8fd28aa3115c06b82a9054e0fb41488231078618044a885510c223eb2300c2a705220aa41f680d708ae08c41e186e11f4a16e430085690c663f547e983db1f9e5c8c1ef8fd68c0318447e943c387863ed22a8c4570dc215cc31a89510cbe15a444d85b5106e4c4c26184371f5e133c7d883df1f59035e15482a707da15cc15082911f9a180471d878f1fde035c7fb85511fd60ddc22b8fb9041a183c34e884b2ae915a62b988870cbd154671d8fb9041a183c2a840d781ae0a84153878f1fde180471d82a907da0a447e6856904623e9c7dc806706ee0e5422b8ff11fda184405883ff1f2e0f7c7fa97231fe6127464082b726fe13bc15e478f854e0a841e48ff08c030a841538c8b01ae01645a6829100ae007c042818501f65c8c2b4cfeb08670f6c7f840d7854e0a8406b85691fd5035e06b82a1054e3b9415483ed0ba20e6c7fb80591fe21a743068fb905e218a405689f486f70d941bd40d781ae17445d940d785420a9c06b86011fd5035e3c782a1054e3b9471d82911f9a0f5c7f780d707d63fd206bc0710b9a568c1bb92d517e6174c6cc845707ea130c7f9881701ae0adc21984111fd91e3e15082a71dca0a4410e83d705e63fba300c2a1054e15a61f48ee48abb197c9f588b886c707841b1855d0f6e222c066856911e1159e7218e871db6150c75a43a1aa16515c1d0444b866e090a224c5612c8a07e21e1c9511f450956314953283d707ac12a88e31bb61e3c22582531bbe06bc0d48cf10e5208ecb5f8ba92b021482145c6e104e107ae12a86012702544c4718ddb0f1e112c1e18253013a1124b4e80510516)) (q (ReplayFast.packedGroup 6 0x525c6478e2b0462396a021c1291d8a39741e482c11d79000609486d100120a8414882a900860d8c0a180011cee1d040259407072a115c73d805d2e463a041b680bc80bb39fc1ef8e828097010c73c802b08f6190474b80c30d2e15641b6880b079e0ff4305819b1cf90006004802302860a44154804302521b441508001009607fca03845701aa1b84120823100ba45bc2108177006245fc0af84a7009a1e7c3ce87f10f0a0c5c13cc2690091017602186e1280e115c2b9894b04f202c4308835f1112228c02e979286bf008c3d187891b6509e6a03845721c65c8c1ef844281ab008c8aa915721b600c405880490f0e1e8495280d522b25c8c22642418046010c2b986e1048211840788f2d1e5e5c8c1ef8f308483057c0ad8f312e46252c79741ff80020a4486e82790002012c148916300620aa402181430542454c37083630da200243758231213e0d7c23982410b1607fc134826d209e16249e08c0b05de2e5a1afc0310dc2008c239804904831e0c3c387b9111609042c8904f0d2e4f0213cc2910286000437580010522002415480430542454c0a1860b009608c484f85b92f2622243c490dd22c600c4011916501620122120c0310b0207fc9bb404b80020a44154804300120d8c1ca847302860a848a986e10b0e04a436891650096126c17885b3178e05e4b1c82408097012c4d786970b221e3425f404b80a62f1c0bc89dd179a106c1c38ba48003002401182910552010c0a1857306c604a436882a106e611ec1ba880d108e000402582790b0e1c0425f84bd02ae1a5c29f85b3178e05e45e9852b22b509e61b9839e8097002414882a9008611ec01181430ae60dd4403883700021e543b983630dc23a5c06186970ab2155c025957922e20fa4795880b079e0f94305916d22e6066e38b958a8097002414882a90086050c3708e970d2e11ec011857306e60d8c36882a10b0e066a000c2910552010c004847b0046050c2b9837306c61b44150804b0b0e00043708e970d2e066e2d98053178e05e41ed8abb13ba1c0414882a90086002423d81430ae60dd40ab819b04f10006025849b05220aa4021800908f6008c0a1857306ea20443c5867f0542198c000858b06be0e0c793435f85420a441188d2f21b607fc826404b85220aa4021800908f6008c0a1857306ea20443c5867f05421c0495286632e1e0004066858b06be45542038f270462427486d85b90095101e14882a10012008c1548043028615cc38086632e1e11ec1ba88110cfe000495280cd0f16162c1af83838152436a1afc15709360a441548043001211ec0a183730da20a9c370815b018618c40cd8f2f08aa4e246188f5a83370a441548043001211ec0a186e1018615640528231010a019c405826d0d65050e00481290da20a4474380231a8234f4150915f06c60aa4021847306be45a41ca840722ea463c8c180310dc6057c25385410f361e7c3ce87730fe221643c28843062a0c5c4948049098212f4361814303861d4c20d80a70d3212840cd857f07050d7e14882a9008615dc1af440788e60e54b9191752312145c470435f801204a436882911d0e0aa40218473054250049db8701100e2044006815706be1f043c5858b0a5a08c405290a121d2021412f8067112a45e205ec0d525de127405e43fd87fa39e21b1c2910552010c368800905420d8c21a8407231a0f7c8c0440785220aa4021812906c6101c741917f0d3a169c872440785220aa402182a100121b441b18435080e455c226c3df22b510d68c9915f231e101e37184790d3a16449f284a686c70a44154804302521b440048407086a45a48c98e872e4615bc0118363231110d614882a9008615cc203812900120a8421a915322ba39dcb91869d004613741dd443585220aa4021800908e60a840948407084215cc370844d1d0a39e4306869d2e4616441d28e8106da226c44e80d5292e20dc3ba8e23086a1684118849b0afa34bc724444d85220aa402182a1001204a4203842112960e9c14882a900865c8c8c3869d0b4e438a210d16522ae39fcb91894b22f9025e9998067012e0212203c37307ef04a41d343f588e6008c4ad43e798fe527a1ecc0cb293d0f5e17b805f043509e6406888b102219fc40380cb02b63e04796847b04f10f1e0ad8f831f1a252c7c7415d82ba057c0ad8f8a82bb3d5c0ae920e87873a9473b86df0c6a15a21ddd1592b423a8a1b1c69d09b90d7e8af815b1e690cce90692850dc24a0a17ac2f502be05747aa42f598e24832179c2ed05c6517c4c3841104a50766791913907c645220dbc3f71d8506d6134890e82e32bcc550825f138905167ae815b23b104be8f6869d23e104a615082a702520514097835e828b04a40a28059072e0e6c36882a105520bc461282430c520b040b8870510ce087438881b5036e308455389cd03b21a74210927883b3497c93e83d71f0106de0a78ccf0d3a47ec1e49216836b1c3cbc68c21139a053a0b8c1450da204a4150824305823652094c145280e115c02c839707361b44150829105520a9c1188629025204bc02b81b702e21ccc1a5872d036a1c14ac089cd02ed05c69d8818502e2007a0dbc05700b221ec48a818502e35c8c07d41458da20024150829105520a9c0db82f305ea016443d8c25028a05c40c2414580b221ec0a282f11546076407d80571229) (q (ReplayFast.packedGroup 6 0x3d4981833f027e2c2c3ce87a70f0a210c3bd8113022201720cdc2a10012000406980030086055c0c382a907be066c2b9802302520a9c0db887f12b603d436b87a3114655d434b89af02f258e429541b78046034ca03839508ae03d41af879d0fb61e14a4e8049056e00b4bbe8caa8337008c88480b107b647741ca91eb254a00c460441878012000c011800101a604a415083a50292480488592a501624c0c3ce82b70f0a10440c3804e8293000c00095a100110406af48c8e81ab0eec90440afab42477a021c573000200240018023008611cc3bb40438252010c2dc80af074a15cc36f83a7000218d400480030046034c0f082a10552501c22b940301ee0adc3cd87a3114655d420880d510d60da4acc82b12e46482206ac02301a603dc3d188a30c6a500cacc906d005e07a402640af8542010c2dc82130ae6000431a80090006008c06981e10da20a4415482d301aa501c1ca84570eee500c07b86db0db21b7c3cd879d0f461f043b980cb106e1e1442188a3293e55d417c8697029221ac2bc85b3020202bc1bd857f0e4601740cd40af872a000c00482a1015e479a0a4c36506d247acb9191e8815f16e42d68101029202c405380af08364404ac183810afe0d020cdc43f23ce05deb918c8f23f9052601180488203086465540d58086084c06a85730006000409486d100120a8414882a9054e3d2c87f81490202161c2d9887f00a605e41794101a3b243fc058861123aa0ffc1e4906723ae4f0496b806700a62f1c0bc808502020f7c8ee80410a4207ec00f41498d2e21fc49040d58ae61c0400440438012010c2b980090006008c00080d3054203543bb80f70dbe1e6c3d1883711460524acc8177046242c48599723072a42bc64790aa82ef3d4c7aa9723072a3d446478f4c82930a847a5823121510356239800880bb008c25e84250091010e2b987008007000409486d100120a8415480031db63aa431a804300ba398c17b949f0fb6032c41e87c51136131475a94072e46115c7678c8f2bda3ae41ca8ed680bb0a84368812900063aa4004829105520a9c0a48567280e035422b805d1dad05260ad82311c690356021800105521b4409480031db618d41508ea900125c8c1188ecf1c6a4fbc9f295ec80bb010c15086d10252000c75480090002034c14882a9054e08c471a802702b603dc2b3879b2e460e5441b8ecf191e3ae2021c2a10da204a40018ea905523b6c0048ed302be1b8c02182311c6a0f84765404385421b440948ea905523b6c0008009017a398a001c00102520024150829105520a9c0018eab0ae6010ca03845700ba3a9436f80d50462395c73485b90786184475040d59c4e387c013877680bb04a4150800300ba08c471383e31d41017600182a10252010cb918ea3280e115c00082a91d5618d40048e5700ba3a9c62a95ed056e226c41b870d191e15f474f84111c99017600182a10252010cb918ea3280e115c1548eab0ae6000414883951d3e323c41d849d106e3934640889b0b120adcaba937f0d2e4f0447b837c80870aa409482a100063aac000800918363a72001c00102521b440048043000618d42b986e10186017406a8e2902b6050c2d584791cb23acc12783d481ab1b842b994072e46115c0a18e3307be38ba02ec0090006000431a86e10186010c094805d02ae057c11880d5280e5c8c22b89511cbd030e015847b018503561188e590efe221c756405d80061b8400081290012150c02e82311cb202f617b83e680bb000c3708573000218d4004940708ae197c025c8a30f460012001c0430012000406981290552017402580bd280e5c8c11884571daa39940af86e5062a1fbc3fa87c10f46086c00180f6817b3adc1ed8ecc80bb38dc02e972307d23ada02ece3707d63b52025c00102520aa405e4043855204a4148836d0002002415380430096501c22b849500ba03542b989510cbe226c44e889f106e1dd44428143029208c472a8e610c1e1a74bc985550b41052600080430096501c22b8951025238c471084370986576471783c91c59050e013815b0eed035602182a902520a441b68ed901aa38dc1f18ecc81ab15b4004800101a604a415482311cea399430782f70b72212c13e405d8086012ca038457055204a4148836d0012000406986d70dc23b4402e827d0fb61e8c41e843709863b3406a815702b6149c71b83c9012e3b0a06ad40708ae0014004405d8dc2501c22b80090002034c09482a905ee0c3c73282311c6e009c07b879b106e10dc26195d91d9a0f24761404b855204a4148836d0012000406986d1054e167471e804b0dc23adc01583750762201c18794a280970aa409482a71c7a0a441b680090002034c0258eb71da200ac1ba8807019620dc13e843705ee130c73283cf2bb23b0a025c2a902520a9c71e829106da0004025800880870aa4094829106da000400482a7008638f406a86e100b90356004800101a604a41548eb7005615d41ba83b1100e056c0658e3704fa02f6118836e80bb15cc025c9510cbe228c3e284c51d623964a4b82311c51010e1ca804b0dc2010a025d40708ae0aa4094829106da002400080d31da23b3475d8c8f1076127441f88391ca61f7440a858904f609f415b82f703f2399401682c1036e0e02021d40708ae0aa4094829106da000400485730292197c44d88370086) (ReplayFast.packedGroup 6 0x2a405890cb04623dfa03fc05f009e002c02180090006008c00080d30da201fca03839508ae02bc07b83e70f3e1e7417b87f10f0a0c5c05f9099017a42fa05fc04f00fe010c057940708ae002400180230002034c07b879f0fe20c5c3ce87850da2017c1ca82310582365405e924d1ed602c401040bd806209e4ad340af80fe501c22b804f072a017c00580430006002400080d30da20a840ad80af046205747b59723254a04047c240af8012010c0af86d10002000c005804f00be01fc1ca80a7a80e115c01180d3254a4d3c3cd82f7106e42fc8688c8f2e46433a03fc0af0da201f402f911b017a09cc027800b0086000400482a105220a9c0ab864b014e08c402d90bb00fe527c3bf87d724521fc46d083bf0dd20c4ca0a8756815f1b4403e805f223602f4027800b00860024001800102520a8405782311eca02a4062911b017e233c09d93c1115625a205fc99104e222ac17793c0817b01f402f804f0016010c00180010da2002415082a9054e014c05380af04623d940548179178e11cc4ee40af817a42ea053c1570c9608c404290bb00ce0b9203ec043001600240008003004611ec2bb8cfa80bf00240008003001615cc02186e107e9013e004800300160004ad080430016017c37080010c6a0024061807d0086002c02f804f000200240539119293e1f5c44287f1256e1b842b98231062642e42dc85df04ca085a053c07d009e010c00082f7046242e203ec0430016017c3708573000200240018023280e115c4ad405f809e002c021800900060004368823100be0bdcad090d280bf017ca0384570002002c00487130005017e00580010012017c03e949f0fb61f14262407d8002002c31a80430012030c187854280bf1b44000800b000601f4004405b8086000436882f7046242ea027c6d100b6002400080030086002c02782a90b3a017c03ed5a12481017e02f815b01a611ec1d8405f8c6a008c0698f8d1eca11ec05f83b106ea030c0ac88070dba51941ec405b8da20aa4027859d0002002c31a804300060024370805b018656847b1405b8dc211cc0a1404f80120004005804f0ae6501c22b80030046010c370895a809f002c00480030002568402797230086000c004800101a61b441548f8d078e016a027d40708ae002c02180090006008c00080d30da20a840ae804f0dc61ddc2b78f8d00b700840549144809f5684941402d8c522632005c009000602bc05380430046000406981290552013c0169407072a115c07a879b0f3a1f0406587850016016c891909b2b4e0bdc2dc821704ee09140f282b726fe412a02dc3950012000406980030046501c22b80f50f361f043ce878500161b44154823103b1002e00480030086008c00081290552002c02d823100be0124018924f07c63db202fc0b102c1002e01182f70b72085c10d800b01aa162a02dd0cd218202c40ed402d8046034c0f0911d00fa08c485e82f700b61e6c0778157110e48ac1b383d700be1f243e387790fb200b4017827720ee0adcbbe405b8b720bdc3e080cb058e085c13b805b20ed01f60118f671bc2056c03e404f815e0fdc00480030046000406986d10552501c22b80f50f3a1e1408881d9009e3e3c1f1927a809f08340278c471f010446004800101a6000c011940708ae03d43ce87850eea1e7c442879b01961f0402186d105420a441548231022215b409791392136183417b85b904fa177c31b83592e4644fa097d48f009e15542ab8b3b2199044686a8525228e0bdc058821b0016012206ac25f009102be05380090006008c00080d30da20aa4922940708ae03d43ce8785015e4a2493e80090002034ca0384570006008c07a879d0f0a1b44154804f229102be1ca925524fa00c402480b12291029e02180090006008c00080d30da20aa41538373014e168c9db80f50aa61e6c065827d05ee435c11887ce814f15d40048be50001016e12282b726fd010e15086d10552010c90b805b23c615d4004800101a60a9c43f93b680b7016ca03845705420aa402180090006008c00080d3072a485490280f50f3a1e14887804f841a02c4027405ba80e115c15082a90086002400180230002034c8f8803101ea1e743c28049240a02c488740438542002400080030086016c60d86350046034c15482a7015e05248ef887f280603dc3ce87851436029a057c2a100120004001805b183602bc021807b00b60a8400480010006306c01180d301aa4a92053c2b7014d0356981879d056e1e14053c04f0092079c016977d20cd017610386aa80b7002400180010da20a8402d805d2b42484a02ec05b280e115c02180090006008c00080d302521b441508291055215cc95295a12606256c3cd879d0f460adc36f8333106e1e1445197232aea0354647812f0822053c83680ab1951016e02180090006000436882a100b615cc1ca940708ae008c06992a5036e256c3cd80ab0dbe20dc8f3817723fd016e90180ab036d010e00180010da20024150804300b64434ad09213240602c40db405b85421b4402191e10002306c0044043830e010c0ab80090006008c00080d303c20a8402e8f4f014e501c1ca81b708ae479c05280f506ca00c4042879b00b61dc2053c00100120a8460d91d880bb0a8434080430ae6002400180230002034c1ef819b037a02c40538c1b26a6501c22b934f12b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3372056c04d03922aa204cc01b17f501be280817c808717ec49840118002010c0089597011d014631489cc80230044056805300aa0a7402182af00b62424612805700a2023c05885e90c522464037401180a2010ca89801100a6015458982550bd1014602680ad03aa010c02b8d5704a6087c06c4043815a0004028831d087a010c0ea86432b024a5c146407d82124ea2021c04300a20c7405683970002004402985e900ae0544a778a2b0ad60c1c140829d17d2365a028c001002201441578b13000217a421e80ad0086014415786b7072e014ca9681d52b02190c3948b0f13a1014605e8629017a0144ad18001121202b40218c25072e17a452e940700a6273455395350185014602182432b2202b40218629000217a4029803f121230941cb80511986253c43d978d00de19d43358b5506b90146029803f0002242461280110d6e2c4c4a78a6316a60264064952d0bd1010e03e82ad000201f40288295008501f60288001015a004402980ef007e010c02b823f00a600fcaac86b716265c1c078801f1b36047403e40f180ce249a077c0010bd22424028843d002203bcaac86b7162603c40658a6281e3014c553952c81df0004056805100221adc58980ef01e2010a077d559053603ba078c7d300ae3372077d70704fe01f424b819701ab014c02a8242819704144a740c78486568c18c40b1809a014c0e4894f007e049c47480690485014621e800105660abc61280b100a2242402985e9129e030e530842712d901be5308da912d90146058806f00020a741578909184a0acc21e80530cea19c402a85e9154e253c02895d1139a030c6c740519c82004406383af00a1031e0088d9d1432361c102911908e23f1a061cbf310f6112a058c0b100de10f400080530e5e1c9439886d30ad616541c485e92b022732058c29d055e1f4c46b82b300020484243406f815a000414e82af12123094159843d002218ec31e86670cda19ac058806f145602fe02b815080df3094468806e816308c4180806f03924ec407d828c80a343e48778f111f6e43642b8815b01a60ec2021c0110922172a013c46f08e20fb2008c001184a009c00882b3055e242405e87050186574c3148051011e234448c8a60802302fc05e8cdb018602c4063802723a202b401d91b306ca41842c0801120c208ec11e8295045e3d14063914f214e15cc31a9314804f02c40fe80cb1f3a010c11d82af047a0a547819087018e414c013857308e655fa021c0b103fa032c7ce8c2500a6242402a85e90186031c31486111e0623440ad80428197336c05fc0b1015a186c06380cb03fa41cc05f83e91e05032e05880bf015a186cb4740c7a39e07f484240bf815a02c4029823f007e031c0fe91a9239e308c7f391a9079e02fc8dc40c7816202b4029803f1f3a41cc11f90850aea02fc1e7907a817f11c405f40b18416080405880011df202f406140bf80ce02fa061c7050462355c12940bf80a6015c00f80cd0762055c04240b1816202f630d80ac81630804105800120c60f8c2f440ad816202f410580ac817b02f40588e5103fa02b205ec0b1041202b2058c0b1015a083c10190488163391c7388205015b00045a140a78dee49741e69274813f000415a40338bf654c404f402d814e3fac0168ff7073600cc09b402d9fe23ee43688ff90c1e165c029862901623e5c1008c25005a0cbc0568ee5046207aa058c6d10b2e3ee47fc860f00a602f471d820d016200b205ec6d10b2e18a47dc80a71fd6014c01c83970e0a000422488e711da54c47ee8643041607540d640af9b9a1ce45d140ab82e60cba053c6d108663fe2028c21d00a102662f3814681272dec2ed8b7680ff27742ed89d880fb0ebc55c8b2f06fe2c1202fc4f30125016e10e8390809f1ccc026c73b00021cb402d86b900be013c39f81a306960d142a6804d00a61f5404c404d80b60134a03804f03621cb41a583452cca064449c405b809a000402d405f800201340d881a3281204d2027c04f000233fa027c04f1a360134169805b8736371a027c04f19fa0a740278cfd0536320c65f8d13144208142be8d230d3e18cc2338182809f016c159804e80b728840ee8d22809f0b4c61a404d8362068c0268899000204d2026c04d04e6016c690404d809a09cc1a3834b009e1b4459f8236809f017c510834706960d1403a8231185e0004029804f048e572469382f714ce2b7c134899280bf013451083490696340c02f8075046230bc6738d2b0002091c6a381fd0572299202fc04d04e631241ee8d6c80b7031c02a404f8002338c0278ce4809b013411d80c700b6013c11e8295187e03c469f405b800209cc11e8c44809f28841a4834b068a07f415c8a7b090225fa026c04d047630ea026c27307ba343a024c0230099010e51b826912ed00862c48db4801717e42fe858519d9002629e86b8800712ac69740018012000406980030086002c03f8021061e3864a4f402180fa017c00580090006008c00080d30da202bc010921d08e64a94981934f0f3a0adc02d878508223d9483a802f246602ac0244021815e010c005807f0dc6017c02780030012000406986d1072a029c1188f6b224202a401040af800600c402f800b0086002400180230002034c36880ef0f361e740658785293e012417b80af226e426405582311e4102be02f80030da2) (ReplayFast.packedGroup 6 0x49c034828c81070acc1538059073644e4879803f0536444c3508f19010643821a4c29b21c10d1e937849d24950d1659994f502f50d060cd80fe8667253463343238ece0cf451a4257892e57e404f41ef83de095a06ec1a90f2233c406e4319a20643fc1e7910c825f1434097431788e6129c37186f284ab13c412a8acc80ff27dc03f85db19bd0b9e5e18ba705cd0c561cd940706270424183c001026d0be64a582f7ae4644c215ec2bd2e4e17f46cf42f38dbe47fa11ac0691a59064600080bc81bb0a2404f40bd85e61c9c2fe8d590b1202f4a92946b01ba2ff4a0b821f04420be205ec2f30e4e1dac05e8d590b122d2c3ae876916ae17f447e8d63057a1044a538767026e084c10e94c513f603a408483af097212cc27d8b5b0fd62fd205ec2f30eba1dac3b4872716ae17f402980bd1ac6371409b87a525be505ca33819108220724a6282350212111211ac2351b8204241c740bd8bfa0bdc05e42f98bfa549438a856a817b17f4a9280bc85ef023c6ab827d093d0bce36892f28177071405d42ef86220d82173c98f13860b544d542c78256066c06c42c19fc60b041638fdf05cb0e6c09b42c19f6e0b1c1608fde858f0f7477183db047e3fa2160cfe3058238e402c82c71fd20f241ef83e31fc23f94771887b02fe07fa163c2c10c3638e2160c6d10c523fa47f18fe7041a184c1ef8fe519860fb435b869d15a909362d88bb883db0794126871d03d9020e31a8082857f19b42fc42b5a4ea1b8493b41438dde1be40a142b18a1a5e9211bd4e7046d0a8688d8a4122210a4608484d08503067426440cb866a032a13ec001036600e412b9290840b08144ef898a84f7074c08c8c8884f344d41078e6c81bb0374476427780a6291a139c1f30021099600a890a84ab13f4563424f863a0a1c04f4247831211b47dd424180a600fa060c0c1013d029e053870884733734134823880bb0174ab4423780ba1eca115c05d10e1086633588f881630cec05842179efa183c7bf40db883a4a44010405d80ba036c01584710a6614bc25e8847101a0dd42ba821880bb230c06d805d1bba08aa06dc21701b508aebb287c2825f1bb4393812e84331b443f1412f8e4a04ba10bc2b300b905ee2b8837480bb1ef402e817b08de230a0bdd59100bb017410c880f0da21f8c3de817b118608ac3e18431106e226ca03848b042e036a115c05d02f65c8c461417b80ba086440786d10fc61ef40bd83cf110e1f2a0bdc57302ae05ec38080da8437016443d4217a5de08ec340405d8da21f8c42d805d07ca230a080c059007d017642d82170da21f8c3de8219101e086c43a805d072e35743c9405d916221d436f85310a6614bc1d2869d09762114423884310b221f444e850b00ba301c1e9815710aa18c43e5887b04620404a85421b8a6a14cc297839b072a22c4658879284331b443f1821907d6216a10cc7bd0da21f8c10c83e91185086610c97230f850866299852f08ba10c441c884309761a84000882a842f11ac3de42078d3e15dc6db93511012155c43c420592a62a6c12f8aec840320a442684030e32132a026c04d0e5507fe49b894e83f7015c4748a8083d708fc89b41e79d323a441f18e2483c30cd40584175802a05d20c0c1c927622512058c1170302015c0298055025a02c20c0c001129d045e08284b1022e21bc0e483351ade06020edc05305cd076617789d4830f014c02a81db160607644cc80f9160210a40f085af14da09b40f58ae903ce061c09b90f305aa0a6c9eb8adc830f44dc0ec82d30d5a1aa4465913909ca1b7c0c38b0683d733440ec41e783b207840d98b0d15ba014c4cc81db160629b413680f9160210a40008c2521e60b5457441e183b229b40f080112ad60bac9eb829d0d6d07861d2950b0021076e04881d983b2309457441d983b2076cb1c8b0083b7014c4cc834d03b607645828987084a25844658b0709fe13a425b875d14262bfc57e966b279e178498e41d980a63094adb8ae916062c144cc805503c2079c580842903d62bd40ec88cb096e139457e84fd29fe2c1c19d94be83d72c0c0f38b01184a2ba4582844714d907a6169966283cf0784a1d8b071606176c0298999084e015461295b7226d0786581805303b6284c02a8b0514da167c0f381e1160d079e0298999160630945748545100221940f384e526ae2a9c58041e780a626645818c2515d2582457a85450ffe224c3fe88a92b6e2c143a793a3160210a430e84b70e3a2bf435294ff0c9a4ee20f0cc2515d22c0c02983531331076e6128ae903b32c1416d8a6c839b0cdcb22892b0d6906e60cd80de836f165c00841b18e92552a0d1c31d07f1013602683dd07d24202026cf0507b63c02004c04d0011066e02689c8832f01340e64069809a01a20c8c04d0bed061e02683fa82a701340a94183809a30da0b7c04d02dd05f6026868e82f3013466240d9809a03620bbc04d18b905860268b5e82bb01343a14159809a0e320a8c04d0fcd053e026853c81c301340704035809a00d20a4c04d0919051e02683928287013415f413b809a06e2097d52308725cb2094cbd117be2ddc4698a4a800f01341288006824301342e3411d820a2a02088d42306a629a2080c8e7287903ee118823b0d6903de2fe85390b5a08ac5f640ef8646016a06bc5fd01ad0326335856a817b04dc6e29417043e)) (q (ReplayFast.packedGroup 6 0x2a7456b831102ae050405295650f4e1fa4426881f15560284303941528ce084ca45435d80a64cfc54e8311131a08ec1ae8a8d14aa0cbc884435d80f60c443a681bd104206643d3864d0fd200fc1ae436d80a6263403d933f153a0c443a681bd031a2b242868f8b0476483a1b4c7590a7e06fc1a68053131a09dca1b8385065e217c28d87a90dce2a32052c0a5065e2a743a6819508110d9e2728309286d0d960588a2e86bf542c01941799b46187a09ac7310e4a05e206fc05711ae037c09a413b858655aa070c13b01c222ca1aac6b7016d047e1c3811f288906c60de807b03610aee4f88a7d23f20f148f0418585b6167c15d83550e3a22ba085c10b030906560f0835f032a1394bc6436380aa5d1a1afc33706c60d7c1b284e50a0a2ad402988cc86cb0d7c50383638ebe13942a3435f89ca281427f8cc90a7e0d7c3688675277251fc5df4361827204d402b834086bf1b24368865a86bb33e404f43538e961724a95434b85a60cb6082853a8603059c9e042e1a6ca2e841ca955a85571424453831129b10a4e1cf83150749061619a818483cb260c0f28994830304140c041c7838e07144e14239a2323eec88e9041152e43720e6c1cd1999080e2e18ac283df041423440098d0a00220e8c6d30405072e2f281d0834f10941b8416b800207ba0a9c33711a904f64b281ca81ef50542f19512816f02dc568933f01ee0c5c01780f715aa109c18040f7816e58e456840b783c2282c07b8a8f027e02dc56c830f0e96014c4f3898e81ef000407b830114ea02dc56c81e11416213c0458ad52a562fc411c40f7816e2b640f0853f1bb2282ca67821d153e0c44029898f282a2ab420f80f7286d02de0f08a0b0a7e054c56a873502d60c94029898f169e0a4c1558a9f05c2312c6b4813d033a069c565845116ba232c42f886305a61ea495780b702c6011495942e182a6014c56a898f03c2374450542ab80a6263c0b5815315aa078450594cf1ba10a4e39e886683830734b3d416b83c2282c0b58ab909f62a3c0a98ad503820a8c42f87a900a636f46518813153d05ae547853f02a62b540b58a9f26b62d3c4c781e11416213c27f8a75128221744ea884d05c20cb4565946127060ea455689cf2a2505ae0f08a0b027e0c2c180853f02a61cd40f089e71415054e0f08a0b00a6263c2428a9f0eb20d4c0a9867502d5054e2428a9f06962a3c0b5875d0a7e5a2447d83370d960aac9e7815312560d7414992d286970784505875900a60d2c4c7435d817e2c5a1a9ca8f06970c2c1a440bf817e1e920e6c69103990d2609f89e6865b1b24289832c868b13f4b4c431780a6219a0d4c74b2dad03de052886700aa0874a0b81a9063a5c94a4980f72ea10c06029898e831f19c419b871f031d0be63ad84e3124506c62ed81b085ef11c416042e58ae20d12087c10f26ad0b764c08a8704de2a3215ec55f03e236ea13cc1f304a508962d6856a8407089418041eb833633720f1c14f0b65060e2088d732a15059e19b816682b70cd404f40498002501c1cd8ccb02b60e6c0c18049280e2f9c2448059033e5e344e6419f873610f20c1c39b0c3618a402c815b184a27440afc867005d056e0009407072e01641cd861b177204042098d7d02b61cdc398897a82b754c49ac84131afa17fc301866d013e2f9cb27881d0ca1053662f85be824f1cdc2518414820325345fe40839b96470a024d19b0d464802017c0831f8200bc89c8049020244d415482af21e644143518127029a056c24486732266057c4a78a0a82b72ae445d8cd108d22a520a6c049020200bc89c82a921e609e41cb911f01060abc008894f17fa00e42248dc9184a44d4351829d21c2441428e91310906060c440819f029a232445d8b528203020c08082e50091049eac88048820300bc15491388093444c02486d11a9101260418fc100924384069823f12f215d489b4049805e0a7489c402f805e0404889402f81063f040248e6d004600bc82280010c9a049c882829521c256849819135056e08bc15e412781063f040248e6d000243cc350831722661b4417c91368203020c7e0800121e61a84239857718361aec74b90e1052a4414370815b03d63c62024c02f208a020c7e0800121e61a8423980492226313c2bb8c1b0d76131474b82b721c2204414a877d220a0c4416e4049805e411401c808300022ff40298fc107360e5c89a8055223e44dc0249105052a08bc87085a903e501260418fc1000243cc3508473062e1b848998591114621249b882f6805f020c7e0800121e61a8423981e3005e39b4024802b22260e6c89a8011152e15f48708295220a0c5c8999723175a44c2024c02f1cda078c00090f30d42020c7e0898921c20a54882804900220e6c30d8101222501260418fc1000243cc350898921c20a548828317226611cc024800518fa056c8988f192e46444c11f810197de44da024c0831f82000487986a1005e39b43ce87a10eea203426286ab22260e6c89a402f81063f0400090f30d4211cc011802f040626248708295220a04043f288a305be164418880488203020c7e0802325cd020e66d86d1226e0acc89c8573010639b48898b872802203444582a721e61a84aba834881070acc041913522721a7436891370ada0ab414d910521c21b8431a865911361f040808f1926da424c034c0fd0256) (q (ReplayFast.packedGroup 6 0x14c051896d1842273401b8185068e2d9a02cc48f00020a042418489090e137c02c8675055e01241cd848f0912020c339809b02d2298441a8a250ece298c3f089fd072e19b4326800117fa35f461089cd24e606140d241698c360afc312409b873610f43b7408389125e3203bc40d081e2d541c5809b0cda5a12011c1e70046020ca03402382d25c8c01194090581008e01180771e823cec419849d0062105c2128bcb070105a60b483e307c247320b4cf4707be3d0a03bc3e3236a01dc8e44083a35e3cfc04191bf281211f416080772379059e17a902882cb0b0422f84732395009e013923508e63ffa0a8c52b06b1052600b8136828f1d443528861070904a62278d7c822b27fc12f896e82270cbc01740db948a036a083c68926fd040619294bc81df31d49b440b3820202cc5e4811301de2f7400c82d9020e2f7c08a81db03c2292c5bb929b0ffa1f7c02989d90ff24cbc0f6818710021eb40948a5510422d42094c107022a076c0f08a4b00a6276403d8128822b4cfc0598bc901de051c5ee40b3984a0784525810717be02cc5eb850101de2f7400c810105b22ddc0ed8115119502ce0778bdd020e2f7c3a381e11496014c4ec81d5267e2ddc0ed814906224a6c40087ad00f633cc0b4819301d202cc022955c8203309459680ef17ba041c5ef874703c2292c5bb81db02920404b7a8129127a2d42080c1e11496014c080414983c21424525410781de204c5bb81db17ba0784525801905b6041c5538c9917ad041e0838aa717ad03be07c8bd701de0784525805313b2109427f814916ee50dc465831105a6054c5ef414981f22f5c07781e11496014c4ec8a3f10260c241a98bde828f12dc5eb4133838a17ca08fc11b095d04560298cdf13b1041e029842513b1040603d89d881f701ec15540ef99a2076a073c6d1031d038608284d481b3045407340bb802202da032c189048e445a01ac9cd014d007e01a8164802f005c00f80bb267e1b441cd805903c2560404295d110f61ca4032825b0a6d02ee02c858903c207545a5804e809b075406c401f802e015c0ea804d003e01c60008642809b005cac0872903aa4cfc36880590736006c026891b065e3522026c01b0b1206cc5a58234802f309400b8059009a127c0d993c105d6032c04295d100ca3584b208548809b005c026805900e207840424071805e4e04197401780020e6c30d8f5b0f760e64038801b002e1c5c1df95310782362c02c81fb0176028c29540bb8f76144c4ea8b7f1a91005e02c861b07363d6c3dd839900e2006c2698017009a02ec2778149028e07ec0b3852b068230e205dc02f014b3344197407180ae0e6c7ad87bb000207ac0f080711b16199c0b38c3880e30e6c7ad8057003e01c400081eb17fa07843dd8d7d0ab602940f1844b184a1dba052cd330772250a026c00100b2015c1cc89cd019602ec02c839b014a016452389cd073254c40d9839b00aa01340fe8d488177574455f40a580aa5cd2051c1011af900de04685ef017500d617f82a0803300640f08a088033006455b8035158200dc25a80b6806f00d45608019156e03e42598ace806b00dc07c8037267e075408d8019016e00d4169970110322304b2286930cca4b9413288bf01c100d601a8053131a00dc99f8a9d014a2b5c00c8ab70a0e0c4445388010f5a01ec0b4403580a626340de8037267e2a740528ad700322adc283865301de2b2418881d5023603a440c813305a60c7c35e86c1151a05540a88035094a4fb452a80a281df0c443a686bf09ea0c7c07482d3103102965538037806e2b5c5678019156e12e420580b6806f2b3c3a58019156e13ec08d8053131a06f425c80b7095e5e8c3348aab035a0de40468d51293617d45468a73063a1e0410e88df00b500661ae8acf006e02dc00c84b71582074c14b82ed0033029400c8ad7153a0c441ae8acf0a0200dc05b8053096e2b0408d80ef286e047c0d640ef806e02dc1ae8acf096e2b04052801915ae014c197805501f603bc70b40fba51606b2077c053065e2a74052803700322b5c1ae8acf131a21a4a378803151a229c0d180fb2e01029650481c9020a00641ae8053066a245c0838a4704aa02941698a80814b0cac54e801915ae0d745678053260a2584186832f151a03bc9c59537050a02743da403780322b5c029898d06ba2b3c0e28a47032a06a442f88690f52200c01b8a0910422a346688a9d014a4a6c5648a55065d062e18d8a3e806f014c1ae8acf00322b5c5238037153a04140e48907151a0c344ab82d3123d00661ae8acf03162a743ac8053131a0064184833b064a0db4504418b8662006600c818b036900661ae8acf036a19bc28f80531412144c5648141039a0cc400c82f8839b2824029898d153a1d644f383092e3e1b2c00c8bb4836b014c4c6835d159e071439a80b11412204c54e827706c613941b483852e3e218c434807b039a4abc401970126764c040da8a7286c719d4029836286db0d24546435d832a0d74a9a8a0886bb152c1ae41b582ae014c4c6851b03690d7699f8053014a2b24286805515ae4cfc0528ac906ba0db42ee8053131a01ec22b8f1d065e2954029898d00f63c741978a9d15ae0c447a9874d037a2a3409f88210d36066415587a70f56084c3f492af282a0bec1568aab1dde023420d9587004602d2052c053131a) (ReplayFast.packedGroup 6 0x29142d685b1001628f40298e8b1cd2021409e8e771c9a2ac416582b9016e25fc05e873914f5002e51e8a4500a6002c01080db046205ac4eb82e680b704f40bb80851d16006455893c1147e041c02d809f048203144eb8243138205ac16a89a880b7041c2c4805a810b00040bb8e69087a02120bbce691d4218440534107820e008209ec29b060d029e3688ea8814b0b8c03bc1191831018e7c98fc703ba3ed202ac43d00c601dc02a80490002442c31f80858f62006203bd20123be021403b9212810b48041ed91de80ef08fc1ee8f5480c7480403180491d4e2fdc90983df241a5c8c6619209242a15cc03b802d00022f9c659407780c648045fb921307be5024906406397ee477c90083db2425011e5f3835480831b4452281b7031210f4000823100a6026c0d9843b031e011c0d6809f117a5d1402081b500ee0dccac7808510f61db403180a72c7232ecae7404780a610f43688177036a000405e89552e8a0acc1408487031e28f40179639040a291403b8373008e531409e804110f60aec2d884b714c501060da807706e6063c21e8053014a00040ff86d1148a0204029834b02e62c742c4804111d607e20dac43d031e06b45b186d100a607440008177039a253c140887b046206d415d41d3ac72149a0e8c43d0b5a1b44ba2818f035a2d8c0e98001014a08c40e8809f03c60aec2e78287051227f43da80570659078e000843d014a06b40298067150202120e9c18f0d61074618a843c839b10f41cd81b7835a0c1a0dac6d12e8a0c144aa89fc835b09040c44191953621b454c418f887a08ec0524189814a10f20adc983286e262a052c0010b5a06440ad817700a62fc42e08189045e00bc0c7837300ee04dc05282c8831f1b440b982031eb60d7c54582248313062415680d4831304dc0adc191006e1b447ad818902b60a5412182032b460a1c112418980ae07aa0adc03712aa05dc0ad86d11eb61eec0bb9639187105de36880012e8a02f415982af048605dc01b829d1eb60a0418195a282ef0004b94416f805e05bc7be817706e61b440c4820d15b638ba0b7c00102dd06160b5836a82df06140b781370b122ff4a2c8039093e1124473827c830b3cfc78081851f0200bc0fe82af053a30947a78f2d1c820d3c15c8a7a830b05dc79f816f1dd63c04aff8f2d0d420a547a78e970da206120b7cf3f02de0acc7c0416f831e38bc0bb8577280211bc350880d111655d40b7418f82ee0acc7c0829b1e5a11bc350849312c60adc24f8f00831300bc3148217003106163708f7e82ef00047ae8037026e3d7495e80a500ee0ab43688f7f1e9e3e042b980011e7e1a840bb8659114a1df416f834f005d05de31a816f85363cb2026c07b009905a6360829e82bf140432b41459aae4a42098c46f0981028e17880a31b1204da051c0a307362564a0340af816228e2012c02506e902ae29187610a5502a62ed8b98814b02a400a82ad0da202ac95e80a505e64812055d203257a0292054d409002902964f582b481474af435b40838c1e006203bc015006e0004017831500ee08241058ec880ef3a4410691c080b71a9c3338007083a0daa01fc001007b00dc09b4031859a31ec30b94bf18c10056018803d03220054017803b135e1b44919803d002a00c42c38053005e00fc5219513282a181c1108007045e058417492350516476201fc6d100a6016c156803f17c2090a02dc001005e005401d8136808f00eca8580aa807b01dc00a80310732161c029802f05a6542c0b980a50b6500c621e9231005e1b445e78015005e00ec00c820d1d5d005601780310da20054918843d179e0064106820b036e3abc34a91a2802b00bc0188053002a309419740158002468c0178031002a06cc83881fd0da22914a2e848500a65314b1c82052ece02bc2c640158da205cc0189457007a0054522802126fe0b142c491a300a60a0c2b58047010a05bc1a540478406325a018c0012a62486c029802f2346020c7ae81311d5e00c410480a9008e0ab414d91d900b60d3c4c184ad13aa1822023c02f01063d7475780a9266e468c104824500a63ffc02387832cc61f040518969216e05146ea823d246504c609880832a6200bc051809b087a006430d8bce814708cc101821f1949026e04d88bf014504c604191a3005e07f41059071246200e424f86d102d6028c7ad8d57058d020e8d18053005e08fc118803f010604c410580a3246104c6051843d179e0062051cbfd0137094c1b59645093d020e029803f234608ec8ec802f04620d5c11f8eaf041204c4196941725220dac00c87290e621b3c5e781e3176e27f203bc0012345014664d951926ad013620d94d4806f0e6c00080370d6e501c0268053072e1b4402b8629184a026c0848bfd00b211240f980a302324ea402840598d6e00441298b8d016d0136034800117fa0a041179559006e0e6c35b8053046618a41cb805701360134a0380512a62020c03b404d80ae00045fe8281045e032caac804907362a9c9d4804d03aa046410f822302ee016204dc68b02bd00de01b940681072e746484059802227f201bc1e1184a0e5c33682af053a00041cd80590e5e1cc401b87d303a223642b58595007255ac10e81f4806f0e6c02c872502d20e5c241872f09520abc02486750cda19cc041864d000201144fe8a63144a20d453087e10ece)))) (q (q (ReplayFast.packedGroup 6 0x98c02e825f04ce006451e803301462a4a021c05d2ab2029403b8939000e58e40218284814b01bc02e825d014a09f406e86b1014d0376065806f04ba001c05280bb0dae09f406e8205034212e4108810904c903760c780a580ba556203bc05d000e029403b80b7051628f405d4077814a017403b9559042d01de02e95590022542c037827d0da2556c03b80fb0ed20814a6284b7042101de02e80dd0dae004413e86d101fe037caad97512cf201dc15a40ff819604ecab5829d04fe0ad45f340dd814a017406e80ff04fa1b1c05340ff947a5e6413040dd835a275410b40a5869a10f449c406f80de029407f8010814b037405280010216010c0da410b80ba02940008a3d000e03740d081b281ff01740528001147a001c06e81b3024606840da40dd814a01745b1806f01ba09a4052803315ce107c02040dd81ba58e405240fb8da2189a06ec0a5090a0812052cc25127101be61280fb14e208e449c812f01fe037453480fb14e2001c05b8239038a06a44348803127200cc03789f900ba072408280a514ca24b425c830d030e299c08593f1120205d40cb406f81fe037453480fb14e208e400380b700ba526c0378a6705a61ce4666827f0e5e0c0c16187a481ff255449c40fb847201749b189390da21f4453580a38836010202ec0070612017405b80a301fe055c09f8115067e08e40de8329066e24e453480dd0da21d4c09c8a710fa229ac0468dd7032a03ec11b819905a60434329807d030d04e602e811506520cdc06e8939047203fc051949b025f107c0198a6a822b0ca405180ff025e0454131833702e103fe02e8329066a03fa051c32900ba0c74051412f80ba0454133801904c6121409782052936107c0198a92825f017408a82672c72006208ac00700ba02dc1848329066a0c7419b80ff042e028c06e87530d8204bc0db8115037e1d4c3fc88b502be3012097c3292c7224e208ac007016e1fa409c82fb0cf219f413a964b04690176194827d066a0c7419b811500ba09a4508817115be067ca4d841f00662b9a02ec115066e0c7419a827d0612001c0ff81f903fa08f40d982db114e06fc360813f10021fec43287ad0fee22840b4818700ba04bc1028501292a51b41f18338825f1b443e8812f03da207c101405d83f2229c3fc800703661d4c36881b50cf601742f584b7139607d208ac00704ba097c05d81150422063c25b8204831f58e413e411584ba001c12f80bb066e05c43a3831d04160cd408a83090002042414b8169116a04e433e9773031d042608d800700fa04241028665024604dc15b82b9031e00ec0f289470a4e417a0d0c4b7033f58e410241398d820d0c3f4822b04920bf207fc9f913fe098c11240dd954229dc13181ac81472a1c5338263040d001e048800719a224e204ec41903d5001e00080068107015406f8083054901ce07f8018800f001c039803b01460e9a039c4d7000f07bc048809d0b12067c0b584110cc218bc9cc82210d06001caaa8233060208741098959012233440ed8137027203a40dd8072813b067c1108943033e08bc10f866718d609640d7809d19ba03720cfc12b013622da0b9c25311c606bc06e412b855a090406a407380e6044c259812b01b609ac0e8412b84d209b45c0407384e2006416e80730fd603fe112826f13fd037e005820d00a901c602285db0ac61852011d735072a008a021c6d1017a048c021807102e65e9c170407180ae0e640958ba1298a10ac06f81b9044e26ca021c6d1026e0e640ef4033808603fc038819f006600040b9419f8236517ca224033887a01c407f85fb05a20e84019977d1a5e112469b4071887a0e649ac85fb161e068403840ff833e010ca2f81c326b1010e2fd804301fe354c0e1c395087903fea03804380861da43ae81050bf60b4407f81c32f561eda07fc1050a5603fc0e941c38da21eea07fc0ff076a0cca09ec1c30279044e16582a10d5d014e029811282b7014c0ad405980a6016208ac0530229071e02981c683cb014c0f242dd80a60b7216ac053064501fe029807e840b014c10240c380a6030a166c0530cb905c6029817084e3014c13842cb80a620120a9c05302a50b2602985ba809f014c02742c780a625c2162c05318410afe0298a1e8573014c17342b780a62c9a15ac05312d90aae02989cc8543014c6c2426180a6098214fc05313a50a5e02989868517014c492421180a60842144c053085d0a1e029833c850b014c266427d80a6166a132c0531881096e029958e84ab014c947424780a6574211ec053132508e6029897c846b014c4bf422580a625a210bc0531305083e02989b08417014c4d6420780a62602101c053133907fe029896a83fb014c4d241f980a626520fac053133d07b6029899683d7014c4db41e380a627720eec0531371074602989e2839b014c4e041b780a6262a0dac053133506ce02989a2835b014c4c8418f80a6269a0c4c05312dd05de0298976827b014c4ba410780a6268206dc0531375031602989be8177014c4e140a780a62712042c053137900d6029803480c70154107800a80930124016903f221643b487f847100560b9202dcb1300b60b0487790d92a1a43f202dd7070472016c015806307d9016e008805b1f8e41248a3898921cd016e17282072095008658986b70175002e05385d10002021409e8e8b00b6) (q (ReplayFast.packedGroup 6 0xfe00d8b44807b006c5c440358036041a016c01b162100ae00d8a148053006c5c0402580362e5a011c01b1629007e05896f2802f1edc121400d8002002e66d803c800708fc11d801f0006144428c801b000608ec11f801f0cea191411880b10a22096c43b87b700c2091c0068513001e042c00089d5001615846c581f700b1002e120809f00c20a3c00b950b13ca002a00bc01b00020904bb88455092e0c5402c400f800602c41238043001b000c00f82311a5a23bcb5f400b8036028a001c23104760904011800b0086003401b809f02e61a340018292801b008c11d80290462002c0218023003e090434684968017090401f823f000a0904005800d1f75002e011823f000a002c006911c801708fc002802300161b84000800f003e03c43db815708ae43bc35086fa801f08fc002800d87b600ba005c23f000a007c118823b221e00ac02a831521fe002c1f291088017006c8468241005a115c00b84e521fe340403a800b0ae6009406e80a5100e003c00680cf01a21f046e1852d011606f411b402b8b2e08ec01580370002018c023402b8b2e08ec64a823f000a443c120802d003e115c87f8e972df600ac2ab85db1a2900a6120809e8047008c00f866d053a0aa4118823b047e09043db825b110e091c03087d30a92010c612801b09b607ccb298017009209cc4fe40238552020408e401f846208ec120801f004600a40588081053a010c00382a902e632e433b863911b24e6403640298046007c118823b047e1edc4438029006a008c00f80431232358201ac01b280e0a743e9804f26c614ac0af8034809f006c1624029910e501c11d823f0575008e027802900d6008c120837700ca1484267817880d7013c011823f00fe0012027c0290162221a014d4071b4d008e0148765004500a600f823b0046042c14e802926c608c411f804f0a062324a0388870631013e00f823b0046042c0149363047e08c46618072804700a411d9363003e08c411f824103c207540ba8023053a2ca409a80010eda0ebc0814023803609040ea817503c24d8c9d186cd10ee330c04b802302460c64154814916a61a8cb884029848200a4a0380648053007c661823f03c2008c10d8926804709041548136803f0904011806b047600a40f08023046208fc0278083280e007a041d363280e01ce44380830a51013e01481d50476078411f82410c461884123804f0d8a0464147809e805307840118231047608fc03a802901221c3c3228095280e091c443825b1a5a0c6443b8073030d02460f0823f004608ec0a8801b005202cc6d681e1004608c403a81e317b610a4048953b026502460f1808b011a061ca0a8ba480ff006c03f802e810731e418c40738036139405980ab149233d4163406ba80e5c1a014d40704825c1c011c01b004608c411d823f0482001c0218001184a027c0b983d1028a5afc30288e7049e0a0c16284112732020a013c027003600a451b826902ed00a6136826b0311009e00d80728047006c19594070046090401381da8047078411f823b0462008c02180290036501c3db88870452030c15d4029846208ec11f80b10c8a091c6964023808600041ab4005800a01ac739812d048243ec7908037223600a41599149012215dc3508022812301ac7398037223600142378090804736dc406888b004501ae002806b04825024790802f07c24502048c2b32291008eaba829b21d1001600081370002006c00b801b21f63f2401b911b08e200ac8a28c8702f61a8c0488811101a452435b867f1116211caba80f5000a164409890e9019a055c36b85010a7e0a541469141221a55640118223106902460488037223502467e4829d21d2034c238801b06e64edc6438017228901e600d801680d7446c0228d490f7e221c11d818080832a143f68a78806704fc5a0401b8002006a011c5272976298a00dc01b01221b4401180d700863652011c0330082006c04886d1193a18b4b1c82cc803700cc00092d501221b440869755077a5c3467496c3003601aca0b8043004600dc0cd939f019658e45f8817f02d21d8c35b88bb1996056429582af02e201e4464416997e258e40b44023887a2fc40c785b102d2008a0c7c10d0ed2063a011c0910da2008a0c7d70d126104360869639090a10f40bfc5b102d1043608680910da25cd2086c0910da200dca0382b1021a008c21e410d97e204340b4417181221b4446d40bd85ee026a048c09102e200cc0009639019610f41cd8041090a02f4021821b059a35920b8c001173505a61668040803f221c00f41398ce204e20b2c1e1146905268a291190fe60fa410d8f1e8137052402590ef02ca010c01d809b0739059611882332e69052601b804b9d22052474686d11d320f7c1e481e71d2a3a3c6619723110e0a2474d8e9302ae05fc16081650016012c977415fa82a010a0a4c1490da23a620a4c3db1d2104f61788cca82731b440858707121a1bc2097c4590cb5017e046805e8217042c33896ff0da20252091c0010291018e0318d16809b06f4026411585da08b2086c0010499042e36888ce80a701040294109820a2ffa07fc007062d025e10d809681f71b4449140df88460d1202fc41900bd037623d960080db041403640a588f61aea051c2ab005d01de1d484c680df0a1c3b3813d05a9017697f81930265010e000806f0086) (ReplayFast.packedGroup 6 0x1ba200dc6bf00bd003e0ca800f13fe02c455080510036006410b842900950146007810513fd012e36885db203d006e00789ff0032085c9ab886311262174414801b061210a4004874f00aa0de40258a93011a17bc02883a900ae2a843438a99029601c40eb810880af085c00c94510d0e2a62025c00f009627fa02ac00f13fe006410b935710ba20a46778a93009702c4074801b0612003c4ff81c92762006410b935710c6224c550894914d2028446b81750159003e0ab8019042e4d5c43192af08520afc0258a93009a003c0b7404b8032085c4278a6900121a5c9458ba28037015c3688019042e071400d805b150e015402b86d10036012c02dc8f311ea085c00c821d14d206540874057863a2a1c00c8217038a012c02ac0b115421b0406f404b950e006410b8755069227fa01dc03b0e89002605b82f1001100ee07988968073385c42f88a10f5221743f485010d820c3c17d80e326ce09d4074864d0652027a01bc04d0f3231ca018c01100950076184810a8037000c121401380262e6405d8049003628e400e942315e100760098b990176012400d8a39036229545a3401b80262e6400a8b910176012421486d1015213f400d851524e9006e02480150176004c5cc8b91038e24ec431889312922bc427e80a90eaa10a45bc801b16de00c41d481a71ad62d1c360846f003900c65c88711070e59f200dc049002a02ec0098b991722071c49d886311262524578885d105213f40548755085224d4499808d0bde0144201891d2eea0eb42bd826d1ad62d1c360801d0c9e1954a7d4013815e012400a8b9100362de405d884f15e229545a38081002a2e4427b80bb00f601240e382a310be04fc3aa842925fe03b40758863255e208c2618935126602e4439804d010e02243b88807006217642ea80132b960fba018c2a310be208ca0f85ed00260fc200dc6d10a2624ba00acd35147200545a38049017606c414c8b98802b055436a80152e4a01ca00ac049002a2e640aa86d50176295457885f10116508c4a48a39111a4cbc12582132dcd00560aa86d5042a1d7c287961502020c84aa983250bca192407292d50e1623e40be86752b81004601c801100b6005415482b3058200ec0e78082802b00e414e93d700720aa49768011006e1b441618e4128d6303415980cf03e205ac62f8083003603341464011800600e415480370da2004434b805b055e0acc5fe8057019e4bb4065828104f60b0c72088ff023251ac60688c703e205ac0ea8c5f00360a3406c8015006252fc220806b144a1a8c02a406b8d2e01ac16d81a50d46059c1a84015802a1012035c6970d4612dc5d18bbf00aa0c2c544405780720aa41598bfd055e016c0088697000600dc3688045184a015c065803b13f601ac47e93a911ae01bc3e980c680d71a5c15c8c3d00d9016e14e8038802300e414e8c2500720abc1598003055200dc36880cb0502004416193d702323904b2280cf1a6e31ec97682bd28d6231c0a6801b051a016c00a94be80b7298c06088da80370edc6af4011806e313c01c82a9055e000c368801b0cce002400881210485006e01c82b3016e006c008403980b600e401b800117fa01ac8139707008600ecb228185024901ae0018039184a0244034c6d1011d016e034812a807300e40348039045e027c01b8d9b092e126401c822f00ae0a346c1815d044e087c13d81190cca0b3c03e8291002e095c62d851300d500e604d82950da2010400080bf00b600e409d8bfd0179016e01b807900b502fe0008bfd0086015c05ed29104f21cdca35409b8006035204cc06108360162047c00d1a9101060018b308077309404080431aae1b44003805700de09e40fd88d7051a3374109821d004e4ea4066803b011e544c04182b900da23f4166826d00820cdc48c86448107011436880bd0582026c9db8079184500ee02b80431aae01bc14680cd19ba235c9d48c25007601143688dc92efa020c05e82c10136308c9db40838102001c15c806d11fa09b40d5406f8132087c0f940098032001c06580c9010603e403780d70eaa02fc338813902161bd437e88bb18d6139418480090b2e05840ad932d1982581c54987190be229a40e5832507520ecc0c88a86817f06540648aa10196020c07c80d7003206b448189050eaa01bc0038385286e0c244fe8327017e03bca938a7681af001c00c806f036e2a6c5038ad30272042c2728309288224fc400408381f2020a064c007012f0064033c6d1003f176c002401792b201e409e40158df21c0c05886ef0dfe19ac00a8067003e053c9d38016803f02c400a821b19860e9a00ac66b0e06007c05884cf0a26130c06b86ff0ce20acc14e8015012e08641d981430192163c0944015a80e00540b7829d0002037480f847724e2460c8e18465102e293416c8a0081bb501c1f48014803f007c06bc0d70a1e5764a1d87030dfe019c00b40d78a1e1c0c37f871a8037006c09140b3803602ca00cc01b0031034e00d82dc8127006c04940d1803609c2067c01b02d9030e00d81128157006c16440a5803626ba051c01b09d5025e00d82aa8123006c0ed4083803609da040c01b01fd01fe00d88c480eb006cb4a407380360952036c01b103501ae00d876e80cb006c107406380362bba030c01b16d9016600d81cc809f006c51b404980362e52023c01b171d))) (q (ReplayFast.packedGroup 5 0x540238009000e1b44073801f1725002600a8013018a00240de8164801300540098165002a004c5c88075005e00242cf803716ea0314061801b0da24f0c0188b6b18e6224444b88a9105e33bc1bc88c1298a5c6c33c87270e5e1a9432686532e2a2e4a018c037002a004c5ba8b912786055c03a802f0012167c06280c3003653fc1c396b70cf21c9c590971b0f9a2bb438883a90062225c45686190d4a176c3268b93066e03ea018c07b0a0a1eb43cb882701720fbc0c9847102c5004e01780370062004c05d8b791716139c9ab885d105200ccb3e80bb2d6e23045de8b6e80670024017801b006200dc5bc81c70eaa02ec0098b8b09ce4d5ca488af110ba213441484b3170600cc3438b6e8067004c5c58037014253fc41880330e4e049c46e86bf0d8657640ce8b992aa62d1a019d4ff1062049c2168076806300dc01884b903b900c601b8015006213dc1e584ff06c900c60e2802f0012167c151898510be1ea4018807b006e12e41b2809280630024017859f130a09b466081c50eaa00dc00d86d1026621cc0c98045006212dc01984b90c9a024c5b28b73022e53fc51780950612329a018c02f001209b443980450eaa00dc00d82d303d212e409b8031145d00de00883128067167c5be871d028d00c6074805c805f00bc0188045062500c600a8047009200c425b8028806300bc00a804900ea011c00d811b000200c460c806d009e1a4cb5b94f7199a01840198059011a53dc46092e5007a0de42168b5d09da080442e402f802a011c02484b90165006e00a801b0156011a00dc0ab002a109c062401583c200ec00a8aa700120d6c028805700b600bc01b8b99171602ec00d8b6e806f012c02a85db0c32225c44787ad0f2e1fdc41388a100be01ec01b81bd01720fcc5b481930d7e5b8c0b185d72e1d017e0f5881f0109016e004808101a209b42cf81eb16b2021202bc04b06b60164027802500c200f4024807b037a1d1c046881f02820eac428885310ae22a49578825105a1ebc02680b507e21004ab28209041a1c7437086a480a30054368800300a2015c021808e80af075407b92cd02320b8c1b0405180062a9c00a86d10a52501c3dd403b800600ea025c057013100ee0038068805f06240278a3b145a00ec5194015802a046c008804a802b00bc07c801480972c2415393e0805f0144025800900b6109c136802e80b7036c25a81dc80af109c04e4055814e00dc5b8404b80960146286978c809700a405980f9096a004a007c00700cd00260f0800f15362a9c550801900121d3c10b89ff037a0afc2ed81b102222a1c10e8a5515321afc0c6805f06122a4c96680f704fe) (q (ReplayFast.packedGroup 4 0xac94d831100f61424400931f07b6003c87f401780260054016842500a50056009842700a5004e0038013008600d436880050bb607f455380b103ea07fc2118c9905a60b6c0a981b28027004c5388aa7002e29da009c2390032010c2148015000e004c05b801714ee02c44fc8195286e232c18582d305ae299c0e08a64802f010c04b4015802a204c53b4015802a27e411c81c5003210a401c811514cd004e6688007002627e400ac0430da2001400c80b10029004e009818704720064214804305de13ec53b801d286d004e009832b0026076453b8239038a006421489f90072062c533401380861b440028007047200642148013002b176c53b40138da2042c1b3812e801f08ec047400984d209bc00c40078026003c00a8009000e006c00b8025003e130c0e2807f014602cc25980292f4619a408f842d06f20a7c0308385011a21744318201255e05049a0804f008a0382012c0170026003c0e2801b00fe00240038015003e009401e80b309f212cc0148669023e0de414f8061070a0234b5788630bea4abc0319341008a0384027949b14aa00fa00fc013001e005c0e2801b0012001c3688d070546218c957802f003e28ec5bd804d09662dc408f8b84805f07bc0044017802e0022007c00f0037039c004400f814e016400780088027) (ReplayFast.packedGroup 2 0x403c803b001a0292000cc250022045c0008011026e0acc00380030da2010407e82ad00160204013801317ce0c2c002800901a5002e005802107462ebc007818280270914021400583460012007c251000900260038027001209ac1858064800b309400a8017154e001c009804300461b440f08005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35895 : (runProg 6 (evenMask 217) (s35895,get4 s35895 0) p35895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7131,(R u1 Z3 1)⟩,⟨Z977,(R Z5066 u84 84),(R Z7715 u104 104),Z977⟩,⟨Z2001,Z5869,Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6671,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3800,(R Z7381 u104 104),(R u86 Z281 86)⟩,⟨(R u90 Z1264 90),(R Z5244 u84 84),Z7842,(R u90 Z1264 90)⟩,⟨Z2169,Z6112,Z2169,Z2169⟩,⟨(R u63 Z3037 63),Z6812,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4248 u84 84),(R Z7513 u88 88),(R u90 Z491 90)⟩,⟨Z1495,Z5490,Z1495,Z1495⟩,⟨Z2364,(R Z6357 u88 88),Z2364,Z2364⟩,⟨Z3221,(R Z6925 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z718,(R Z4772 u84 84),(R Z7615 u104 104),Z718⟩,⟨(R Z1787 u36 36),Z5740,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),Z6534,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3341,(R Z7021 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R Z7157 u104 104),(R u1 Z36 1)⟩,⟨(R u86 Z1053 86),Z5127,(R Z7741 u104 104),(R u86 Z1053 86)⟩,⟨Z2040,(R Z6004 u104 104),Z2040,Z2040⟩,⟨Z2886,Z6716,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),Z3847,Z7421,(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5267 u84 84),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u44 Z2198 44),Z6147,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3087 44),(R Z6832 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4492,(R Z7537 u88 88),(R u79 Z555 79)⟩,⟨(R u90 Z1533 90),Z5604,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2395 u102 102),(R Z6396 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3244 63),(R Z6957 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4810,Z7642,(R u79 Z744 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5820,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2668 u36 36),Z6562,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3417,Z7067,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3725,(R Z7310 u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1122 86),Z5168,Z7766,(R u86 Z1122 86)⟩,⟨Z2116,Z6051,Z2116,Z2116⟩,⟨(R u113 Z2952 113),Z6744,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3880,Z7460,(R Z400 u88 88)⟩,⟨Z1375,(R Z5300 u84 84),Z1375,Z1375⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6248,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u63 Z3128 63),Z6861,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4640,(R Z7562 u88 88),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5658,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u44 Z2465 44),Z6443,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3262 127),Z6976,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4856,(R Z7670 u104 104),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z5836,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z6595,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R (R Z7088 u88 88) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3760,Z7340,(R u65 Z221 65)⟩,⟨Z1189,Z5191,Z7805,Z1189⟩,⟨Z2142,Z6078,Z2142,Z2142⟩,⟨(R Z2991 u26 26),Z6790,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R (R Z7494 u88 88) u104 104),(R u65 Z447 65)⟩,⟨(R u90 Z1421 90),Z5451,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2345,(R Z6294 u88 88),Z2345,Z2345⟩,⟨Z3195,Z6888,Z3195,Z3195⟩⟩,⟨⟨Z691,Z4720,Z7587,Z691⟩,⟨Z1659,Z5706,Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6492,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z6997,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4890,Z7695,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1939 38),Z5852,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2781,(R Z6631 u104 104),Z2781,Z2781⟩,⟨Z3577,Z7110,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7136,(R u1 Z7 1)⟩,⟨Z987,(R Z5070 u84 84),Z7720,Z987⟩,⟨Z2019,Z5911,Z2019,Z2019⟩,⟨Z2855,Z6696,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z3816,Z7397,(R u15 Z305 15)⟩,⟨(R u90 Z1271 90),(R Z5252 u84 84),Z7852,(R u90 Z1271 90)⟩,⟨Z2179,Z6124,Z2179,Z2179⟩,⟨(R u127 Z3051 127),Z6817,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4344,(R Z7518 u88 88),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨(R u38 Z2368 38),(R Z6364 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3225,Z6936,Z3225,Z3225⟩⟩,⟨⟨Z722,(R Z4778 u84 84),Z7621,Z722⟩,⟨(R u100 Z1797 100),Z5744,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2624 113),Z6539,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,Z7031,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7167,(R u1 Z42 1)⟩,⟨Z1063,Z5136,Z7746,Z1063⟩,⟨Z2050,Z6020,Z2050,Z2050⟩,⟨(R (R Z2908 u88 88) u104 104),Z6721,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z365,Z3860,Z7434,Z365⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5288 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z2236 u108 108),Z6159,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3106,Z6837,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z599 76),Z4528,(R Z7542 u88 88),(R u76 Z599 76)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5626,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2399 u102 102),Z6404,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3250 127),Z6961,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4835,Z7649,(R u79 Z748 79)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R Z2673 u36 36),Z6567,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3452,Z7072,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3730,(R Z7317 u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z1133,Z5174,Z7774,Z1133⟩,⟨Z2125,Z6058,Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6766,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3885,(R Z7471 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1388,(R Z5304 u84 84),Z1388,Z1388⟩,⟨Z2317,Z6256,Z2317,Z2317⟩,⟨(R u127 Z3153 127),(R Z6866 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4660,(R Z7566 u88 88),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5662,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6454,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),Z6981,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4877,Z7676,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1927 38),Z5840,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2743 113),(R Z6603 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z7093 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3764,Z7344,(R u65 Z232 65)⟩,⟨Z1199,(R Z5211 u84 84),Z7813,Z1199⟩,⟨(R u44 Z2147 44),Z6088,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2997,(R Z6795 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z459,Z4164,(R Z7499 u88 88),Z459⟩,⟨Z1427,Z5457,Z1427,Z1427⟩,⟨(R u38 Z2350 38),Z6310,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3200,Z6893,Z3200,Z3200⟩⟩,⟨⟨Z696,(R Z4751 u84 84),Z7595,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5727,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6500,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),Z7001,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z926,Z4894,Z7699,Z926⟩,⟨(R u38 Z1943 38),Z5856,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6643 u104 104),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3589,Z7116,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7148,(R u1 Z15 1)⟩,⟨(R Z996 u18 18),Z5091,Z7729,(R Z996 u18 18)⟩,⟨(R Z2027 u104 104),Z5954,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2875,Z6704,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z328 79),Z3828,(R Z7403 u88 88),(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5257 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2183 u108 108),Z6130,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6822 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4364,(R Z7523 u88 88),(R u15 Z529 15)⟩,⟨Z1516,Z5503,Z1516,Z1516⟩,⟨Z2378,(R (R Z6376 u88 88) u104 104),Z2378,Z2378⟩,⟨Z3229,(R Z6947 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z730 15),(R Z4783 u84 84),Z7629,(R u15 Z730 15)⟩,⟨Z1808,Z5748,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6544 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,Z7036,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,Z7171,(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5142,(R Z7751 u104 104),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2104,Z6031,Z2104,Z2104⟩,⟨Z2912,Z6725,Z2912,Z2912⟩⟩,⟨⟨Z372,Z3866,Z7440,Z372⟩,⟨(R u90 Z1333 90),(R Z5292 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2241,Z6167,Z2241,Z2241⟩,⟨(R Z3118 u108 108),Z6842,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z612 76),Z4544,(R (R Z7546 u88 88) u104 104),(R u76 Z612 76)⟩,⟨(R u86 Z1541 86),Z5638,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6412,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z6967,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4846,Z7656,(R u79 Z752 79)⟩,⟨Z1897,Z5828,Z1897,Z1897⟩,⟨(R u100 Z2690 100),(R Z6575 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3460,Z7078,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3737,(R Z7325 u104 104),(R (R Z167 u12 12) u36 36)⟩,⟨Z1168,Z5178,Z7783,Z1168⟩,⟨Z2133,Z6064,Z2133,Z2133⟩,⟨Z2976,Z6776,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z411 1),Z3992,Z7484,(R u1 Z411 1)⟩,⟨Z1393,(R Z5308 u84 84),Z1393,Z1393⟩,⟨Z2327,Z6272,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6873,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4676,Z7577,(R u79 Z658 79)⟩,⟨Z1629,Z5690,Z1629,Z1629⟩,⟨(R u49 Z2509 49),Z6464,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z6986,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4881,Z7686,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1931 38),Z5844,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2753,Z6616,Z2753,Z2753⟩,⟨Z3546,Z7099,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3771,(R Z7355 u104 104),(R u65 Z239 65)⟩,⟨(R Z1203 u22 22),(R Z5218 u84 84),(R Z7821 u104 104),(R Z1203 u22 22)⟩,⟨(R u44 Z2151 44),Z6095,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3004 90),(R Z6803 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4196 u84 84),(R Z7504 u88 88),(R Z481 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5462,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u38 Z2356 38),(R Z6324 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3210,Z6898,Z3210,Z3210⟩⟩,⟨⟨Z706,Z4761,Z7599,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5731,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z6510,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7010,Z3317,Z3317⟩⟩,⟨⟨Z961,Z4899,Z7704,Z961⟩,⟨(R u38 Z1948 38),Z5860,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2815 63),(R Z6651 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3601,(R Z7121 u104 104),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R Z7152 u104 104),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),Z5116,Z7733,(R Z1046 u22 22)⟩,⟨(R u38 Z2033 38),Z5991,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2882,Z6710,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R Z7409 u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1321 90),(R Z5263 u84 84),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2188 u108 108),Z6136,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3074 44),Z6827,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4456,(R Z7528 u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 Z1527 90),Z5595,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2386,(R Z6388 u88 88),Z2386,Z2386⟩,⟨(R u63 Z3238 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4806,Z7633,(R u15 Z739 15)⟩,⟨(R u100 Z1854 100),Z5752,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2652,Z6556,Z2652,Z2652⟩,⟨Z3399,Z7058,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,Z7304,(R u65 Z117 65)⟩,⟨(R u86 Z1112 86),Z5146,Z7757,(R u86 Z1112 86)⟩,⟨Z2110,Z6042,Z2110,Z2110⟩,⟨(R u113 Z2940 113),Z6736,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z377,Z3875,Z7450,Z377⟩,⟨Z1343,(R Z5296 u84 84),Z1343,Z1343⟩,⟨(R u44 Z2254 44),(R Z6240 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3122 u108 108),Z6854,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4552,(R (R Z7551 u88 88) u104 104),(R (R u76 Z616 76) u108 108)⟩,⟨(R u90 Z1545 90),Z5648,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6436,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z6972,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4852,Z7664,(R u79 Z757 79)⟩,⟨Z1917,Z5832,Z1917,Z1917⟩,⟨(R u49 Z2707 49),Z6587,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7084 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3745,Z7332,(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1180 u88 88),Z5183,(R Z7799 u104 104),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),Z6071,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2987 u26 26),Z6783,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R Z7489 u88 88),(R u65 Z434 65)⟩,⟨Z1403,(R Z5312 u84 84),Z1403,Z1403⟩,⟨Z2339,Z6286,Z2339,Z2339⟩,⟨Z3182,Z6882,Z3182,Z3182⟩⟩,⟨⟨Z683,Z4692,Z7582,Z683⟩,⟨(R Z1654 u88 88),Z5694,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2518 49),Z6482,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z6992,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4886,(R Z7690 u104 104),(R u79 Z793 79)⟩,⟨(R u38 Z1935 38),Z5848,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u38 Z2765 38),Z6623,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3559,Z7105,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u38 Z260 38),Z3794,(R Z7370 u104 104),(R u38 Z260 38)⟩,⟨(R Z1257 u26 26),(R Z5235 u84 84),(R Z7830 u104 104),(R Z1257 u26 26)⟩,⟨Z2155,Z6100,Z2155,Z2155⟩,⟨Z3018,Z6808,Z3018,Z3018⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4228 u84 84),(R Z7509 u88 88),(R (R Z485 u12 12) u26 26)⟩,⟨Z1464,Z5484,Z1464,Z1464⟩,⟨Z2360,Z6344,Z2360,Z2360⟩,⟨Z3215,Z6920,Z3215,Z3215⟩⟩,⟨⟨Z712,Z4766,Z7610,Z712⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨Z2594,Z6526,Z2594,Z2594⟩,⟨Z3325,(R Z7016 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5058 u84 84),Z7710,(R (R Z967 u81 81) u84 84)⟩,⟨Z1989,Z5864,Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z6663,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3614,Z7126,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,Z7133,(R u1 Z4 1)⟩,⟨Z978,(R Z5067 u84 84),(R Z7716 u104 104),Z978⟩,⟨Z2002,Z5870,Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6672,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3810,(R Z7382 u104 104),(R u86 Z287 86)⟩,⟨(R u90 Z1265 90),(R Z5245 u84 84),Z7849,(R u90 Z1265 90)⟩,⟨Z2170,(R Z6114 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3045 127),Z6814,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4249 u84 84),(R Z7514 u88 88),(R u90 Z495 90)⟩,⟨Z1496,Z5491,Z1496,Z1496⟩,⟨(R u38 Z2365 38),(R Z6358 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3222,Z6929,Z3222,Z3222⟩⟩,⟨⟨Z719,(R Z4773 u84 84),(R Z7616 u104 104),Z719⟩,⟨(R Z1788 u36 36),Z5741,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),Z6535,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7159,(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),Z5131,Z7742,(R u86 Z1057 86)⟩,⟨(R u38 Z2044 38),Z6007,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2896,Z6718,Z2896,Z2896⟩⟩,⟨⟨Z349,Z3848,Z7422,Z349⟩,⟨(R u90 Z1326 90),(R Z5285 u84 84),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R u44 Z3091 44),Z6833,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4500,(R Z7538 u88 88),(R u79 Z556 79)⟩,⟨(R u86 Z1534 86),Z5605,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2396 u102 102),(R Z6398 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6958 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4811,(R Z7645 u104 104),(R u79 Z745 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5821,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2670 u36 36),Z6563,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3418,(R Z7068 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R Z7312 u88 88),(R u65 Z130 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5170,Z7767,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2119,Z6052,Z2119,Z2119⟩,⟨(R u113 Z2953 113),Z6746,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3881,(R Z7461 u104 104),(R Z401 u104 104)⟩,⟨Z1376,(R Z5301 u84 84),Z1376,Z1376⟩,⟨Z2295,Z6250,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6862,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4648,(R Z7563 u88 88),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5659,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,Z6444,Z2478,Z2478⟩,⟨(R u127 Z3263 127),Z6978,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4857,(R Z7671 u104 104),(R u15 Z766 15)⟩,⟨Z1923,Z5837,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6596,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,(R Z7089 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3761,Z7341,(R u65 Z225 65)⟩,⟨Z1190,Z5192,Z7806,Z1190⟩,⟨Z2144,Z6079,Z2144,Z2144⟩,⟨Z2992,Z6791,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R Z4124 u84 84),(R Z7495 u88 88),(R u65 Z450 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5452,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨Z3196,Z6889,Z3196,Z3196⟩⟩,⟨⟨Z693,Z4724,Z7588,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5707,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6494,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),Z6998,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z917,Z4891,Z7696,Z917⟩,⟨(R u38 Z1940 38),Z5853,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u86 Z2783 86),(R Z6632 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3579,(R Z7111 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z7143,(R u1 Z8 1)⟩,⟨Z988,(R Z5071 u84 84),Z7721,Z988⟩,⟨Z2022,Z5915,Z2022,Z2022⟩,⟨Z2859,Z6699,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R Z7399 u88 88),(R u15 Z308 15)⟩,⟨Z1277,(R Z5253 u84 84),Z1277,Z1277⟩,⟨Z2180,Z6126,Z2180,Z2180⟩,⟨(R u127 Z3056 127),Z6818,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4348,(R Z7519 u88 88),(R u90 Z504 90)⟩,⟨Z1503,Z5496,Z1503,Z1503⟩,⟨Z2371,(R Z6368 u88 88),Z2371,Z2371⟩,⟨Z3226,(R Z6939 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z723,(R Z4780 u84 84),Z7622,Z723⟩,⟨(R u100 Z1798 100),Z5745,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2632 113),Z6540,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,Z7032,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,Z7168,(R u1 Z44 1)⟩,⟨Z1064,Z5137,Z7747,Z1064⟩,⟨(R Z2055 u36 36),Z6023,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6722,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z366,Z3861,Z7435,Z366⟩,⟨(R u90 Z1330 90),(R Z5289 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2237 u108 108),Z6160,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3108,Z6838,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z602 76),Z4532,(R Z7543 u88 88),(R u76 Z602 76)⟩,⟨(R u90 Z1538 90),Z5631,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2400 u102 102),Z6406,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3251 127),Z6962,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4836,Z7650,(R u79 Z749 79)⟩,⟨(R u38 Z1873 38),Z5825,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2678,Z6568,Z2678,Z2678⟩,⟨Z3455,Z7074,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3732,(R Z7319 u88 88),(R Z164 u36 36)⟩,⟨Z1153,Z5175,(R Z7779 u104 104),Z1153⟩,⟨Z2128,Z6060,Z2128,Z2128⟩,⟨Z2961,Z6767,Z2961,Z2961⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3886,(R Z7472 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1389,(R Z5305 u84 84),Z1389,Z1389⟩,⟨Z2318,Z6260,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z6867 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4664,Z7568,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5683,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2503 u108 108),Z6455,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3267 63),Z6982,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4878,Z7677,(R u79 Z786 79)⟩,⟨(R u38 Z1928 38),Z5841,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2744 113),(R Z6604 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R Z7094 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3765,(R Z7346 u104 104),(R u65 Z233 65)⟩,⟨Z1200,(R Z5214 u84 84),Z7816,Z1200⟩,⟨(R u44 Z2148 44),Z6091,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z2998 90),(R Z6796 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z466,Z4168,(R Z7500 u88 88),Z466⟩,⟨(R u76 Z1430 76),Z5458,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2351,Z6311,Z2351,Z2351⟩,⟨Z3201,(R Z6894 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z697,Z4753,Z7596,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5728,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6504,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3299 127),Z7007,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z940,Z4895,Z7701,Z940⟩,⟨(R u38 Z1944 38),Z5857,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2806,(R Z6644 u104 104),Z2806,Z2806⟩,⟨Z3595,Z7118,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7149,(R u1 Z18 1)⟩,⟨Z1023,Z5095,Z7730,Z1023⟩,⟨(R Z2028 u104 104),Z5959,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2878,Z6706,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R (R Z7404 u88 88) u104 104),(R u79 Z331 79)⟩,⟨(R u90 Z1318 90),(R Z5260 u84 84),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2184 u108 108),Z6131,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3063 127),Z6823,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4428,(R (R Z7524 u88 88) u104 104),(R u15 Z531 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5506,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2380,(R Z6378 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R Z6948 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4801,Z7630,(R u15 Z732 15)⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6547,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,(R Z7054 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,Z7172,(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5143,(R Z7752 u104 104),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2105,Z6032,Z2105,Z2105⟩,⟨(R u49 Z2920 49),Z6727,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z374,Z3868,Z7441,Z374⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5293 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u44 Z2243 44),Z6168,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3119,Z6844,Z3119,Z3119⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4545,(R (R Z7548 u88 88) u104 104),(R (R u76 Z613 76) u108 108)⟩,⟨Z1542,Z5639,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6415,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),Z6968,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4847,Z7657,(R u79 Z753 79)⟩,⟨Z1911,Z5829,Z1911,Z1911⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6576 u104 104),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3462,Z7080,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3738,Z7329,(R u76 Z172 76)⟩,⟨(R Z1176 u88 88),Z5179,Z7792,(R Z1176 u88 88)⟩,⟨Z2134,Z6067,Z2134,Z2134⟩,⟨Z2977,Z6778,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),Z4000,Z7486,(R u1 Z414 1)⟩,⟨Z1394,(R Z5309 u84 84),Z1394,Z1394⟩,⟨Z2329,Z6280,Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z6879,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4680,Z7578,(R u79 Z659 79)⟩,⟨Z1630,Z5691,Z1630,Z1630⟩,⟨(R u49 Z2511 49),(R Z6466 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z6988,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4882,Z7687,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 Z1932 38),Z5845,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2755,Z6619,Z2755,Z2755⟩,⟨Z3547,(R Z7100 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z244,Z3773,Z7359,Z244⟩,⟨(R Z1205 u22 22),(R Z5219 u84 84),(R Z7827 u104 104),(R Z1205 u22 22)⟩,⟨(R u44 Z2152 44),Z6096,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3007 90),(R Z6804 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4209 u84 84),(R (R Z7505 u88 88) u104 104),(R (R Z482 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),Z5463,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2357 38),Z6326,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3211,Z6899,Z3211,Z3211⟩⟩,⟨⟨Z708,Z4762,Z7601,Z708⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z6519,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7012,Z3318,Z3318⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4900,(R Z7705 u104 104),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1950 38),Z5861,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z2820 63),(R Z6652 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3602,Z7122,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7154 u104 104),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),Z5120,(R Z7734 u104 104),(R Z1048 u22 22)⟩,⟨(R u38 Z2034 38),Z5999,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2883,Z6711,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z341 79),Z3842,(R Z7410 u88 88),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5264 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u44 Z3083 44),Z6828,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4464,(R Z7529 u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1528 86),Z5596,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2387,(R Z6390 u88 88),Z2387,Z2387⟩,⟨(R u63 Z3239 63),(R Z6953 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4807,(R Z7636 u104 104),(R u15 Z741 15)⟩,⟨(R u100 Z1860 100),Z5817,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2658,Z6558,Z2658,Z2658⟩,⟨Z3412,(R Z7061 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R Z7307 u88 88),(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5147,Z7758,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2112,(R Z6046 u88 88),Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6737,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z378,Z3876,Z7451,Z378⟩,⟨Z1364,(R Z5297 u84 84),Z1364,Z1364⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6242,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3123 u108 108),Z6855,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4624,(R Z7553 u88 88),(R (R u76 Z617 76) u108 108)⟩,⟨(R u86 Z1546 86),Z5651,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6440,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z6973,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z758,Z4853,Z7665,Z758⟩,⟨(R Z1918 u102 102),Z5833,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6588,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,(R Z7085 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z194,Z3756,Z7333,Z194⟩,⟨Z1181,Z5186,(R Z7800 u104 104),Z1181⟩,⟨(R u44 Z2138 44),Z6072,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2988 u26 26),Z6784,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4036,(R Z7490 u88 88),(R u65 Z437 65)⟩,⟨Z1412,Z5431,Z1412,Z1412⟩,⟨Z2342,Z6288,Z2342,Z2342⟩,⟨Z3188,Z6883,Z3188,Z3188⟩⟩,⟨⟨Z688,Z4696,Z7584,Z688⟩,⟨Z1655,Z5696,Z1655,Z1655⟩,⟨(R u49 Z2522 49),Z6486,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),Z6993,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4887,Z7691,(R u79 Z794 79)⟩,⟨(R u38 Z1936 38),Z5849,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2767 38),Z6624,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3560,Z7106,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z3795,Z7374,(R u38 Z262 38)⟩,⟨(R Z1259 u26 26),(R Z5236 u84 84),(R Z7831 u104 104),(R Z1259 u26 26)⟩,⟨Z2156,Z6106,Z2156,Z2156⟩,⟨(R u63 Z3024 63),Z6809,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4232 u84 84),(R Z7510 u88 88),(R u76 Z486 76)⟩,⟨Z1470,Z5487,Z1470,Z1470⟩,⟨Z2361,Z6346,Z2361,Z2361⟩,⟨Z3217,Z6921,Z3217,Z3217⟩⟩,⟨⟨Z715,Z4767,Z7611,Z715⟩,⟨Z1782,Z5737,Z1782,Z1782⟩,⟨(R u49 Z2597 49),Z6528,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7018 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z969 u81 81),(R Z5060 u84 84),Z7711,(R Z969 u81 81)⟩,⟨Z1990,Z5865,Z1990,Z1990⟩,⟨(R u127 Z2840 127),Z6664,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3615,Z7127,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7134,(R u1 Z5 1)⟩,⟨Z979,(R Z5068 u84 84),(R Z7717 u104 104),Z979⟩,⟨Z2015,Z5871,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6692,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3813,Z7395,(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1267 90),(R Z5246 u84 84),Z7850,(R u90 Z1267 90)⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨(R u127 Z3049 127),Z6815,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4251 u84 84),(R (R Z7515 u88 88) u104 104),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1497,Z5492,Z1497,Z1497⟩,⟨(R u38 Z2366 38),(R Z6362 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3223,Z6930,Z3223,Z3223⟩⟩,⟨⟨Z720,(R Z4776 u84 84),(R Z7617 u104 104),Z720⟩,⟨(R Z1789 u36 36),Z5742,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),Z6536,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z7025,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z7161,(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),Z5134,Z7744,(R u86 Z1058 86)⟩,⟨(R u38 Z2045 38),Z6015,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2906 u104 104),Z6719,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z353,Z3849,Z7424,Z353⟩,⟨(R u90 Z1327 90),(R Z5286 u84 84),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2230,Z6155,Z2230,Z2230⟩,⟨Z3093,Z6835,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R (R Z7539 u88 88) u104 104),(R u79 Z557 79)⟩,⟨(R u86 Z1535 86),Z5606,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2397,(R Z6399 u88 88),Z2397,Z2397⟩,⟨(R u127 Z3248 127),Z6959,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4812,Z7646,(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5822,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2671 u36 36),Z6564,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3420,Z7069,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3727,(R (R Z7313 u88 88) u104 104),Z141⟩,⟨Z1129,Z5171,Z7768,Z1129⟩,⟨Z2121,Z6054,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6747,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3882,Z7466,(R (R Z402 u88 88) u104 104)⟩,⟨Z1381,(R Z5302 u84 84),Z1381,Z1381⟩,⟨Z2300,Z6251,Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z6863 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4652,(R Z7564 u88 88),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5660,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2496,Z6446,Z2496,Z2496⟩,⟨Z3264,Z6979,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),Z4858,(R Z7672 u104 104),(R u15 Z767 15)⟩,⟨(R u38 Z1925 38),Z5838,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2738 113),Z6599,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R Z7091 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3762,Z7342,(R u65 Z226 65)⟩,⟨Z1191,(R Z5209 u84 84),Z7807,Z1191⟩,⟨Z2145,Z6080,Z2145,Z2145⟩,⟨Z2994,Z6792,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),Z4144,(R Z7497 u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1424 90),Z5453,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,Z6302,Z2348,Z2348⟩,⟨Z3197,Z6890,Z3197,Z3197⟩⟩,⟨⟨Z694,Z4728,(R Z7590 u104 104),Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5725,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6495,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z6999,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z922,Z4892,Z7697,Z922⟩,⟨(R u38 Z1941 38),Z5854,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u86 Z2788 86),(R Z6639 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3586,Z7114,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7145 u104 104),(R u1 Z9 1)⟩,⟨Z989,(R Z5072 u84 84),Z7727,Z989⟩,⟨(R Z2024 u104 104),Z5939,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,Z6700,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z3826,(R Z7400 u88 88),(R u15 Z309 15)⟩,⟨Z1280,(R Z5255 u84 84),Z1280,Z1280⟩,⟨Z2181,Z6127,Z2181,Z2181⟩,⟨(R u127 Z3057 127),Z6819,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4356,(R Z7520 u88 88),Z512⟩,⟨Z1504,Z5499,Z1504,Z1504⟩,⟨Z2375,(R Z6372 u88 88),Z2375,Z2375⟩,⟨Z3227,Z6943,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z726 15),(R Z4781 u84 84),Z7627,(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),Z5746,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2633 113),(R Z6542 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3373,Z7034,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7169,Z88⟩,⟨(R Z1075 u81 81),Z5140,(R Z7748 u104 104),(R Z1075 u81 81)⟩,⟨Z2083,Z6027,Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u104 104),Z6723,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z369,Z3863,(R Z7437 u104 104),Z369⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5290 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2238 u108 108),Z6163,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,Z6840,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z605 76),Z4536,(R Z7544 u88 88),(R u76 Z605 76)⟩,⟨(R u90 Z1539 90),Z5635,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z6964 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4838,Z7651,(R u79 Z750 79)⟩,⟨(R u38 Z1874 38),Z5826,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u100 Z2679 100),Z6571,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3456,(R Z7075 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3733,Z7321,(R (R Z165 u12 12) u36 36)⟩,⟨Z1154,Z5176,(R Z7780 u104 104),Z1154⟩,⟨Z2130,Z6062,Z2130,Z2130⟩,⟨Z2965,Z6768,Z2965,Z2965⟩⟩,⟨⟨Z406,Z3930,(R Z7473 u104 104),Z406⟩,⟨Z1390,(R Z5306 u84 84),Z1390,Z1390⟩,⟨Z2319,(R Z6267 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6868 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4668,(R Z7571 u104 104),(R u79 Z656 79)⟩,⟨Z1606,Z5686,Z1606,Z1606⟩,⟨(R Z2504 u104 104),Z6456,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),Z6983,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4879,Z7683,(R u79 Z787 79)⟩,⟨(R u38 Z1929 38),Z5842,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),Z6608,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z7096,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3767,Z7350,(R u65 Z237 65)⟩,⟨Z1201,(R Z5215 u84 84),(R Z7819 u104 104),Z1201⟩,⟨(R u44 Z2149 44),Z6092,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z3001 90),(R (R Z6799 u88 88) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z477,Z4176,(R Z7501 u88 88),Z477⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5460,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2352,Z6312,Z2352,Z2352⟩,⟨Z3208,Z6895,Z3208,Z3208⟩⟩,⟨⟨Z702,Z4756,Z7597,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5729,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6506 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),Z7008,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z941,Z4897,Z7702,Z941⟩,⟨(R u38 Z1945 38),Z5858,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2808 63),(R Z6647 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3596,Z7119,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7150,(R u65 Z24 65)⟩,⟨(R Z1044 u22 22),Z5099,Z7731,(R Z1044 u22 22)⟩,⟨Z2029,(R Z5974 u88 88),Z2029,Z2029⟩,⟨Z2880,Z6707,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R Z7407 u88 88),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5261 u84 84),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2185 u108 108),Z6132,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3068,Z6825,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4444,(R Z7525 u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5507,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2381,(R Z6379 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R Z6949 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4802,Z7631,(R u15 Z734 15)⟩,⟨(R u100 Z1847 100),Z5750,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2645,Z6548,Z2645,Z2645⟩,⟨Z3395,Z7056,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R Z7293 u88 88),(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),Z5144,(R Z7753 u104 104),(R u86 Z1110 86)⟩,⟨Z2107,Z6038,Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z6729,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z375,Z3873,Z7445,Z375⟩,⟨(R u90 Z1337 90),(R Z5294 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2245 44),Z6234,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3120 u108 108),Z6846,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4547,(R (R Z7549 u88 88) u104 104),(R (R u76 Z614 76) u108 108)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5641,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6416,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z6969,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4848,Z7658,(R u79 Z754 79)⟩,⟨Z1912,Z5830,Z1912,Z1912⟩,⟨Z2700,Z6579,Z2700,Z2700⟩,⟨Z3464,(R Z7082 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3739,Z7330,(R u100 Z174 100)⟩,⟨(R Z1177 u88 88),Z5180,Z7796,(R Z1177 u88 88)⟩,⟨Z2135,Z6068,Z2135,Z2135⟩,⟨Z2982,(R Z6779 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z415 1),Z4008,Z7487,(R u1 Z415 1)⟩,⟨Z1399,(R Z5310 u84 84),Z1399,Z1399⟩,⟨Z2330,Z6283,Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z6880,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4684,Z7579,(R u79 Z660 79)⟩,⟨Z1631,Z5692,Z1631,Z1631⟩,⟨(R u49 Z2514 49),(R Z6467 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z6989,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4883,Z7688,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1933 38),Z5846,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2756 38),Z6620,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3553,Z7101,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z247,Z3774,Z7360,Z247⟩,⟨Z1235,(R Z5220 u84 84),(R Z7828 u104 104),Z1235⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨(R u90 Z3010 90),(R Z6805 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4211 u84 84),(R Z7506 u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨Z1447,Z5481,Z1447,Z1447⟩,⟨Z2358,Z6336,Z2358,Z2358⟩,⟨Z3213,Z6900,Z3213,Z3213⟩⟩,⟨⟨Z710,Z4764,Z7603,Z710⟩,⟨(R Z1736 u36 36),Z5734,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2547 49),Z6520,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,Z7013,Z3320,Z3320⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4901,Z7706,(R (R Z965 u81 81) u84 84)⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6659,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3603,Z7124,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7155 u104 104),(R u65 Z30 65)⟩,⟨(R u86 Z1051 86),Z5124,Z7739,(R u86 Z1051 86)⟩,⟨Z2038,Z6000,Z2038,Z2038⟩,⟨Z2884,Z6712,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z343 79),Z3843,Z7412,(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5265 u84 84),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u44 Z2191 44),(R Z6143 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3085 44),Z6829,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4472,(R Z7530 u88 88),(R u79 Z550 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5601,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2390,(R Z6394 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3241 63),(R Z6955 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4808,Z7640,(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5818,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2662,Z6559,Z2662,Z2662⟩,⟨Z3413,Z7065,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R Z7308 u88 88),(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5166,Z7764,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2113,(R Z6048 u88 88),Z2113,Z2113⟩,⟨(R u113 Z2946 113),Z6738,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z379,Z3878,Z7452,Z379⟩,⟨Z1366,(R Z5298 u84 84),Z1366,Z1366⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6244,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3124,Z6857,Z3124,Z3124⟩⟩,⟨⟨Z618,Z4628,(R Z7554 u88 88),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5655,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6441,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z6974,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4854,(R Z7667 u104 104),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z5834,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z6591,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3501,(R Z7086 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3758,(R Z7336 u104 104),(R u1 Z200 1)⟩,⟨Z1187,Z5188,(R Z7801 u104 104),Z1187⟩,⟨(R u44 Z2139 44),(R Z6075 u104 104),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2989 u26 26),Z6787,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7491 u88 88),(R u65 Z440 65)⟩,⟨(R (R Z1417 u12 12) u26 26),Z5436,(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2343,Z6290,Z2343,Z2343⟩,⟨Z3190,Z6886,Z3190,Z3190⟩⟩,⟨⟨Z689,Z4712,Z7585,Z689⟩,⟨(R Z1656 u88 88),Z5701,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2524 49),Z6487,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z6994 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4888,Z7693,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1937 38),Z5850,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2770 38),Z6627,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3561,Z7107,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3797,Z7375,(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R Z5240 u84 84),(R Z7832 u104 104),(R Z1260 u26 26)⟩,⟨Z2167,Z6108,Z2167,Z2167⟩,⟨(R u63 Z3025 63),Z6810,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4240 u84 84),(R Z7511 u88 88),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1471,Z5488,Z1471,Z1471⟩,⟨(R u38 Z2362 38),(R Z6350 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3219,Z6922,Z3219,Z3219⟩⟩,⟨⟨Z716,(R Z4769 u84 84),(R Z7612 u104 104),Z716⟩,⟨Z1783,Z5738,Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z6530,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R Z7019 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z975,(R Z5061 u84 84),(R Z7712 u104 104),Z975⟩,⟨Z1998,Z5867,Z1998,Z1998⟩,⟨(R u127 Z2841 127),Z6667,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3616,Z7129,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7135,(R u1 Z6 1)⟩,⟨Z980,(R Z5069 u84 84),Z7719,Z980⟩,⟨Z2016,Z5872,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6695,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3814,Z7396,(R u15 Z302 15)⟩,⟨(R u90 Z1268 90),(R Z5247 u84 84),Z7851,(R u90 Z1268 90)⟩,⟨Z2172,Z6122,Z2172,Z2172⟩,⟨(R u127 Z3050 127),Z6816,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4328,(R Z7516 u88 88),(R u76 Z498 76)⟩,⟨Z1499,Z5493,Z1499,Z1499⟩,⟨Z2367,(R Z6363 u88 88),Z2367,Z2367⟩,⟨Z3224,Z6931,Z3224,Z3224⟩⟩,⟨⟨Z721,(R Z4777 u84 84),Z7620,Z721⟩,⟨(R u100 Z1796 100),Z5743,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2623 113),Z6538,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3355,Z7026,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,Z7162,(R u1 Z40 1)⟩,⟨(R u86 Z1059 86),Z5135,Z7745,(R u86 Z1059 86)⟩,⟨(R u38 Z2046 38),Z6016,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2907 u88 88),Z6720,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z360,Z3854,Z7431,Z360⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5287 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2235,Z6156,Z2235,Z2235⟩,⟨Z3099,Z6836,Z3099,Z3099⟩⟩,⟨⟨(R u76 Z593 76),Z4524,(R Z7540 u88 88),(R u76 Z593 76)⟩,⟨Z1536,Z5607,Z1536,Z1536⟩,⟨(R Z2398 u102 102),Z6402,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),Z6960,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4827,Z7648,(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5823,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2672 u36 36),Z6566,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3451,Z7071,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3729,(R Z7314 u88 88),(R Z162 u12 12)⟩,⟨Z1130,Z5172,Z7773,Z1130⟩,⟨Z2122,Z6056,Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R Z6765 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3884,(R Z7470 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1382,(R Z5303 u84 84),Z1382,Z1382⟩,⟨Z2316,Z6255,Z2316,Z2316⟩,⟨(R u127 Z3152 127),(R Z6865 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4656,(R Z7565 u88 88),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5661,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6450,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),Z6980,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4876,Z7674,(R u15 Z768 15)⟩,⟨(R u38 Z1926 38),Z5839,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2739 113),Z6600,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,(R Z7092 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3763,Z7343,(R u65 Z227 65)⟩,⟨Z1192,(R Z5210 u84 84),Z7812,Z1192⟩,⟨Z2146,Z6087,Z2146,Z2146⟩,⟨(R u90 Z2995 90),(R Z6794 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z455,Z4148,(R Z7498 u88 88),Z455⟩,⟨(R u76 Z1426 76),Z5456,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2349,Z6306,Z2349,Z2349⟩,⟨Z3198,Z6891,Z3198,Z3198⟩⟩,⟨⟨Z695,Z4732,Z7594,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5726,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6496,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),Z7000,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z925,Z4893,(R Z7698 u104 104),Z925⟩,⟨(R u38 Z1942 38),Z5855,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u86 Z2794 86),(R Z6640 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3587,Z7115,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,Z7146,(R u1 Z12 1)⟩,⟨Z990,Z5090,Z7728,Z990⟩,⟨(R Z2025 u104 104),Z5947,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2872,Z6703,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),Z3827,(R Z7401 u88 88),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),(R Z5256 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2182,Z6128,Z2182,Z2182⟩,⟨(R u127 Z3061 127),Z6821,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4360,(R Z7521 u88 88),(R u15 Z524 15)⟩,⟨Z1510,Z5502,Z1510,Z1510⟩,⟨Z2377,(R (R Z6374 u88 88) u104 104),Z2377,Z2377⟩,⟨Z3228,Z6944,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z728 15),(R Z4782 u84 84),Z7628,(R u15 Z728 15)⟩,⟨(R u100 Z1800 100),Z5747,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2634 113),(R Z6543 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,Z7035,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,Z7170,(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5141,(R Z7750 u104 104),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2084,Z6030,Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6724 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z371,Z3864,Z7438,Z371⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5291 u84 84),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2240 u108 108),Z6164,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,(R Z6841 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z608 76),Z4540,(R Z7545 u88 88),(R u76 Z608 76)⟩,⟨(R u86 Z1540 86),Z5636,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6411,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z6965,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4842,(R Z7653 u104 104),(R u79 Z751 79)⟩,⟨(R u38 Z1879 38),Z5827,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u100 Z2681 100),Z6572,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3458,Z7076,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3735,Z7322,(R (R Z166 u12 12) u36 36)⟩,⟨Z1167,Z5177,(R Z7781 u104 104),Z1167⟩,⟨Z2131,Z6063,Z2131,Z2131⟩,⟨Z2971,Z6769,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z408 1),(R Z3984 u84 84),Z7477,(R u1 Z408 1)⟩,⟨Z1392,(R Z5307 u84 84),Z1392,Z1392⟩,⟨Z2326,(R Z6268 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6872,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4672,Z7575,(R u79 Z657 79)⟩,⟨Z1617,Z5689,Z1617,Z1617⟩,⟨(R (R Z2505 u104 104) u108 108),Z6460,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R Z6985 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4880,Z7685,(R u79 Z788 79)⟩,⟨(R u38 Z1930 38),Z5843,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2750,Z6615,Z2750,Z2750⟩,⟨Z3540,Z7097,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3769,Z7354,(R u65 Z238 65)⟩,⟨Z1202,(R Z5216 u84 84),(R Z7820 u104 104),Z1202⟩,⟨(R u44 Z2150 44),Z6094,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3003,(R Z6802 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4184,(R Z7502 u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1433 90),Z5461,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2355,Z6316,Z2355,Z2355⟩,⟨Z3209,Z6897,Z3209,Z3209⟩⟩,⟨⟨Z705,Z4757,(R Z7598 u104 104),Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5730,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6507 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3316,(R Z7009 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z960,Z4898,Z7703,Z960⟩,⟨(R u38 Z1946 38),Z5859,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2814 63),(R Z6648 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3598,Z7120,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7151,(R u65 Z25 65)⟩,⟨(R Z1045 u22 22),Z5101,Z7732,(R Z1045 u22 22)⟩,⟨(R u38 Z2032 38),Z5990,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2881,Z6708,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R Z7408 u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1320 90),(R Z5262 u84 84),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2186 u108 108),Z6135,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,Z6826,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4448,(R Z7527 u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5587,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2384,(R Z6387 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z6951 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4805,Z7632,(R u15 Z737 15)⟩,⟨(R u100 Z1848 100),Z5751,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2647,Z6555,Z2647,Z2647⟩,⟨Z3397,Z7057,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,Z7297,(R u65 Z116 65)⟩,⟨(R u86 Z1111 86),Z5145,Z7755,(R u86 Z1111 86)⟩,⟨Z2108,Z6040,Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z6730,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z376,Z3874,(R Z7446 u104 104),Z376⟩,⟨Z1341,(R Z5295 u84 84),Z1341,Z1341⟩,⟨(R u44 Z2248 44),(R Z6238 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3121 u108 108),Z6847,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4548,(R (R Z7550 u88 88) u104 104),(R (R u76 Z615 76) u108 108)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5643,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6424 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z6970,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4851,(R Z7660 u104 104),(R u79 Z755 79)⟩,⟨Z1913,Z5831,Z1913,Z1913⟩,⟨(R u49 Z2706 49),Z6580,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R Z7083 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3741,Z7331,(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1179 u88 88),Z5182,(R Z7797 u104 104),(R Z1179 u88 88)⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z2986,Z6782,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),Z4024,Z7488,(R u1 Z426 1)⟩,⟨Z1401,(R Z5311 u84 84),Z1401,Z1401⟩,⟨Z2338,Z6284,Z2338,Z2338⟩,⟨Z3177,Z6881,Z3177,Z3177⟩⟩,⟨⟨Z671,Z4688,(R Z7581 u104 104),Z671⟩,⟨(R Z1653 u88 88),Z5693,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2515 49),Z6470,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z6990,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4885,Z7689,(R u79 Z792 79)⟩,⟨(R u38 Z1934 38),Z5847,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2764,Z6622,Z2764,Z2764⟩,⟨Z3557,Z7103,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z249,Z3793,Z7361,Z249⟩,⟨(R Z1256 u26 26),(R Z5221 u84 84),(R Z7829 u104 104),(R Z1256 u26 26)⟩,⟨Z2154,Z6099,Z2154,Z2154⟩,⟨(R Z3012 u114 114),Z6807,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4212 u84 84),(R Z7508 u88 88),(R Z484 u26 26)⟩,⟨Z1452,Z5483,Z1452,Z1452⟩,⟨(R u38 Z2359 38),Z6342,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3214,(R Z6918 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z711,Z4765,Z7604,Z711⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z5735,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2549 49),Z6524,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z7014,Z3324,Z3324⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z4902,Z7709,(R (R Z966 u81 81) u84 84)⟩,⟨Z1978,Z5863,Z1978,Z1978⟩,⟨(R u127 Z2834 127),Z6660,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,Z7125,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3670,(R Z7156 u104 104),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 Z1052 86),Z5125,Z7740,(R u86 Z1052 86)⟩,⟨Z2039,(R Z6003 u104 104),Z2039,Z2039⟩,⟨Z2885,Z6713,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z344 79),Z3845,Z7413,(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),(R Z5266 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2197 44),(R Z6144 u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3086,Z6830,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),Z4488,(R (R Z7532 u88 88) u104 104),(R u79 Z551 79)⟩,⟨(R u90 Z1532 90),Z5602,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2393,(R Z6395 u88 88),Z2393,Z2393⟩,⟨(R u63 Z3242 63),(R Z6956 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4809,Z7641,(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5819,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2665,Z6560,Z2665,Z2665⟩,⟨Z3415,Z7066,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R Z7309 u88 88),(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5167,Z7765,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2115,Z6050,Z2115,Z2115⟩,⟨(R u113 Z2947 113),Z6742,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,Z3879,Z7459,Z390⟩,⟨Z1369,(R Z5299 u84 84),Z1369,Z1369⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6246,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u63 Z3127 63),Z6860,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4636,(R Z7556 u88 88),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5656,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R Z6975 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4855,(R Z7669 u104 104),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z5835,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z6592,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3510,(R Z7087 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3759,Z7339,(R u1 Z213 1)⟩,⟨Z1188,Z5189,(R Z7802 u104 104),Z1188⟩,⟨(R u44 Z2140 44),(R Z6076 u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2990 u26 26),Z6789,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,(R Z7493 u88 88),(R u65 Z441 65)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5443,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨Z3194,(R Z6887 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z690,Z4716,Z7586,Z690⟩,⟨(R Z1657 u88 88),Z5704,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2530 113),Z6490,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z6995,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4889,Z7694,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1938 38),Z5851,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2775 u22 22),Z6628,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3575,Z7108,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u86 Z276 86),Z3799,(R Z7380 u104 104),(R u86 Z276 86)⟩,⟨(R u90 Z1262 90),(R Z5243 u84 84),Z7839,(R u90 Z1262 90)⟩,⟨Z2168,Z6110,Z2168,Z2168⟩,⟨(R u63 Z3031 63),(R Z6811 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4244 u84 84),(R Z7512 u88 88),(R u76 Z489 76)⟩,⟨Z1494,Z5489,Z1494,Z1494⟩,⟨(R u38 Z2363 38),(R Z6354 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3220,Z6924,Z3220,Z3220⟩⟩,⟨⟨Z717,(R Z4771 u84 84),(R Z7614 u104 104),Z717⟩,⟨(R Z1786 u36 36),Z5739,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2606 49),Z6532,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3335,(R Z7020 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z976,(R Z5062 u84 84),(R Z7714 u104 104),Z976⟩,⟨Z1999,Z5868,Z1999,Z1999⟩,⟨(R u127 Z2846 127),Z6668,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,(R Z7130 u104 104),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35895 ok35895)
