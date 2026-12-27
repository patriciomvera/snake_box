import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s30957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 846774590507466788) (lf 57349)) (node (lf 51129237069845) (lf 927825091357147160) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124085) (lf 136347495825484) (lf 4094124085) (lf 4094124085)) (node (lf 1892515) (lf 107764958068804) (lf 1892515) (lf 1892515))) (node (node (lf 40133852274697) (lf 3293509) (lf 7453376411968333201450) (lf 40133852274697)) (node (lf 794657) (lf 8043681221830785957916) (lf 794657) (lf 794657)) (node (lf 8486466157489772093634) (lf 122604942032908) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1917156) (lf 6272559592575707807752) (lf 1917156) (lf 1917156))) (node (node (lf 11745239183) (lf 3457393) (lf 1098981670956793916) (lf 11745239183)) (node (lf 1360147563759878158) (lf 113254932774956) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 13893181585) (lf 1098983322371915796) (lf 13893181585) (lf 13893181585)) (node (lf 16712130775) (lf 828739301008506892) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990677) (lf 9150404794865009737744) (lf 12147990677) (lf 12147990677)) (node (lf 1098981675520925844) (lf 8265105214304626065460) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51133398278219) (lf 122606955757610) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 882786895388770324) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335431) (lf 3490079) (lf 103360267517988) (lf 1335431)) (node (lf 103914386186389) (lf 8265123213309972791320) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 105012756471820) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007269) (lf 122608834805830) (lf 2007269) (lf 2007269))) (node (node (lf 1812045835) (lf 3391821) (lf 7453367409167124955186) (lf 1812045835)) (node (lf 10773348923200854310916) (lf 8265105201110486532124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012103) (lf 891789698409218060) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200723048) (lf 1044909887320260616) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956873) (lf 3219847) (lf 1044950569250947154) (lf 9731956873)) (node (lf 92487031319406406334308386) (lf 1135030259721961516) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14698602707) (lf 108858027065380) (lf 14698602707) (lf 14698602707)) (node (lf 16712130805) (lf 7231889365801174908940) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642899) (lf 9150287705672744402968) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 963870381587398710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004413779524010034) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 6789203541226405904404) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 115454895603748) (lf 4630814725)) (node (lf 221207) (lf 981870486713892892) (lf 221207) (lf 221207)) (node (lf 175930450837536) (lf 1004396184519131144) (lf 175930450837536) (lf 175930450837536)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453367412465659838520) (lf 7453250302387237781643)) (node (lf 12416508041) (lf 837768490630152236) (lf 12416508041) (lf 12416508041)) (node (lf 50033081278475) (lf 1099000914021089292) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662515) (lf 8560117987306438590472) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570224147) (lf 98960543219756) (lf 5570224147) (lf 5570224147)) (node (lf 31339638579221) (lf 9150512897748741242926) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 134155384815652) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615723) (lf 828739303424589836) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428900450345582600) (lf 6715398552731947221016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11511308765289750364184) (lf 981886980865081402) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778327) (lf 891817741928415288) (lf 778327) (lf 778327)) (node (lf 141304157634784) (lf 7453331363877431509012) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 6936804527508742930474) (lf 4764917767)) (node (lf 1237135) (lf 8264952078723155656732) (lf 1237135) (lf 1237135)) (node (lf 15369543813) (lf 1004413776705437704) (lf 15369543813) (lf 15369543813)) (node (lf 7449960491) (lf 1099005865245966440) (lf 7449960491) (lf 7449960491))) (node (node (lf 702640716170477700) (lf 3440993) (lf 9003056044246666379320) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 1116992771199516716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249052438445024641036) (lf 882786897200971796) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136905641320629) (lf 8560199052099731406856) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83417800140907063963435012) (lf 9150269686876188377104) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325524299797) (lf 9297996781644673400884) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101255881) (lf 122606687322150) (lf 15101255881) (lf 15101255881)) (node (lf 2072701) (lf 8560181039900245147660) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 9297969744653746339864) (lf 6107144219) (lf 6107144219)) (node (lf 11585104750433446215706) (lf 1008916275210747976) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 876647) (lf 945860937725395004) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 9003056024455457079316) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548869) (lf 3424537) (lf 1044932977064558628) (lf 548869)) (node (lf 33537319477269) (lf 83570400526360) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 9150566958536455831630) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1044942872669577284) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143287027277830) (lf 3227975) (lf 8560199070791429079082) (lf 9740205143287027277830)) (node (lf 10805780625) (lf 9298059818845317169180) (lf 10805780625) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 765688908842614796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3178869) (lf 9002920942854914785348) (lf 11745222791)) (node (lf 16040452267) (lf 7516815404) (lf 16040452267) (lf 16040452267)) (node (lf 123159128375440) (lf 105014769303588) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577650871) (lf 945832893064970252) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910035) (lf 702645107706527768) (lf 1677910035) (lf 1677910035)) (node (lf 65424633258023) (lf 981883682330198068) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 1098983323848310826) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 81370034765844) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3227941) (lf 909834881834975268) (lf 1335443)) (node (lf 103914654638221) (lf 9150593950447406153752) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135011022429913244) (lf 127556167467103) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449944167) (lf 1098987173548294214) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3408207) (lf 9002902918560800620594) (lf 5033287691)) (node (lf 30239724199943) (lf 1008892085954936860) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646789) (lf 1004413776973873164) (lf 1646789) (lf 1646789)) (node (lf 202318730371176) (lf 6936741458422261956616) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 100617462112403) (lf 7379508373079091216430) (lf 100617462112403) (lf 100617462112403)) (node (lf 2007251) (lf 122609103093796) (lf 2007251) (lf 2007251)) (node (lf 16712130745) (lf 8560054939110678544396) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026202252887867526) (lf 819738698689380376) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 9150512902146787754038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 122607492628530) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067577) (lf 801722103706828820) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 1099005860212703268) (lf 10000375941)) (node (lf 778263) (lf 1134992876326191132) (lf 778263) (lf 778263)) (node (lf 680003) (lf 860288693024784392) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 1044950575089516626) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217674763) (lf 3359067) (lf 9002893914660080746552) (lf 42334217674763)) (node (lf 1908873) (lf 963869282075574316) (lf 1908873) (lf 1908873)) (node (lf 99740291233316286277107722) (lf 860278798225293332) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315699) (lf 7453331357280361742344) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 136347495456812) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299827) (lf 1116988373153480750) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038389123694614) (lf 860288695038050342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255266907) (lf 7453331359479384997900) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416393367) (lf 783709905562746904) (lf 12416393367) (lf 12416393367)) (node (lf 12416639129) (lf 963880277192048712) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 105015709237304) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 9002857866071852417044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 7748461266753439596586) (lf 11208302727)) (node (lf 1826959) (lf 7379517370382741323804) (lf 1826959) (lf 1826959)) (node (lf 56630687948871) (lf 74773166784520) (lf 56630687948871) (lf 56630687948871)) (node (lf 13355992209000575352874) (lf 630578717038575624) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 85771571798148) (lf 3539297) (lf 882808887232200764) (lf 85771571798148)) (node (lf 8633913991695749628042) (lf 927843783054671916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 136905641205941) (lf 9003056017858387312648) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182836931262867980292) (lf 7379400270195359711248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025331) (lf 8265042163909842763828) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711868569) (lf 1099000915765919782) (lf 16711868569) (lf 16711868569)) (node (lf 68727329235005) (lf 9002920912068589207564) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 8043600154838469885976) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 1008919572671742028) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 1044940129527726140) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 846767993437601828) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 891813885987192868) (lf 286739)) (node (lf 33537050976269) (lf 8043708241229526974488) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 9150593984532266614870) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 1099000917779185732) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004103) (lf 3490121) (lf 1098971775352143914) (lf 13490004103)) (node (lf 319523) (lf 1008892084881031196) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 828739303625916428) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 765686706262540296) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 3342709) (lf 945864779573641286) (lf 9346855575561)) (node (lf 1433745) (lf 1117005965339246636) (lf 1433745) (lf 1433745)) (node (lf 15034024080) (lf 105015708942372) (lf 15034024080) (lf 15034024080)) (node (lf 66528440393785) (lf 6272640659568023879692) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691175955) (lf 6862891440528599253016) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957911) (lf 9150593965840568942644) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 860290894866645042) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 747678908178284564) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 945864778902454308) (lf 1409359877)) (node (lf 846764701413228692) (lf 783712100156801052) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564859) (lf 860268901815189512) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 1004418179181199434) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403029131) (lf 3539279) (lf 1098976173398655026) (lf 10403029131)) (node (lf 12282355879) (lf 1134992876326748188) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 105012756447244) (lf 13490495625) (lf 13490495625)) (node (lf 7986896979) (lf 8560054936911655288840) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187977) (lf 3539327) (lf 1187977) (lf 1187977)) (node (lf 6863008549520194945170) (lf 9150395804158429397038) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443400341) (lf 12818546724) (lf 16443400341) (lf 16443400341)) (node (lf 16712114409) (lf 7453286323483111211020) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143619751945) (lf 927825091356885016) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136309) (lf 1008906379606097974) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861196) (lf 1098983324385181746) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658034801) (lf 7231952420594004721684) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3227955) (lf 9002812839971183280166) (lf 1105927)) (node (lf 1319063) (lf 8264925057125391384604) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 1004406080123928584) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 1098993765584724050) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 3539291) (lf 9002902921859335503928) (lf 42334217805837)) (node (lf 32438747504683) (lf 1116991671687872556) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 1004396185324437524) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867061) (lf 9002857859474782650376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 109962102145096) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 8043600170231632674868) (lf 33538930286629) (lf 33538930286629)) (node (lf 16577650887) (lf 882810541465698342) (lf 16577650887) (lf 16577650887)) (node (lf 16980599003) (lf 9002857861673805905932) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876937) (lf 7379508360984463310872) (lf 10268876937) (lf 10268876937)) (node (lf 136901614280857) (lf 1117002666804346952) (lf 136901614280857) (lf 136901614280857)) (node (lf 12987084341976450695200) (lf 1044957721445335096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 9002902902068126203924) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 7231970447087142141994) (lf 11208417415)) (node (lf 2214830097) (lf 7379535384781250838556) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 1098983321566609416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925291) (lf 7231754255613330292744) (lf 1925291) (lf 1925291))) (node (node (lf 3154255887) (lf 3178857) (lf 8560181066288524214332) (lf 3154255887)) (node (lf 33538124849165) (lf 1135009369000722476) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920488879339913230) (lf 945860935041040404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549813) (lf 6936642381429482881036) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312403) (lf 900799095143497744) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447573) (lf 981883680853688372) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040009) (lf 860290894329774122) (lf 2040009) (lf 2040009)) (node (lf 17249050869) (lf 1044912086343974924) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698111123) (lf 9297978751853001097240) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 1117010363385823308) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 891820484734795844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 828755793682972708) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1044936275599491108) (lf 1204357)) (node (lf 85835946946058649289785356) (lf 8265105198911463276568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810925) (lf 9298167939321234718810) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778560549) (lf 945864779774967878) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268844169) (lf 3260747) (lf 7453331380370105925682) (lf 10268844169)) (node (lf 1400995) (lf 7896134290838605381660) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 882810539720867852) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 882780298319003656) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784712) (lf 3449251) (lf 8560235117180634153034) (lf 1224996691971784712)) (node (lf 30240126951443) (lf 119854284357676) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512453668972421186) (lf 107764957872164) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621024313) (lf 7453232280287582666764) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10268893331) (lf 7895909108658213191704) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 900819986133090358) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331803290) (lf 1004410480989077554) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056383) (lf 6936741465019331723284) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 945866977925742628) (lf 2483134469)) (node (lf 270363) (lf 900805692213264412) (lf 270363) (lf 270363)) (node (lf 175925887434784) (lf 122604673597448) (lf 175925887434784) (lf 175925887434784)) (node (lf 15638257863) (lf 1044946171204460618) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3277139) (lf 846777891189915704) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 1008901980485435436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1044912086343999500) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 6936804508817045258248) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 89620667007004) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 963865983540887598) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443285653) (lf 127550328922148) (lf 16443285653) (lf 16443285653)) (node (lf 141303956185273) (lf 7231952416195958210572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330320810210796666888) (lf 83570400264216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825639449) (lf 9150485882748046737466) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441746460) (lf 1004406083345154104) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056881) (lf 8560117993903508357140) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 882796792604295206) (lf 4764803079)) (node (lf 1269911) (lf 7379508363183486566428) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 891817738707189768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016073) (lf 127558314950748) (lf 16712016073) (lf 16712016073))) (node (node (lf 81000834017453136196747268) (lf 3342685) (lf 945857082992246840) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 963870381587218476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 860290892853379092) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724918087124272316468) (lf 891787499184635912) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161436819) (lf 684626311150501904) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864357) (lf 7379535397975390371892) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843415) (lf 1004413778718703654) (lf 1843415) (lf 1843415)) (node (lf 16846250203) (lf 8560172032700990390284) (lf 16846250203) (lf 16846250203))) (node (node (lf 6789122479188201341064) (lf 8043591147639215128600) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67624059232299) (lf 8265105225299742343240) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843361) (lf 1004410481660166204) (lf 1843361) (lf 1843361)) (node (lf 3350935) (lf 9002920916466635718676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3178821) (lf 7305793452179133595690) (lf 1122313)) (node (lf 270361) (lf 837755300114546716) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 666609717040283660) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 630578720796672008) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3506539) (lf 9002920938456868274236) (lf 5301723143)) (node (lf 1351112876580175884) (lf 1008916274136809516) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 16040714439) (lf 122605479362580) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 8559955859918876213260) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537345173) (lf 6715425569931664982032) (lf 10537345173) (lf 10537345173)) (node (lf 846777897163571348) (lf 8043708256622689763380) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15101141145) (lf 1004411579963850794) (lf 15101141145) (lf 15101141145)) (node (lf 1056887) (lf 765693303332306964) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 7896107267041817853976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1135026961187029068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 1004413780731969604) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 93464662720548) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 882803388063301668) (lf 90117)) (node (lf 33537051025421) (lf 963853888912982040) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124077) (lf 1135043453861691468) (lf 4094124077) (lf 4094124077)) (node (lf 1990891) (lf 107758515617860) (lf 1990891) (lf 1990891))) (node (node (lf 9739988966106397196292) (lf 3342661) (lf 8560181056392919564330) (lf 9739988966106397196292)) (node (lf 10805813401) (lf 8265042150715703230492) (lf 10805813401) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 860278797688422412) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2064618) (lf 6567707497755597504520) (lf 2064618) (lf 2064618))) (node (node (lf 13892722831) (lf 3482023) (lf 9003056046445689634876) (lf 13892722831)) (node (lf 1360147563759845390) (lf 117653516156972) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 15101190289) (lf 1099000914557960212) (lf 15101190289) (lf 15101190289)) (node (lf 16712130743) (lf 846753699786424332) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 9297996761853464100880) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 963869283820683316) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 1044940128319766570) (lf 67626206978131) (lf 67626206978131)) (node (lf 974959) (lf 891794094777729044) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3522847) (lf 1044938474622779428) (lf 1204363)) (node (lf 103914386186381) (lf 9150566928849641881624) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971869) (lf 12818571300) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876165) (lf 1044943978019749958) (lf 1876165) (lf 1876165))) (node (node (lf 2885787659) (lf 3490125) (lf 882803389674061874) (lf 2885787659)) (node (lf 10773348927598900822020) (lf 8265123215508996046876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512009) (lf 1004411577950584844) (lf 13490512009) (lf 13490512009)) (node (lf 202317723713640) (lf 1098953083654012936) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1187983) (lf 3391869) (lf 1098993765584699474) (lf 1187983)) (node (lf 92487031301390908245950482) (lf 136347495825452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14698569875) (lf 122608834625572) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554745) (lf 7305676342096147333132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 9297861658262689251352) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 1008906378532192310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 945860937054306354) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 6936777493816350752788) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 1044950569250865188) (lf 9463472261)) (node (lf 221199) (lf 1008892084880769052) (lf 221199) (lf 221199)) (node (lf 565315) (lf 860285394489851912) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 115461539463250) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3473751) (lf 7748515317645549535288) (lf 1155085)) (node (lf 15637733513) (lf 900818886352863276) (lf 15637733513) (lf 15637733513)) (node (lf 58829979607051) (lf 105013292859412) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577880275) (lf 9002839845076273135624) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 100060054863916) (lf 3422773267) (lf 3422773267)) (node (lf 64325255864371) (lf 1008901981559586862) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672326) (lf 1004396186532397094) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615707) (lf 8560117989505461846028) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122774184073) (lf 7379481339386699038744) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 1008908578629353530) (lf 12416639157) (lf 12416639157)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 7748479269057321205780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 7231952432688632627242) (lf 4765048839)) (node (lf 1564823) (lf 9150395794262824747036) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 945860934235734024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255266891) (lf 1099005860212703327) (lf 8255266891) (lf 8255266891))) (node (node (lf 79174300680324) (lf 3473761) (lf 7305793462074738245692) (lf 79174300680324)) (node (lf 1053944579064422562) (lf 1135007169977434156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1495237412451287052) (lf 1004410478975811604) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 139104933028069) (lf 9002920909869565952008) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182728842672787832836) (lf 702640709660016656) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64324987297813) (lf 900818886621462580) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950551) (lf 1044940128051331110) (lf 16711950551) (lf 16711950551)) (node (lf 68727732084829) (lf 7748542315054057996300) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959644179) (lf 7379517368183718068248) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 9150593976835685220424) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 765703198936973348) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 90119) (lf 3473689) (lf 1098976173398310948) (lf 90119)) (node (lf 51129505521685) (lf 1116976278525280280) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094074925) (lf 8265123247394833252438) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1044957722250641476) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143287027277828) (lf 3260743) (lf 9002920928561263624234) (lf 9740205143287027277828)) (node (lf 15100813457) (lf 927827290380402716) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 860285394758287372) (lf 1646665) (lf 1646665)) (node (lf 7584211051) (lf 7453151213295266594824) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 3195253) (lf 1044942872669552708) (lf 13892706439)) (node (lf 16040452263) (lf 136347495530540) (lf 16040452263) (lf 16040452263)) (node (lf 13826064528) (lf 122606955348004) (lf 13826064528) (lf 13826064528)) (node (lf 9150697582724241866934) (lf 76971988254732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677910023) (lf 6420169582758764707864) (lf 1677910023) (lf 1677910023)) (node (lf 11437512781245968695318) (lf 9150566944242804670516) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 67626072694811) (lf 1098971775352168490) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105591) (lf 1044916484390027284) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 107758314094628) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 9298167903037351002136) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198940) (lf 860264503768612872) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986815079) (lf 1098987168514957382) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033385995) (lf 3440975) (lf 9002920932959310135346) (lf 5033385995)) (node (lf 10847144912193109418018) (lf 9150593952646429409308) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15638012101) (lf 945860934504169484) (lf 15638012101) (lf 15638012101)) (node (lf 1990771) (lf 7231889363602151653384) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 102816619585683) (lf 810743595539005486) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728661) (lf 115461539381284) (lf 1728661) (lf 1728661)) (node (lf 141303956283625) (lf 6789203536828359393292) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1253401) (lf 837753097467297816) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 1044940128856637490) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067569) (lf 8560090972305744085012) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 6936741474914936373286) (lf 13221601413)) (node (lf 778255) (lf 6715398554930970476572) (lf 778255) (lf 778255)) (node (lf 1614019) (lf 828737104602660872) (lf 1614019) (lf 1614019)) (node (lf 66527500755017) (lf 1044950569250971730) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740957921293) (lf 3391835) (lf 7748524324844804292664) (lf 24740957921293)) (node (lf 15637880969) (lf 981883680853491756) (lf 15637880969) (lf 15637880969)) (node (lf 99740291233317385788735498) (lf 1004393986301149204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 7748479262460251439112) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 1008905283517022260) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 6863008549512073887796) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134471) (lf 1004403883113906214) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 7748479264659274694668) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520954912905) (lf 9150368770466037219352) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622839) (lf 981894675969966152) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 101161445851192) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 9002893894868871446548) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 828755796099006506) (lf 13355786375)) (node (lf 8191210140627507527822) (lf 819740899189112860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 122604674056200) (lf 47834057990151) (lf 47834057990151)) (node (lf 1958123) (lf 6272523563778688778248) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3162467) (lf 8560172059089269456956) (lf 1171471)) (node (lf 33538124898341) (lf 1008908577555300396) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197556295) (lf 909832138022010900) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114357) (lf 666609713080860684) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182836931263069331460) (lf 702640711807500304) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103915996995733) (lf 900818889037381684) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843401) (lf 860285396771553322) (lf 1843401) (lf 1843401)) (node (lf 14020102025499227422780) (lf 945832893736435724) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550643867) (lf 8264961083723387158552) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 1117005965339246668) (lf 138001394393259) (lf 138001394393259)) (node (lf 876579) (lf 1044957721713770556) (lf 876579) (lf 876579)) (node (lf 3293453) (lf 882796790993436708) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 909828284765110308) (lf 77978150488493595035746308)) (node (lf 51129237020685) (lf 9150512885654113337368) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 1117010363386036310) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 909835989198389318) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731907717) (lf 3162443) (lf 6936804531906789441586) (lf 9731907717)) (node (lf 352291) (lf 85769423781916) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 1004403881369075724) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 801715503818375176) (lf 7449960527) (lf 7449960527))) (node (node (lf 18143082815497) (lf 3252619) (lf 9002956972751445442630) (lf 18143082815497)) (node (lf 1425552) (lf 117655261069356) (lf 1425552) (lf 1425552)) (node (lf 1728595) (lf 122607894986788) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 6789149493632830849036) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838659603) (lf 7379400274593406222360) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669491) (lf 1116991671688364084) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 1004406082942500914) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 9002758786880050085908) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 108857825738788) (lf 2483101701)) (node (lf 846764701413228684) (lf 810733698323677212) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564855) (lf 666607518017028104) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 111063492952138) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3162451) (lf 9003056040948131495986) (lf 11476770955)) (node (lf 11745419399) (lf 810743593928343596) (lf 11745419399) (lf 11745419399)) (node (lf 1908937) (lf 76972190040076) (lf 1908937) (lf 1908937)) (node (lf 7986896947) (lf 9002776794681489833992) (lf 7986896947) (lf 7986896947))) (node (node (lf 1319057) (lf 83567380365336) (lf 1319057) (lf 1319057)) (node (lf 8929061901273753084066) (lf 9150404811357684154414) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007237) (lf 6376095780) (lf 2007237) (lf 2007237)) (node (lf 136905641238713) (lf 7748434228663000907788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31338296188949) (lf 963853888912719896) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825655833) (lf 9150593966940080570422) (lf 3825655833) (lf 3825655833)) (node (lf 12839366271999406604316) (lf 1098976173398679602) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658034785) (lf 7305739396888977145876) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 7231970444888118886438) (lf 1006706695)) (node (lf 1319055) (lf 9297942725255005323292) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 882810539452432392) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 1099000918718709842) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 80999653353768227677749252) (lf 3178845) (lf 7748542339243313807416) (lf 80999653353768227677749252)) (node (lf 58827026571307) (lf 1135006070465789996) (lf 58827026571307) (lf 58827026571307)) (node (lf 1053955576127045770) (lf 860285395295158292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250681444) (lf 7453367386077380771848) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161207443) (lf 123151745384515) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 8264961099116549947444) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430036119) (lf 1004410480183771174) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 7305793435686459179020) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393365) (lf 810731500911099928) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424628740248) (lf 8043708267617806041160) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12987084341976450695200) (lf 1098983324787834936) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 7748542319452104507412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 846770194608521258) (lf 13355901063)) (node (lf 270365) (lf 837755297698627612) (lf 270365) (lf 270365)) (node (lf 98531217785703672605851654) (lf 1098953083654496264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 7305541231908302716936) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3211625) (lf 7748542341442337062972) (lf 5301739535)) (node (lf 1351112876580225060) (lf 109956263641132) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 13893198023) (lf 1004418175557320724) (lf 13893198023) (lf 13893198023)) (node (lf 9298276040563618513076) (lf 7231790286609372577804) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925139) (lf 79169937834000) (lf 12147925139) (lf 12147925139)) (node (lf 134702859493557) (lf 1008905279020564532) (lf 134702859493557) (lf 134702859493557)) (node (lf 1646745) (lf 882810541734133802) (lf 1646745) (lf 1646745)) (node (lf 17249050813) (lf 1098955282677727244) (lf 17249050813) (lf 17249050813))) (node (node (lf 12550627467) (lf 7379535382582227583000) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 1008926169741606988) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1004411581708681284) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 846770192460890148) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1098979471933243428) (lf 1335429)) (node (lf 85837127663781805736280084) (lf 963853890657894424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 1117015860944175200) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908965) (lf 1004418178912763974) (lf 1908965) (lf 1908965))) (node (node (lf 13490135177) (lf 3293515) (lf 846774592655032370) (lf 13490135177)) (node (lf 1466531) (lf 8043708243428550230044) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 882782499154460684) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040714415) (lf 891787497707962376) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971768328) (lf 3506553) (lf 9002956974950468698186) (lf 1224996691971768328)) (node (lf 32439150206995) (lf 1135026961187029036) (lf 32439150206995) (lf 32439150206995)) (node (lf 12470404365078690807826) (lf 107758515421220) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259515448) (lf 747674510131773452) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893319) (lf 8043483061248158040088) (lf 10268893319) (lf 10268893319)) (node (lf 135801968418983) (lf 7896107283534492270646) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 891817741525762098) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 7453250299084138692628) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 111056849027108) (lf 4630618117)) (node (lf 270359) (lf 85767007600668) (lf 270359) (lf 270359)) (node (lf 175930450870328) (lf 860278797419986952) (lf 175930450870328) (lf 175930450870328)) (node (lf 15638257831) (lf 1044957722653294666) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3342675) (lf 8560136028093227171896) (lf 11476885643)) (node (lf 1515687) (lf 1116988373152940076) (lf 1515687) (lf 1515687)) (node (lf 50033081294923) (lf 1044957718492545036) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 981870486713819164) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 1008901980485681198) (lf 1482805) (lf 1482805)) (node (lf 134154513055892) (lf 127558314950692) (lf 134154513055892) (lf 134154513055892)) (node (lf 17249018041) (lf 7305739392490930634764) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345598996) (lf 1116976278525018136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639541) (lf 1008908577555447866) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 882810542673657912) (lf 1826911) (lf 1826911)) (node (lf 1056865) (lf 9002839851673342902292) (lf 1056865) (lf 1056865)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 891803991859052582) (lf 2617368583)) (node (lf 1269903) (lf 810733699934355484) (lf 1269903) (lf 1269903)) (node (lf 11953940559313576148996) (lf 1004411577682149384) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 134153237332060) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 86321394720907) (lf 3318163) (lf 9002956965054864048184) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 981884780365135916) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 846758100181942292) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936101522781798452) (lf 9002902895471056437256) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 6641512492847125954576) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 837768491838160948) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761481) (lf 945860936248999974) (lf 1761481) (lf 1761481)) (node (lf 16846250171) (lf 9002893890470824935436) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 8264952076524132401176) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 8265123239698251857992) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 891817742196850748) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 945837291782946836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 7453367404769078444074) (lf 13745036271623)) (node (lf 6509830169) (lf 9150422815860589019164) (lf 6509830169) (lf 6509830169)) (node (lf 113812943986823) (lf 1004384090159480844) (lf 113812943986823) (lf 113812943986823)) (node (lf 15772246187) (lf 8559919828922833928200) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3285391) (lf 945859282015502396) (lf 5301985295)) (node (lf 1433647) (lf 109958679560236) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 1044940126843371540) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876933) (lf 810727102864588816) (lf 10268876933) (lf 10268876933)) (node (lf 1098981675520925874) (lf 9150512901047276126260) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711753881) (lf 909832139498405930) (lf 16711753881) (lf 16711753881)) (node (lf 1056879) (lf 801722100888141844) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 8265042148516679974936) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 123152819290188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 945863686705791044) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 1044928579017981988) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 891810587452260388) (lf 155653)) (node (lf 51129237069837) (lf 981868287690899480) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124061) (lf 8265105228598277226574) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 122608700588100) (lf 1925315) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 3162439) (lf 7748542331546732412970) (lf 9740205138888510980100)) (node (lf 10805813393) (lf 900805694897848348) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 1004393985764278284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16913350884) (lf 6789068426640514777096) (lf 16913350884) (lf 16913350884))) (node (node (lf 11745222795) (lf 3506545) (lf 9002902928456405270596) (lf 11745222795)) (node (lf 11745452199) (lf 119852807847980) (lf 11745452199) (lf 11745452199)) (node (lf 15101141137) (lf 105014500835364) (lf 15101141137) (lf 15101141137)) (node (lf 16577880247) (lf 882782497342259212) (lf 16577880247) (lf 16577880247))) (node (node (lf 6641530511650192507012) (lf 900799095412162576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 9150548929844295155764) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278171) (lf 1044928579018416170) (lf 51133398278171) (lf 51133398278171)) (node (lf 909407) (lf 909808493555646484) (lf 909407) (lf 909407)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1098981670956531748) (lf 1335435)) (node (lf 88521223348365) (lf 9298140881439586730008) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916332548252) (lf 105014501302310) (lf 103916332548252) (lf 103916332548252)) (node (lf 16443547845) (lf 1044943972181205062) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 3539277) (lf 9002893911361545863218) (lf 5033271307)) (node (lf 88255274414894044026257412) (lf 981870488190664732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638012103) (lf 909832137485139980) (lf 15638012103) (lf 15638012103)) (node (lf 202318730371182) (lf 9002758780282980319240) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 9731940489) (lf 3416479) (lf 1099005860212703324) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 138546787516460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 111063492804644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 7453250294686092181516) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642887) (lf 783709901133545496) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 1116992771199696950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 1004418177570586674) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 7231925398996240449556) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 127550328897572) (lf 10000343173)) (node (lf 778267) (lf 85769423519772) (lf 778267) (lf 778267)) (node (lf 581699) (lf 801715506838388744) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 115455097012306) (lf 15503777959) (lf 15503777959))) (node (node (lf 42332338626571) (lf 3490135) (lf 882806688208945208) (lf 42332338626571)) (node (lf 1515657) (lf 98961147199532) (lf 1515657) (lf 1515657)) (node (lf 99739700883462732043010058) (lf 81370236092436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880243) (lf 7231970428395444469768) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 102259078152236) (lf 5570256915) (lf 5570256915)) (node (lf 33538661834789) (lf 9150593962542034059310) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672278) (lf 860285396503117862) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 9002839847275296391180) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893333) (lf 783709903146827800) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 9150593969139103825978) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843423) (lf 945860937456959544) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 846758099980615700) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 7305739408983605051434) (lf 9597689991)) (node (lf 1826967) (lf 9297969746852769595420) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 1099005867393450088) (lf 8255266859) (lf 8255266859))) (node (node (lf 85771571798154) (lf 3490145) (lf 7453367414664683094076) (lf 85771571798154)) (node (lf 1053937981793255562) (lf 900822184887795756) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1495245658989871116) (lf 891817739512496148) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16980582645) (lf 945830694713180168) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931263069331474) (lf 6715317483540607893520) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103916265447603) (lf 7600959377255090946100) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101255833) (lf 1044957720237375526) (lf 15101255833) (lf 15101255833)) (node (lf 68727732084797) (lf 909804096717406220) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107389979) (lf 819738700165857304) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 1117002666804641864) (lf 103916399648923) (lf 103916399648923)) (node (lf 843843) (lf 105015977672764) (lf 843843) (lf 843843)) (node (lf 3178765) (lf 801731996492808228) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3490073) (lf 846777889042399268) (lf 155655)) (node (lf 33537319477261) (lf 1134990677303197720) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094074909) (lf 9150566962934502342742) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1098986074036666436) (lf 1876069) (lf 1876069))) (node (node (lf 9731907719) (lf 3293511) (lf 945849386410852394) (lf 9731907719)) (node (lf 1008894837687255184) (lf 963856087936237596) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 57729259987013) (lf 1004400582834143244) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211047) (lf 666607517815701512) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3277173) (lf 1098986069003305028) (lf 13892968591)) (node (lf 131403384971431) (lf 138546787221548) (lf 131403384971431) (lf 131403384971431)) (node (lf 15034073232) (lf 105015306240036) (lf 15034073232) (lf 15034073232)) (node (lf 2039929) (lf 1044912086343516172) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 6641530511643681980440) (lf 3691192343) (lf 3691192343)) (node (lf 11437512781245968597014) (lf 9298140896832749518900) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357961242) (lf 1099000916034355242) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 1098959680723779604) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3309861) (lf 1044942872669356068) (lf 1089541)) (node (lf 6936696433977169445004) (lf 1116976278525575192) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135011022429913244) (lf 630578720997998600) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274567) (lf 1099000917913403462) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3457359) (lf 9002956961756329164850) (lf 5033517067)) (node (lf 10847144907794593103878) (lf 9298167905236374257692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 945832893937762316) (lf 13490495625) (lf 13490495625)) (node (lf 7852679251) (lf 7305676339897124077576) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187981) (lf 3473791) (lf 1187981) (lf 1187981)) (node (lf 133603213631667) (lf 8043591159733843034158) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400389) (lf 115455096930340) (lf 16443400389) (lf 16443400389)) (node (lf 17249018101) (lf 6936777489418304241676) (lf 17249018101) (lf 17249018101))) (node (node (lf 13745439023113) (lf 900803493190008856) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 963870383332311094) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057693) (lf 1044932977064927282) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 9002812830075578630164) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 7231889380094826070054) (lf 13221666949)) (node (lf 10551960966120767406094) (lf 783712102170083356) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1630403) (lf 1004403881100640264) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 1044957723190165586) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143965709) (lf 3440987) (lf 891813887463702584) (lf 42333143965709)) (node (lf 127555698213000) (lf 1008905279020367916) (lf 127555698213000) (lf 127555698213000)) (node (lf 120410416439435) (lf 860280997248581652) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 846751502910849032) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1116991671687872547) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 7379517383576880857140) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650899) (lf 860290894061338662) (lf 16577650899) (lf 16577650899)) (node (lf 16980599027) (lf 846753701934104588) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805780629) (lf 6715425574329711493144) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 1008916274136842312) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 122607895281720) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 7748524305053594992660) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 8560118005998136262698) (lf 11208351879)) (node (lf 1318945) (lf 819740901605031964) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 1044940126038065160) (lf 56630687883271) (lf 56630687883271)) (node (lf 2056427) (lf 6789032397843495747592) (lf 2056427) (lf 2056427))) (node (node (lf 1140973579) (lf 3309923) (lf 9002893916859104002108) (lf 1140973579)) (node (lf 24741897609229) (lf 102262098051116) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435743043599) (lf 909808494965243924) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 6124985642184786214924) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 9297861653864642740240) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460787) (lf 9150485879449511854132) (lf 134702859460787) (lf 134702859460787)) (node (lf 2040033) (lf 860288695306485802) (lf 2040033) (lf 2040033)) (node (lf 16980599029) (lf 8560235083095773691916) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698127515) (lf 819738702581776408) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 981902372551442508) (lf 102816351084699) (lf 102816351084699)) (node (lf 942147) (lf 1098983325056270396) (lf 942147) (lf 942147)) (node (lf 3326221) (lf 91265639432228) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 945857082320945188) (lf 1106053)) (node (lf 51131384569877) (lf 9298086838244058185752) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 1008926170815397978) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 1004413780866187334) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778629) (lf 3195211) (lf 9002839868166017318962) (lf 10268778629)) (node (lf 417827) (lf 1116978477548535836) (lf 417827) (lf 417827)) (node (lf 1477237857281687620) (lf 860290892316508172) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7449731119) (lf 828737101985251336) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224988445433233416) (lf 3375481) (lf 1098987168514932806) (lf 1224988445433233416)) (node (lf 1466419) (lf 1117010363385823276) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 105015977410596) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621122665) (lf 6936723446222775697420) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838659591) (lf 702645109854011416) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669479) (lf 9298276004821570879540) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967331868874) (lf 882810542271004722) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056431) (lf 6567806583544469602324) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1044943972181000228) (lf 4630585349)) (node (lf 846763051944411276) (lf 819740897712635932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564847) (lf 1004384089891045384) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 111057050501194) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3195219) (lf 7231970454783723536440) (lf 13624254603)) (node (lf 12282290311) (lf 819750793317302316) (lf 12282290311) (lf 12282290311)) (node (lf 1646729) (lf 122604942491660) (lf 1646729) (lf 1646729)) (node (lf 8255332435) (lf 801715506637062152) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 1134990677302861848) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 900815588086579246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1613973) (lf 14966030372) (lf 1613973) (lf 1613973)) (node (lf 16712114361) (lf 9002812825677532119052) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759285257) (lf 981868287690637336) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639543) (lf 1116992771199991862) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441861148) (lf 1099000916571226162) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056889) (lf 7453313349478921994260) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1543577607) (lf 3309875) (lf 846767995585265702) (lf 1543577607)) (node (lf 1564833) (lf 6715425576528734748700) (lf 1564833) (lf 1564833)) (node (lf 11953940561512800755778) (lf 882780300131205128) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16712016103) (lf 127556167467100) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 3244381) (lf 909828285973217336) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 837769590141796396) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 1004400583371014164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676557187077582389300) (lf 9002893888271801679880) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013756563) (lf 123152819290179) (lf 12013756563) (lf 12013756563)) (node (lf 64325524332597) (lf 819754095744565300) (lf 64325524332597) (lf 64325524332597)) (node (lf 16577650839) (lf 891817740720455718) (lf 16577650839) (lf 16577650839)) (node (lf 16846315739) (lf 7748515293456293724172) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805780617) (lf 7600869289869380583448) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 9150512912042392404040) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 1098979471933562936) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3318163) (lf 909808494763917332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8560136020396645777450) (lf 13356032135)) (node (lf 6509830173) (lf 7600896313666168111132) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 1099000913752653832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 7453115184498247565320) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3309929) (lf 909830484996472892) (lf 5301723147)) (node (lf 1351104630041640972) (lf 927851479636181036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 105013293318164) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 7748299120674179547148) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 79172353753104) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025301) (lf 98963563315252) (lf 134702591025301) (lf 134702591025301)) (node (lf 2039961) (lf 1004410480452206634) (lf 2039961) (lf 2039961)) (node (lf 16980549821) (lf 9003056020057410568204) (lf 16980549821) (lf 16980549821))) (node (node (lf 14698111115) (lf 837753098675372056) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 119854284357708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 909834889686761540) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 882798990016725028) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 882808885621522468) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 9150548914451132366872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399665309) (lf 1135030259722092640) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443580645) (lf 108864469696582) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3342667) (lf 9002857882564526833714) (lf 7379382255801213173892)) (node (lf 10773132750418740527108) (lf 8265069172313467502620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 110514274869385) (lf 1004410478438940684) (lf 110514274869385) (lf 110514274869385)) (node (lf 1076488969238724782) (lf 909801896485879816) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731956877) (lf 3539321) (lf 1044946171204436042) (lf 9731956877)) (node (lf 32439284424723) (lf 123152819290156) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512451469747699730) (lf 122608700391460) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259417144) (lf 9002758782482003574796) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282175639) (lf 8264843990133075312664) (lf 12282175639) (lf 12282175639)) (node (lf 135801968418967) (lf 8265042165009354391606) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555817037) (lf 1004411580500721714) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023647) (lf 765693306687799316) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 1044946171204288548) (lf 2483200005)) (node (lf 270351) (lf 927827290380140572) (lf 270351) (lf 270351)) (node (lf 1441222253529727008) (lf 1004393985495842824) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911047) (lf 1098989372571549770) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3359063) (lf 9002857885863061717048) (lf 13624369291)) (node (lf 1368201) (lf 1135002771930857516) (lf 1368201) (lf 1368201)) (node (lf 58829979623499) (lf 1098983321835044876) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846332147) (lf 7305739390291907379208) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 95662008287276) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286643) (lf 1116988373153185838) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 134153237332004) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 7453313345080875483148) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428896601853558792) (lf 1134990677302935576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279119897) (lf 1135009369000869946) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 882806688410271800) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 7231970434992514236436) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 6789203553321033809962) (lf 4764852231)) (node (lf 1564827) (lf 7896017197248293535772) (lf 1564827) (lf 1564827)) (node (lf 11953940561512599404548) (lf 909832137216704520) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 134148203995228) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3375457) (lf 1044936275599786040) (lf 86321394720901)) (node (lf 90068884532267569981440010) (lf 1008906378532012076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688525) (lf 1004406080929234964) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936103172250566708) (lf 7748542312855034740744) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29138736029715) (lf 6715299469142098378768) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538661720085) (lf 8264979113515059462196) (lf 33538661720085) (lf 33538661720085)) (node (lf 2040023) (lf 1004418176765280294) (lf 2040023) (lf 2040023)) (node (lf 16846119099) (lf 7748524300655548481548) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378251) (lf 810731503327019032) (lf 1946378251) (lf 1946378251)) (node (lf 67623924949035) (lf 981894677446475848) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 1004411581171810364) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 1044916484390486036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209159) (lf 3227973) (lf 8560172049193664806954) (lf 40133852209159)) (node (lf 270353) (lf 9297996768450533867548) (lf 270353) (lf 270353)) (node (lf 118211393151111) (lf 105012755988492) (lf 118211393151111) (lf 118211393151111)) (node (lf 16913350884) (lf 9002641686692668473352) (lf 16913350884) (lf 16913350884))) (node (node (lf 9731956875) (lf 3375473) (lf 8560235109484052758588) (lf 9731956875)) (node (lf 25841409253391) (lf 1117002666804314156) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 1044916484390510612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 747674506507878412) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147957909) (lf 8264952072126085890064) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296319124) (lf 9298086853637220974644) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867253129368) (lf 945860936517435434) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1056863) (lf 828743699055018004) (lf 1056863) (lf 1056863))) (node (node (lf 15944730714125) (lf 900803495874592792) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 1117015860944044108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 945863680263340100) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 1098971775351734308) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 97862709297188) (lf 286725)) (node (lf 18143888187405) (lf 1008889885857775640) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107771) (lf 8265123242996786741326) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 1044942878508122180) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143286557491204) (lf 3211591) (lf 909820589391822890) (lf 9740205143286557491204)) (node (lf 15100813469) (lf 9150485866255372320796) (lf 15100813469) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 860280996711710732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2064612) (lf 6936642379230459625480) (lf 2064612) (lf 2064612))) (node (node (lf 13892706443) (lf 3539313) (lf 8560199085085080240196) (lf 13892706443)) (node (lf 11745452175) (lf 123151745384492) (lf 11745452175) (lf 11745452175)) (node (lf 15034073288) (lf 122606686879780) (lf 15034073288) (lf 15034073288)) (node (lf 16577781943) (lf 909804095509135372) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 8265123208911926280208) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 8265123228703135580212) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 1044957720505810986) (lf 67626206978123) (lf 67626206978123)) (node (lf 14093889000144529899614) (lf 945837291111481364) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1597579) (lf 3195173) (lf 891820483057057828) (lf 1597579)) (node (lf 103914654638229) (lf 1008889886931681304) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150198964) (lf 107764958093380) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 1044957722384859206) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3359055) (lf 891810588928819250) (lf 2885804043)) (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 909804096918732812) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200723048) (lf 6789167505832317108232) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 102816619602099) (lf 6715425586424339398702) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728709) (lf 111057050353700) (lf 1728709) (lf 1728709)) (node (lf 136905775456441) (lf 765688908641288204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 810731499300421656) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 8043708257722201391158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 105015306584114) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 7305712375291212873748) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 134148203970596) (lf 13221568645)) (node (lf 188431) (lf 1116978477548273692) (lf 188431) (lf 188431)) (node (lf 614467) (lf 1004400582565707784) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 122609640112210) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 3539287) (lf 8560172056890246201400) (lf 42333143932939)) (node (lf 1908921) (lf 927840484519739436) (lf 1908921) (lf 1908921)) (node (lf 99740291179273090748661770) (lf 122605478903828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315731) (lf 7305757404690416893960) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 10939662380) (lf 5570453523) (lf 5570453523)) (node (lf 33538661834773) (lf 9298167915131978907694) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248573974) (lf 1004400584578973734) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 7231970430594467725324) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268893321) (lf 7600842268271616311320) (lf 10268893321) (lf 10268893321)) (node (lf 136901614297269) (lf 927851479636213832) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 8560136008302017871892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 7453313361573549899818) (lf 10134560903)) (node (lf 1564815) (lf 6863008536317934354460) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 105012488011784) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 5460866824533992112136) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3514795) (lf 7748515319844572790844) (lf 85771370446980)) (node (lf 1053944578863022218) (lf 102259682132012) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1495245658989821964) (lf 891794096455729172) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 139104933028021) (lf 1098953083654471688) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836929063844724740) (lf 6862891436130552741904) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 8043681235024925491252) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430052505) (lf 1098983323579875366) (lf 14430052505) (lf 14430052505)) (node (lf 70926889558109) (lf 8560199054298754662412) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537361555) (lf 7600878297068635340824) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 981897974504865868) (lf 138001394393267) (lf 138001394393267)) (node (lf 843811) (lf 122608163717180) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 828753594659684388) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3522841) (lf 882806686598234148) (lf 155659)) (node (lf 51129505521677) (lf 7896134288639582126104) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389107765) (lf 9298140915524447191126) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 1098986069003329604) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778631) (lf 3342663) (lf 8560235099588448108586) (lf 10268778631)) (node (lf 303139) (lf 981870486714155036) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 860288693293219852) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 9002677715489687502856) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 3309941) (lf 9003056050843736145988) (lf 1187857)) (node (lf 8781505959233624260750) (lf 1008919572671741996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159128375440) (lf 122607492284452) (lf 123159128375440) (lf 123159128375440)) (node (lf 66528440393833) (lf 1098955282677268492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838675991) (lf 6715317487938654404632) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957927) (lf 1008905280094470196) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 860288695843356722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 6936723450620822208532) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3326245) (lf 1098986069003108388) (lf 872488965)) (node (lf 720662262378037388) (lf 9298275989428408090648) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138551150149788) (lf 1004379691844468744) (lf 138551150149788) (lf 138551150149788)) (node (lf 7047274535) (lf 945866978798223434) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3490127) (lf 1044932977064902706) (lf 9597722763)) (node (lf 10847144912192639614982) (lf 1116978477548830748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012101) (lf 1004418175020449804) (lf 15638012101) (lf 15638012101)) (node (lf 7852679219) (lf 7453250292487068925960) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715081) (lf 3506559) (lf 10805715081) (lf 10805715081)) (node (lf 133603213598867) (lf 8264952088618760306734) (lf 133603213598867) (lf 133603213598867)) (node (lf 14161584277) (lf 122609640030244) (lf 14161584277) (lf 14161584277)) (node (lf 141303956283577) (lf 7231925394598193938444) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759301641) (lf 83567984345112) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 8265123229802647207990) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718491165) (lf 1044957721042681906) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056893) (lf 6936804515414115024916) (lf 1056893) (lf 1056893)))) (node (node (node (lf 882786900221427845) (lf 3195187) (lf 7453250308979743342630) (lf 882786900221427845)) (node (lf 1319067) (lf 7600842270470639566876) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 860290892048072712) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 1098993770618060882) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 42334217707533) (lf 3490139) (lf 8560181064089500958776) (lf 42334217707533)) (node (lf 1400875) (lf 98963563118636) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 765693306889125908) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528306159669) (lf 8560136001704948105224) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161191059) (lf 1116991671687995444) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 819754093328646196) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134423) (lf 1004406082137194534) (lf 14430134423) (lf 14430134423)) (node (lf 16980599019) (lf 8560136003903971360780) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094446217) (lf 6862999526919656341528) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 109958679593032) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 1044940129259290680) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260675) (lf 891794096254402580) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 9002839863767970807850) (lf 13355835527)) (node (lf 2214830105) (lf 9150404801462079504412) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768226848834) (lf 1044957718224109576) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925323) (lf 6936606350433440595976) (lf 1925323) (lf 1925323))) (node (node (lf 1140973575) (lf 3342691) (lf 891816086486958140) (lf 1140973575)) (node (lf 33538124898317) (lf 1116994970222805036) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920488879339945998) (lf 1004413777510744084) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664461493) (lf 6789068428839538032652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268876947) (lf 819734300642869264) (lf 10268876947) (lf 10268876947)) (node (lf 134702322573461) (lf 927840484519936052) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843353) (lf 1004403883382341674) (lf 1843353) (lf 1843353)) (node (lf 16980598973) (lf 9002956940865608237068) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627475) (lf 9150404799263056248856) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 1008923970718318668) (lf 138001260109995) (lf 138001260109995)) (node (lf 942115) (lf 891820491177246788) (lf 942115) (lf 942115)) (node (lf 3375377) (lf 801734195516096548) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 101161244229668) (lf 1138821)) (node (lf 51131384569869) (lf 8043744270026546003992) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 9150593986731289870426) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564517) (lf 945864786217418822) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004101) (lf 3244363) (lf 7231970451485188653106) (lf 13490004101)) (node (lf 1368227) (lf 1134992876326453276) (lf 1368227) (lf 1368227)) (node (lf 13490512069) (lf 1004406080392364044) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 846751500763168776) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784716) (lf 3424633) (lf 9003056051943247773766) (lf 1224996691971784716)) (node (lf 32439284441139) (lf 1008926169741606956) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 122608163455012) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077753) (lf 7231871351402665394188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 7600761203478323494936) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669463) (lf 7379535399074901999670) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331868826) (lf 882803389875388466) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056415) (lf 6789167512429386874900) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1098987168514752548) (lf 1409392645)) (node (lf 846764701413179532) (lf 837755296490553372) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8657510433) (lf 105012487553032) (lf 8657510433) (lf 8657510433)) (node (lf 16577798375) (lf 122609103241290) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3227987) (lf 7305757431078695960632) (lf 11476787339)) (node (lf 15503646887) (lf 837765192095219756) (lf 15503646887) (lf 15503646887)) (node (lf 15638012041) (lf 1044940126306500620) (lf 15638012041) (lf 15638012041)) (node (lf 8255332403) (lf 9002812823478508863496) (lf 8255332403) (lf 8255332403))) (node (node (lf 1543675923) (lf 1134990677303123992) (lf 1543675923) (lf 1543675923)) (node (lf 8929061900174174208146) (lf 9150485876150976970798) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2007189) (lf 127556167467044) (lf 2007189) (lf 2007189)) (node (lf 17249018089) (lf 6936804511016068513804) (lf 17249018089) (lf 17249018089))) (node (node (lf 31338296188937) (lf 1008889885857513496) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524279136281) (lf 900822185156345914) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788972978204) (lf 860290895269298232) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8657969249) (lf 828743701471100948) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 7453367402570055188518) (lf 2617319431)) (node (lf 1826977) (lf 6862999529118679597084) (lf 1826977) (lf 1826977)) (node (lf 11953832472922519257092) (lf 1004410478170505224) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016101) (lf 127550328922204) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017446539126980612) (lf 3277149) (lf 9002920936257845018680) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 900819985864507436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 860288693830090772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681396) (lf 7453376393276635529224) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161240211) (lf 5756068777307456864272) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 9150404814656219037748) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1004411579695415334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 882782498953134092) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393353) (lf 7896017195049270280216) (lf 12416393353) (lf 12416393353)) (node (lf 33539064487979) (lf 8043744296414825070664) (lf 33539064487979) (lf 33539064487979)) (node (lf 2105569) (lf 882810542942093372) (lf 2105569) (lf 2105569)) (node (lf 3326211) (lf 8560199058696801173524) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 9002857878166480322602) (lf 7305658333200028598407)) (node (lf 2214797329) (lf 8264979100320919928860) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 860268902083624972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 7748263089678137262088) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239495) (lf 3342697) (lf 8560199080687033729084) (lf 3154239495)) (node (lf 1351112876580225036) (lf 981894675969933356) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 13893197967) (lf 81370236551188) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 666609716838957068) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 1116971880478507024) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 1116991671688069172) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950537) (lf 891817740988891178) (lf 16711950537) (lf 16711950537)) (node (lf 1153060609606975676) (lf 747678904554389524) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 900803493458673688) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 1117012562409111628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 909834883244310596) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 909820588183601188) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 909830483788398628) (lf 1204359)) (node (lf 86322065875085) (lf 9298122867041077215256) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021045) (lf 105012488036360) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241477) (lf 108858027245638) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3375437) (lf 7305793456577180106802) (lf 1138699)) (node (lf 10773348927599370608674) (lf 8043744272225569259548) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1646791) (lf 891817738975625228) (lf 1646791) (lf 1646791)) (node (lf 1657395039200723048) (lf 74772964999176) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 3187075) (lf 9003056054142271029322) (lf 9731956877)) (node (lf 92484965266054652776169490) (lf 1117015860944044076) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470512453668770955282) (lf 108864469516324) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775554793) (lf 6789167508031340363788) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 702645112269930520) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 9150485880549023481910) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 909832140035276850) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 9002776801278559600660) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 1098989367538040868) (lf 4630683653)) (node (lf 778273) (lf 963856087935975452) (lf 778273) (lf 778273)) (node (lf 175930450870304) (lf 860280996443275272) (lf 175930450870304) (lf 175930450870304)) (node (lf 16040911015) (lf 1098989367538212938) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3408215) (lf 7305793459875714990136) (lf 13624500363)) (node (lf 1908903) (lf 819754091852234796) (lf 1908903) (lf 1908903)) (node (lf 58829979639883) (lf 1098955282677751820) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 828737104401334280) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 98959536521251) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579237) (lf 8265069182209072152622) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 134148203995172) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 7748461250260765179916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598984) (lf 6641611576436974796824) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 8265069188806141919290) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 1004410481391730744) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 7305757411287486660628) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 9002812842170206535722) (lf 2617434119)) (node (lf 1826971) (lf 8043591149838238384156) (lf 1826971) (lf 1826971)) (node (lf 13490495621) (lf 909801897895477256) (lf 13490495621) (lf 13490495621)) (node (lf 7449960523) (lf 134155384815708) (lf 7449960523) (lf 7449960523))) (node (node (lf 702640716170477700) (lf 3408225) (lf 1098979471933538360) (lf 702640716170477700)) (node (lf 102816082649227) (lf 100063074762796) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458639373) (lf 882810540257738772) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028083) (lf 909801897694150664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 684626313297985552) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 9150422829054728552500) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761433) (lf 105014501277734) (lf 1761433) (lf 1761433)) (node (lf 9298289549712696230074) (lf 891789698207891468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 9150395792063801491480) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446281242) (lf 9150566955237920948296) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942181) (lf 1004413780195098684) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 1098959680724238356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133315338245) (lf 3260741) (lf 9002893906963499352106) (lf 40133315338245)) (node (lf 6509830161) (lf 900805692481929244) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173319) (lf 76972189581324) (lf 127007486173319) (lf 127007486173319)) (node (lf 16913350884) (lf 666607514057605128) (lf 16913350884) (lf 16913350884))) (node (node (lf 9731956871) (lf 3441009) (lf 1044938474623041596) (lf 9731956871)) (node (lf 61026049810471) (lf 1135017065582231596) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101190345) (lf 1044957719029415956) (lf 15101190345) (lf 15101190345)) (node (lf 16712130791) (lf 801717702841630732) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 9150395787665754980368) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675319574676) (lf 8043744285419708792884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1794139) (lf 105014769713194) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 846758097832935444) (lf 1007727) (lf 1007727))) (node (node (lf 33537051025429) (lf 9150485864056349065240) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 1135030259721961548) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1004418178778546244) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 828760191729549348) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p30957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134a26ac44f09a9166e2e3859a8b2f171c2cb45998b8e166289dc44f227512262268488a3df0a648f74237853608da8c1c4332305488e0259154a4432384404c9191011206e40d824ca43f00fc22d48c591ce231242dc91910b5487636c921b88b64866440890ea42f04ec7c85215860e02dc17252139002243a908c6430c761cfa907c1f510a1122603a86450911042614d87530e9a0ce2082c109020a00aa22dc44308b548362de87bb0ba1205e3a88776843709d4474821b10ee205a905c28120a9482614481d8a40f1d4c1fb45d58b7a1752902c8e1122f246448b5203860a0b8a7c8c443007e059c8ec845a94f73e4453d8403148d41562de87bb0ba2469c21f4f91882210145774f1b9f223c6c108905487f310c41fc5201849e09640ec483f90d220fa8ffc25704ca07628fdd1fb0506096411851fd8c8618fc3d24323852a0c8a8fdc28303b147e63a983f8a2df23d43f0c8db0fc1211e8b78846a3ef03c418146318c621acc1c485f1055e1f6447751f5884247c21fdc43107f547ce218875307f547c60f58232a3df19ec05f82e6a3db184432951eb8526028c16b51e98526028c16d4985930a29fc0658af2a3cf124c308845aa3cb27bc8f283b3077e2d5a8f2c9ef13be0ed44e651e388621af436083fca3c30a4c05682da9103236c44051df827a00f41b1916722b2059a400c8db1001477631087750de5476e22184df042645ec8cf91d99106200e4348802a3af1edc34888e323ab240c48086a4a3a71a440788300a3a31eb414091cf882610fa2e9c5bd0f6e174a8e6d1b30f7a1e928e5c44d0b96172424451c98e4e1ce43d251c7861e02e408684d2a38b02b416c484d923e21328e1c1590a4947063ee887aa37f00d422c51bd816a13428ddc5c9034200ac0f3826aa37324a442351b791be204e4928812a36b45bc45351b38e9e1d3430540e98b422c12072c0e5002e03a28d8c0b509a546be0f0858ea35b02d426a51ab8c3646a63378680a34f21cc472c8e711c946961408440a347171c218875d0f4946860268462846f1b2c0ac8334846b08d41278236a33f0d3c09d8168a33b184c151519ba26a46660428921904e1f7649087dca32f049c0705195825a038a8c9c87908b54646274850aa31f22f44948804a31b221443c4455888611528c3c043230d462e147835f05d60a9222ec44308b9462606f821f044a09aa8c3c12701c51f5644087d5230b20b489a47d18fa2243436d51838e12069c1d2517f816245fa449c893123e21e28c0c893123e2092150c03b05260bb430c82a0a2ff007400b80af024e02748bec1cb038609aa8bdc615007e11728bcc6c90eba0cda8bbc13d02d1459e30b83630549459622486ad027a147a8b1c16922b320ac3ffc8fb0ffd454e38f872b0f49453602584629fd7063c37b81bf0e3a23ce40688e7123521463a88596907b02cc06f48398966196c3e6c7250e6e1e923e4c44f0cf602fc26947c58c1e1f743f087c90faa242c47a86d90bc6194a0a4c44b22c901fe3ad83f6804f02cc18282e48013052c0a4826a800f03ac08780f300fe03c4003844b005a459a003d159006a00cc018802d000e00140018d1d1a323e0407480e30d06087c112822b003a009c05980b50ec209ac80e8ff52052199c8bd902d00121a04336866b0f8a1dc43d28839073e45cc15d9003201e0cf41eb914d22a60b743e4883d11e61f344288325063e177c1da8652907300d40198d1922ed1f1601a80331fea40743418761205e45e430787c4801300d401985f30c1a188481780091fd61f163e282bb201d1f1638b80070006458c3e2883905ba100c16c4009806a00cc0049027093e154c243517b8d0600d40198d191a3a186c34085fd0cda19ac8bd87710f4a1c7c32d82bf09423fac0049026a2f7186c15f91798d061a04336866b0eee1e448bbc30f062545d62e5869b09f945ce14d836f227d20de0ce83c503b11f663ec88368013002400380010c660ab42398835111b236c44651718f0e1a9c493916f925223f28b6c91f112522163e28884a2d7221448f88f0a2d3247c41c51678c4645962548462912b221c44a516391e224248ad48b98fa222e28b0c62d08e5457e329915d8f9223ca8adc6530bc61b4a8aac61f22a9214e3e88852910f1f244435159806a00cc01780311dd614d47824833906624844275157924220ca8aac44b0956118a44dc7d5113520ee41989211075454e427883b000e001400183250bd20b728a8cf81201e0dc480e514f83a60612418c91f106145362f185e1000e0014001832505ba452e42889131079452608d87f591c61a1e48187f4834306840d2802a8d071a1c2fa8682a28f068c0cf802aa28b066c0cc802aa2871d440f68596a2830d9c0a6833493df0eec1d683b913dd44fe0a686c1066944f612882590465430686090c509b64352860c4dd09be430289dc1e903da135289cc25304b608ca89bd0df06be405a89ac28f054144be14b85ff065a0ae2849d12d225e424a899cf2d1e060d347a8512fa25e409419f909ca25b44b41aa833d06a2402a898c7910f1207ac1fc512f86860d648005093a12644b6896834906be3ffa896d01b068a4252849d00d21260d3485e512b80da01c413544578886115a894d129225600bc0198eeaa25744a473f80391ccd44a60188037007a39a2893c2810879) (ReplayFast.packedGroup 6 0x2e2c2959142a52325fc06785d311be228427284b9251f127c27e528da4d248d2945c1e702e208c2944c8a7250f23f435252858f5e104c92f5283a3e22d7a921c0eb021a490c8c551d18f764742940c4bb0d2a13ba362c6c50f49474693491d0a4ff194c93ed15d104d49ee01d80d8a4e31d6c1fd51afa35e08ca8f3cb9324e225fc5318ad10822479a93cc7c3104a0a9293bc7610d0549d607886912315493620a924ca4e325fc5318b7704e22e4482ac5ab24e24152939c7ad0ba149c62088ad0a4df077c3a283e0a4db19c4171490d8f5e1dae21f876b121a21b2935c7512495497e13e80cf246d48f60ba816d005548c647687ab9182151a003cb930f72001c4bf926b07fe1eac3528905120e22bc43a9239047a09e44ef8b578aca2e14282850316da48c45bd47ab9726001c4bf80ef8d220c44598400796ee2e4c91e83ff129e25343d5842116be2b443dc827d019e48e492f923710e621ac4368871166203ac12180ef01da03cc3fb8861108224045bd811b05ee0be435286a30d36001c16788cf0efe0c3c41283df05621f0c18e8b568f5749ac5c983ff172a1eac13e923910e22404352868f16f615bc4ef926d010213fc5b6526d84fa0ffc5c9923910e61fdc5bb811b019e2b42935cb9307fe2e443db8281247249a643988e50ba9499e91586a4a4cb1a3c35252218baa48840df523d9726298c1ff923d12fe0c4459892538d22494a91eca63247a2e441ff91e6a47b298c91e8b76a4a71ee492952638546498641788828feb1fd42ea525f81e20b4408b91d323721fba92ec74b0976163a92dc43d240606fa92cc0fb09e1479e91f88730fee1ee413991e716ee033491b80f316f613fc5b680810ade277a2cdc75d0b35495e37d81970a8d49560ce83a4a46f10fc91b8116865f1d5c0f7832f07f9494e91f9251a45e1a92927c19d074d49363d7843ea49707b42cc52498c8a121a923c1e10b4e49163a1858ea4871a3c5bd5241850605e4117477b83ee1d742cc46a9901e2342351c6a90ef61a8a91fc273247148f61ff923b84ea16ac82a52398f7210fa91bc7f710e5210e4218870a46b1eec21f52338ea21662918c68f08ce13c2917c875120d48b63e188789027034417c48079026201a915d1db0ba948a642087f0a407203443951e7823603345bb51df8ba2476e47289048ff31fe408c51c7917221fa8e2c90d0ed546fe41f8822a35f07b45c5519f8fae23728a4c27f019e45242e8519d80ca019c135519b8fa620828c9c24d11dd462e08b86a50ff31fe4483518981e604628b3c5ad0ba145860ac86cb066d456e30a9192926301248c4492f8c1e456a318c2910c6124b622791c6925700cc8cd4929806a479a493c2972405249614791de9247110c8df491f807e476a48cc6672389244e2df91ae920711148b048e7807a459a46dc6172315233e147919c90ef00fc8cf40278532009a18fc295063d0a76147829c85b70a4c16d42dd85260b7216cc29305b1132e22384ca88df11142374475888a11d2157c291055d0aae14882aa855b0a4415644c7888e131a151c28f05450a7e147829e85af0a4c16b42a5851e0a92192c29506490c8614a832088b3110c22c451d88921472238c44508e111ce222847288ef111423b45198892146228dc4490a35163e2df858e89df170c277481d90ee207243ac87710e9219e43b8866901f21dc40747f990ee1fe2126c8e70499205647388149147239c45148af91ce22ba448c8e7119d1fde47387f690d3239c448480d91ce2032009c869002520be434882e8fdb21a43f647e390d21f8a42bc86910ad1f4e46d87d28fd7236c3f5490192062402456c9031159210e481884291832464460490d924a248a465c9251195228649288a090c724944314841924a2102475c92911d51f5e49487d6919324a446448bd925222f2453c929114d2186494886090b324a442c48fb91f6243246bc8fb11ad217e47d885e91ab244c46a48979226225a3f3c9130fcd17c648f85f08f87247c3e148b3923e22ca3c3c92d0f0d23e6498878691df24bc3c348ed92561e1a475c9270f0d19a647c86688be323ac2f8482391de17c2410c8ed0be10936410824c903f207c126481d9046093240cc81d04991f5e40c824c80271f5c00947d38fa6004a3e7c7cf00251f2e3e580128f8f1f1c00947c38f86004a2c6c5bf0b19150e2e085428a8b17042a245498b8215222a3c5c10a8d13c62e184f0898b111c26244c9888e132228fc4490a3d17462de85d0a42b0a6490a520f8b8e483a913c2812419481e218920690a3171c42851f9886247e22e9c27f0ba546963dd91a4a3c3199c8f051bd889e46f28e1c6cb238546b622791aca2f7110c8bd5179853645e28d8c44f2361468622591a0a29b112c8a652258096052203fc43100fd0c3e21a830e89fb172c27e42e185320b82172c29905c90b8e14c82e288c7112c23145958b8e165226bc44f09ad134622784d0899f113c26751418536450289fc29b227d0e8e21983a2874f10cc1d343a988660ea21fec43107f90fde21883f687eb10c41fa42b9852e0ae2173c29905cd0cc614d8330866b0a6c19a452588a21492243c44d090d155e2e48556874310cc1d043a588660e9219cc29b06710cce14d8332866f0a6c19b42e985320ba2242c44d0909120622684808907113424144d3889e)) (q (ReplayFast.packedGroup 6 0x4c260b486db0ec24be2983c12701394bee0fd92faa60b04c404e52f983f610c410a842b1a99351635792f91a89356e09e813b1ab63514981c43108664c060ac86cb06714bfe337867ca5fb011c23152fb8ec210aa97cc43108661aac356833902b2356a8a5c29d1052035a001c003000a0b6c8a58324a5ef10d418952ed886210d497652f587662b82979c431086a49b242ac6af02764bcc1918855109a20044848167077e1b62979c3b507664bc60b392130db14ba61158424a5a31b0419952cd814603621c3c3871a0920a63f38828870f4b346a28387069a359c1a28d4d259710c49674d638866074c61dc73507a50e1e1c382c7070e4b346a284331ac6184c9658d510082233c416882b110223ec22d84931876075c1e9870d0e6a4b42965d2e91ac60e1c219853519924b2c01e88cf105a20040b381ab0ae20f4a977ca57080e2992975c431084d4ba66b192eb187600cc467882d1002188c8d0914d1992320c9748d5ea5db02cc17052eb858a0e1a974d2cb007a084c0b452e782ce456446752e58e1a0f4a6a4c4910c5a016423a4387870e35246a881ab0a4e14cc29a8d5b1ace332409e861725bb00f4969c167254f456415151bb8f221e7c299873e9a930e1c0d5861900820a8c41688011a92332496581669aab123431691ec9a930e1c30c8041054620b444081d1187646ec593848b091e35542ba8639184b186c32d4b2780824a9a4e6c639090d0e1e6a4843323ca4b743988386903f276c4ec859f13c10e1e6a492dd25a64b346a28d63059a184c4678825105a209c426880122ba14dc66492cb00f210cc8f2870d184a10c421a8131164e27344e789bf12b605841c380f104fa04640ef881e964f10c4219843503660ecc5a58b27064625e42f187470d6603c408c864f0fde1a443dc88eaa5c710cc96fcb4d07662742969c041007a4b4a96ecd491ace4b7466492df00824b8629a8d50a5bf35246b3843323ca4b346a286af0c2e1c3496d52dd886647949668d450d5e185c386803d25b74b5c15152cd886210cc199833116ee1b0409a8cc91ace0d8c01e8617054620b4415880111f6059c96681ab0e1a0f4c8f28d48a5b30a9496bc6d925ab23ec41552d39aa214e46645155808e4552968cd670d5e1b62967c775084d4b36218843306661aac36086d91acd4b2e2188433026a04ec1988d44a5931d14475485990b221aa91bc7b904fa48da963c0410faa1152362c6c90d894b1601e829c970b09fc0798b850ba94b0e1428232a58300cc30b8359257f021c49082a2a57b015c01a80872382115a95dc18f0f664ae613d81bb101223842ea52b783ee1d742cb52b581fa03fc01552b3818e077410e52b183be1d141ef52af8e0e0ea2956c27f0ba94aae0c786f70a894aa618a86cd06fd4a9e30c845a8d3f245c480871d0f061a7a194d14700560ca41d2438d876e063437c838ca54b1bdc94f891b11ca23142ea823b0a894a8e2cf85ad14814a860d38556a44309ec91049a38b3e268a94fc6f70e354a760f3822c82a7055c0a9826aa53708cc8f881e905cd4a660f5841d04594a5e13c840f0f5e0ee421e5295886207ac135529383d60fea517ca2f0b3e288a948c65b0599089e1138008a5130cec5bb9092a50b0f84942843ea46b0a0416884030e96079491a928787c24a16431886ca50702cc93a484390860bda93ac67105c915262108548a4bf0a0491a524383d647e28f3c3ad130146ee0e981d1059946be14391f0a33f096c90a83faa2f323ac9435149890e13f289fc16f02f600aa82ad19f0ba92e2e5c581f106612e5602b82ae972702040df4b8b846e2e2c1994b91866e45e4365859697171b242cb4b8589de22b44714b7b83ce05c41174b77829a0cc25b6c5250a75145613b85149157007c0c24807900e08623d5c7ab115522c640e88b096bf202440c4b5780ae18bc8cd4b318092037a568d15d10f5298e022919d005525fe404886f0881253e46088e0929b10fc10e881510e5237e930845a8a2b1a3c079918a81df22f446e85d4800f14545c980ef0a062dec34787b9000e4a2446f40078a2a04b45c987b901de140c5bd868f0516001c56886a5120e21d491c841108064a0c53148df84f2277c11e8b930a2a2d5c07748a181ba46ea077cb9105022ddc5c98b910f6e145482a8a63050a04b445085d111c6240407786a49153079c0f4802a9143001c2ce91ae8a2b25fc13e8b930f722ddc5c991e70a2a0a1c4bf800715a2033c450824701e62dec27f8b6d0ade277c040811b0fe61a1c4048871037248e40ad8403046207ac5af48a192fe2e4c5bb8ad1019e49d45989243086a479c28a82870b8a001c8c588a10d122e543df925f08062d7c0f591f90ea608c413587770f4a0e7489f48a192fe2ddc9428ad0903f1a1c40f45d3919622a22a4c1eb23e514564bf8b9104fe479c0038b930f6e2b441898b770a1a14442e5869b021a4a4428a85a90b3a2e545c581ed22861d4428985210b322e1405a80e3009208c414189df031e175447088e3118224042a287830d49145624584e9019e1edc13f894f129a174c8a488e111be238c46088a10d0e240427284e7022e1a9435184b9006a184412380ed0f061a2c34684fd08ca11e45c2854908b621e48b685f10a2a132a948c313021a1a6c2e58b7715a22e4c8f38007252216a42ce8235172a) (ReplayFast.packedGroup 6 0x485e219921723ca0f4c6885217867a46b468f8d191a6e123499d8d0d0356485c29b8cc29c5346b468f8d37091a4cec68684331a7a4cdc00387171a220f4c0d581d3242e330a46fc33d235a1e443cf88df2596388c6f78e290886010499f873f05824c5462c533fa35a4cec6cd8433000e1c5c6e082c107a6074c62c81ab19ca124c90b52cba6764b2c99f8dab266e4d0c0d58041054620b4400888108b6123c63681d119f604ec0b35343886647941e98dcea66f1e443cf82bb0e7d4c9e020934305454b9e02c8086a5971e443cf8e071c1a4b9c62982c11b761cfc6edc717000d237e19e91ad266e237c01e833d235a110c6ed8e2325964c56151882d110224a2965d1ad264d376e6ed848d091e4d2a6edc03d2679358e01e81b5257d237e366833d268e237c9a48ddb091e4c5467d8d631b9e4b2c9a6d2f31b054b2e9a692cb1bd1376e36688df067a46b47118ce509264bcc6bb8d63235a37049a692cb1bb54d36218843307ae2d2c5ac83b50766001c2bd89cea69346b49a59349264d4d2e15e8c6ca6934cfc9a3d1ad266f37bc703932b25cf18b4219803309220164151882d104e1f848ae80870ca606ac38691e507a636ea730c6030de50cf6218833b26760cf468c8d95268e0d1470692cf1bad0cf619d933b235a10cc7308d371a3e3434246833d1a220b0461b803500b24b9c69e86af06923454975876108b6220c43f87e311f6021c369931f83564b92973ce6106764cec686833d1a22358c66183472596345219ec33b08620d0c19e8d3d259e3452730c33b2692237c1a2833f1cc24c7c9758041235a4b9a98fc041235a1dd4973cde91bb636dc246845b263e0b046274e61808246b47148e611ba618b424682c118e20164973845a91bf4cec8d68db1266e36ac9a5804111be44d29a5c43125e635ac17592cf1b21237e24688dea6930cec99d834d06b20aec6c753479a320d346ca53458e2e0aec6dd5343904e45746aa534180824cf299fc041091a4cf646f82a2a67710c4219843506660cc42ff801f05714ce621884331c1a4b446ca5337886210cc6cd92d11c514cd61b68dd6a6674ccc6f7849126554cce8d6848d09264c9a998c0b305d14cbe2fe8627236213a4239532d8146035a995c2bd18a54ca64179134a64f0af462c532591be44d2991c50d264315ac2855315a63e124498a8922a63f00cc2488059086a220c3f18085262f043c1895315806618b42488059088a24a443c888310f622143f1882f22ba240c0438085226a1944329827701e6033c3d8868f23154c4621884350cf602fc17452e78866220c43d87e3105e457404388cf0ca606ac19d83bd0e1a0f4c6e94e49918a23ba70ec033069a233a0a4c623070e10cc21a81490c7612bc15c8c5d802a118a0a4c149095246848a68463005a011c293853318da30c46158c3718c6319c6388363119e04f41099162974b199c2634ba194160ecc5d24a038e1a0f4c6c7484b904a0a8a0a4c4a9140601e40a48387235a10c43d1826704aa09742198435234245342318015002e0064016852725c20ae411785fd0bfe18ec17484d506724c4427e8c5d1c3a2e845db8b3517322f2c53f8bc7032e0794139869501f64b9c42583029c3b095412e822f1c3a385c98b8581151d2e86233849117ce39242c08e54940705241c391ad04aa0974501857323424534970855f0ade08bc5f68bc917de0afc54693170b424c52501c149070e46b413184330f3e149c29a85330aae2e8450183b3057e0aec98f5317993e4c5c672531f9b9e371466b8dc11ba61244316813d00b21ab423a851d263b22e4445527f8c2649fc467531b8066233a6cfc921010d05261c38d9f02914c664909134a5cf170c07d824c92bb0ed44ae4e1382760d2c9734d9fa35a10c42198435002a005c00c802d009a011c025845f057217f42ff86270c760ba419c8e131b3e388c6bb8ce51a3e366c30982ed02760d2c89a882d100205a498bc2131c39367e218843505d2367c67d8c3119863334309849100b20bb489a8825105a22143f08473010a13a4087850a9b3f10c42198339086a0ba46cf8c37187e310c176813b06960a74416880102d2084c6334d9f886210cc19c843505d24b8426a8c5d09ba02946988d9f262b124472a4d9f851e0164222843108660ce46cf88850f8611d409e813b0a7a14946d153138c2e3982709c431086a0ba465b8c77193e322c6158c7d262212441a5805909a6233c2748825110a240a6cfc7db104a021406792c5226a0d2c3098daa98bb33ac7098d7b18ba34946cf844505260bb40518059069604ec98792c4a62332dc63b8c9f191632946158c7d190e111414a834b0276016405688cf261f1f4c41652e18f3209742938596a35b10cc21a8d5f8c8a01d415c4d45807a0d5c0da92e6999317f400e82b8990719bc8d643879a8a33249708d5f070e137c6418d05886a04b418943879a0a010430c83870676498c22e530d905e0a8a985c0a5105a1fac06c530989e61f22237c62d08dd4be62a58d6780d6121a6adc0ad0cce13226a8c0a501b135166a28d5e9a9b1aac28f4d459a0a00f41c3833b1a9a359c30b82a31a9a359c6a28d050c2e356c01e8387067620b4415880111f64c226a6cd05007a0e1c19d85331aa218646a6882d054535366828d5b007a0e1c19d880102d208546a6877525f1))) (q (q (ReplayFast.packedGroup 6 0x244e30c804124c618642218929122630c29cac34d069634029c9c87f08b94e463ba9386a71b051c9c6538f8c32010489a47d58faa11729c6c6b90a3d4e2e17592f3190d4e2617592ed1ae50f061c283c09ad70bac9768d6aa70f188497f538590ea247242bc32510ae208a9c1c7b50e3624749c0c87508814dfe3da844080b70a44053805b0025295621884331696101452a537d9a0a31f29bdc7d911054d9e15585e3064510ae378842a8d5310c421986a918fa4d9c69e86c1067200640119194a6cf4de49979366a6f3180c2fb8680a6ef1e643c88776a6eb08546585349836a4d229b9c83105594dc638b8a7aa693124c7c846a9862a1aa430c861719324ce4706833b06da0dbc9768dd719be35cc01e934905d64b149b7c82d100205a410a8e008d531aa497b536b8032008c0714feb803a038a71ec0191843008c070491b858e335a354ce3d0d5204b463b46a992363fac71e86a918424d9c0a48041021e0d5c151882d0fc24db4400936aa69304d49a4536b86ae01040929303086210cc6318c71027a1b040b4936b06714d9e36693030a7530860a48041021e0d5c151882d0fc24db465b82c91855246e7f580411c7a1aa4981812d184232ac63b8c8f12364d9c65e491b86c6246a9b3c43108661b041b483329fd738f43549303062a309c64c8dfb19be00f49b392f726e24dbc48dc2a30d5a04f4224814905222094416882b1166200447d851d0a3e45dc0b386d90db61bdc0c787430b4e078413787a90e3a3fac48d8057112209343e180a90b1d4dbe087803d19324dbc0a45371821e0c549b3803d02924ce470683691b764dbe151882d0fc24db40928c52a6db015c0da8082a6cf0cec998c363267138f63548431086645cc9978b770d56180c19d836706d64cc47038c991c1a36ec6eb8e3d1ae60bac14f882d10561f8447d82c918a600cc97b814900ae10c4219810f01060ecc1df8ad5080e1b52998c43308622ddc19d804126624d969868910a66310cc2188b7706d60cec99786ab22e6341465e8c950db61da465849c1876a0efc4e051978bee393e30186849c7b10c421a93308d5310c4219936300821aa48b9932f16ee1aac19d8367119e20ac47d8d05197a323c64fc7170db11aa69b186a918ee010422181490c5e10cc9b28c3100ae124c4948879110621ec41887e3105e45741578087119e47b41d881ab06761c341e98cd69227010c02088cf105a20ac44088fb08b61b64245848d0e2e339466b812700d6075c04e46a9a6c6010422181490c5e4c0c148843108664d9c4678825105a20ac400888111f638f48bd892908b6122c2468c9f0d52318c70b8043024e01ac04e81ab03ae059c6e281350e2e0ce435586d88d5322cc09e86ad22ee059c2f8851d0a3e1b6436d826f031e12f43a185a512261c5c35481be993f22cc0a48291195630ac64f813d0d5a01ac2f8851d0a3e14f425e848309e6329271ec041119e20b4440880108864c0c21884331c7a32ac65e813d0d8224a422d8167067230ac24581ab0032007c9824e3d8082233c4168881100238f49768443260610c42198d7d1b1204f4360816912520ce40fd8c3f0032008c8cb4e3d8082233c41688011c7a393c09a816926d707ec9b44e3d905a20040a4862f086210cc09e816903f638f419c93698032008c09680e09c7b1aac3608e3ca6cf4c0c218843306760ccc360853a9c7b110c0a48291104a22cc2f8851f0cce15fc6418e3ca6cb10d40928312a6c7341464c53618b0213229afc82f053d4d7624892e6a6b7043c97b5359810a45bc328535799320bb46b95355a6aa00d40178c98a6ab314c01d8c2aa6a718b43285351876625ba1c3c2a324c211620a4c387057e05229a7c041006a30da174c60305d14d2e398865aa69304f4727c43108664c0c19c86c11c9d4d1e09d813d1a1a4c0c6955345814602946b993111be94cce1ac82a2a65700d422d91c1010946fe4468820a35b221443c845a9c53199c8df91e09c4705f40ec4cc9806a220c43d87e322ba021c1db91ec91bf0b8c66482e0867b1f84973414982920cf4461c8c30c26184468c48c39c0e186469b433d82920e1c19e8e291186237c7034c5990b6206246fc041235a388c151882d11020af4636848f08b5230e1c381491c520cf446f932b08860104151882d110224a462c48ad915a230a62cc33d1c5210cc21a934500820a8c4168881235a3164246845aa6570e1c0a4933326560a8a999c82722ba0e1c8d681491bde18b421984352666194c2488c53268b01a415c93438be617f4340533f87024cbc1bd5333a68a0e1a46fc387029246b49998387029238a446f833d26820524706933b8de21a0a99bc1470f854cae019932aa65f10c42199323829a0ce298ac12725c701140e884b501394b2e0c7929f11e606ea714c8df1a3238a469b52178cde46c2714d1ad1a3e123421984351c5230dc03482c1057234442f985fd242e23c447a88851102116c22a8001007631f49978d2509b234c290bcd550e2e34f4378867c9c5318b402c848d088624a443c888508e613a444187e3006a0214087932291bf0cf446f8d191c52485c2ba88df067a346471492170e6a237c19e8d191c52485c38691ad1a3e34dc2468d1125c615dc15e8d1f1a3234dc246862d186e00d402c8d5511e223d444287e108e60214274810f0a19) (ReplayFast.packedGroup 6 0x1daa35bc6b70e8a0c92744c07524913a0e20f91f89347266c4d1899c9d030f241d3412f8bb204bc287486595a2194241fc5b70b661d9c910446d87aa0b9a0cac19508c21a020cac195008e013401680190cba19bc2368147027a3a0c73f8e8b107e20948b68ea51d1920fe30b860310ca0cec740446d832a19bc30186ad08be011c026802d0032005441f8e7f1d160a3c30b80a508da2094432833b08963a061af83371d0e0f8c74082ed226911b62fe865d089222cc2f887c30a3a14f42368e8890cb0a9417686711d0120fe0ca8e9d10ca185c1b18047107e19bc32e86ad08be00b422488bb1222208c28e86d90e1a3acc316846d054617f441287c3014a30947704eb388be00542fe853d090e0d8c3378047005a3b5c9da8ed89d3b00b4432861706c64c32432c0470cde19743568e9d10ca22dc44b8e9f1d4b029426e936090cb011c28f85811d3d20fe14782930ce23a42225c44b069a0d3c73f444b9d060d8c7494195808e4ebc7718ea3051e0134747813d18e61184016801b0032005c22584490a2619bc26a857f107e45a4459851f271a146c2f485df0d563adc9b7860b1da24e949d18eb3014647a416c87c307aa03dc7528195066e3ba419d9375105a20040b4820703fa093443293b0907f005c02393af1dc619bc26a857f1d460a3c0268e8f027a117c230802d003211242898825275a0cec1a5835d06ae3adc7688ec327464e949ba91351d663ba42ee85df0146147c45d883f002647a475283d506620f2c32d53ad8ff64eb40b453af808e0134747802d275e3b9c9dac0a5027a084c26e858102d21fec8b688b309924ece2f4851ea7631ad435c83dea75f011c9d784dd1dcd4ebe00b80471d460134747834b1d6e0d7476893a3014a00b49d891350bba4ebc3f2916d0992160477353af805a011c0268e8f1d46005c1a58eb706ba3b449d180a5275d4ec6052882d0fd64ebe06c93ad84263b9a752c63b0c723a940318edaa30b1fac8c253a385da3acc33893a2a6df0bc49b753ab8c060b9a744c4871d114ea628e800d08e94c7698e8518a74f0d7c17882a4a74b19c495b82e6a7470f8c17353a186c208448bb539f8ea216529cac6710d094e2e3388680a7130c1493a53758c2644d29b7c35d0422458c15253678cde134a97dc67b09a94b3e93e9134814311240a280a10f8546be3178057055937b6316849100b211ca6dbc62f1729364631684910ca5363e28184848f8f455c3e34d6b9176200c0b34ceb817a02fc1fd4cd38e124a8256dc5f50be613cc242801d09a5295602082a4940710848d7491b807200cc7384853828e0d141929367054910ae42985df053e20948b4884d0855214e190800310a620ac14e4913a38e1172419d367054510ae190831f0bd2003c16d4429a6fa1aa49b780410c3210a42158833191631dc64a938b069604ec152882d10024dd40b448339066244c1a2834b19b1244e41986190082244c66c82a30276209441688b3100222040b4845d0a52378456d8de49227010430c82a3105a200441291691066244c9768ccd05d60f5c8f08ceb0f32097429485971905244e426813b02d208542948e430d72101419248338c3201046698d9106ba0a8c416880114064e7a215c6190082095412e837f271220cc2158d911ad636c4151882d1056200447d891304622952489c91b1b22334c4898a03842a369a489cd9119a605ac0d58433080e244a48dc4311581244e1d98a030db910ae30c8041085634046f6813b054620b44008169042a396a215c149086210cc357842b19b24bb4666891307ae33ec5a58385123510ae357861900820524219813b08560a8c412882d1056213440088fb0646059c36c838503561c341e98db6885704ec3578619008210ac1514833a71218640208c8b18ee32549c58cbd02760a94357842b904a20b4415884d100223ec192887708121b6a214d36f26fa1aa4214842b06fa4e249ce882b11f620b44008619008210c42199395084a109c0fd876102d205ac09d81ab1b62363c8f2870d0db910ae30c804108624bec215833b259d10ae30c8041273a20b4440845d085633d426c939119d510ae020939d105a2004976843110664e7c0fd842b08494e7e0b4813d0a52368a9cec6191afb01041514833827618640208149104a20b442688b3100222040b4845d1afa0e1441983229afb14a46e28dc915b716949c648338d7204ec0a48833063e1e6412e84330a52165c7218d7d0b4a0b4456d52fb8292322c63b8c8f02760d2c1c282a3104a213419186b90a5232aa214d37d26de186402086a91a0a322c63b813b06964bec65e92a708514bee357834b02764bea9cad3890c3201046698d010d5e0a8c41588fb24ee1b6a9c4d39519a60d8c6d8442986e610c4219816902ce07ec0d58428a6df4df435481491b2a326466f9389070a36ec9ce936e885310a437283d2a73b04ec1a5939b1c1a1abc97d539b88620dcc967536f9b2a337c1a58dd726de4bb46b982eb25894dbe6eb8d9519be04ec1a5803d26dd4e261a5803d2736375c9ce938905394e7609d936ea73700f41a5813b273238343ba8682a733185c35782a306464d9e426882490674d9c41282a30bbe176c191883305554d9e418884d26cd4bee01e861725f60a8a4a6c27312994e5e09680e4a5f710c4416882b100223ec0b492fb0db5)) (q (ReplayFast.packedGroup 6 0x3e62a0853f09da13ac8c940f581ea03e43e1409f8b8a171c72c814f013e289450b8a2a813f396449a809f1cb217142e3814f1346168c12b825f103e37ac118841906ea278240fc14f013e188469d881f19760bb49ca8d86903f39642e285c7029e268c2d1809f06e634ec310881f045633fc1a58daf132f1b0439a86f2813f39642e285c7029e268c732899719fe266c40f8a0f045632ec69d834d1b5e027c1768d87126f0f8c213409f9cb2027c49ac5c5126a167c4db49358b8e26d204fc99719fe39642e285c7029e268c507822b1976266c40f8e6503f626642e58a25126a24dc50a8a2b0b3a05c469d834d007236bc4e78e4d0a2e160471d89bd066e17fc30184d7013e007405f91cb1b0e389c17692cd08d6286a4dece59029e266c40f8e651a760d346d7899719fe17142e389a3141e08ac65d83e3137a0bb46c34a0f9cb2053c4cd881f1cca37ac1af8d3a9337265c67f8e590b8a171c0a781811345265e7328e590b8a171c0a789a303f6168c12b825f02b608c44cb833b06ca36bc69d813b007a185c0b0d2a702c1265e72c814f1cca207c1b18d3a903f17142e3881e829f34ec4cd87751336283c0fd814f19fe00f44cb87611cb226642e28e650c2e0d8c4ed816b10021eec4878a190dee1b72507c14f19fe265c72c85c50b8e283c732836313b627642d0898c941f1dd44cd49cf8b92171c617476b8b92171c2e58481090617f400e84d6829f266c3ba89970ed634ec72c85c71cca273c65d80491906061471d814f029a39346d78581069a27624e7c99713361dac69d8e590b8a283c50e85a113b6273c4db4a1d8b8e27644e789b4941f26344c489cf869a0bb46d78d8707c610923eac0410fa91dae69d876b1b5e266c1158cbb08420ffc4cb85a30756273c1a687751cc9273e2e285c713b627644e789a703ca1d2c3dd828105da4a1c21e476b933608ac65d8421132e1d842d18e5916ee05341c1838f066e359435586c11cca34ec30b80390ed61c34369890f1102277c4f8c5351c15277e26f845c8ed700e42d185c50b9215f429a848b1c161dac1628c6e9337266c3cb878f0a6e1dda4cdc9970f2e1e3c3bb89e11bd633fc1ae8d3a932f168c3cb878f132e1bc43bb499786761d841b2877506e236bc7328cff1a7604ec3578617007a059c388d2130db5168e72c87970f1e1e742e389f10e7e168c3bb89df084628743888a230b422682388ce591ba21e3c4f885a30f2e277c3bb8423143a107c73285c70f661c444cb899b0b5628124cbc5bb0b9616844cb89910e96283c4cf4a1d8b8a171c4ce8a210b4a281a4efc9f10f2e1e3c2d187770f3a1cfc7328dd11cb217149b089df0e22276c3d98a198b76171c2e589d913aa16844c68421139e27743a58a0f8d1e45c22d1ce590b8a283c50c8a2b0b46281a50cc59f142f16745064a0f9cb217142e38a21144a16a450249f19cb217142e38a0f13c227c437889a39346285c51085ad1449285e2d085a7145527c650789e11ba2396412b825f13e2060411849f184ca1e742e3842306da0e944f889e9076a1bac51149f18b8a171c4f889eb076a1bac51449f18b3e27c41da86eb145d278672c85c504ae097c2e389db13b2167c2d089e1131a14dc3ba8230941f374469d835713af14dc67f49998b8a17242e38a0f1ba22dfc50b8a191cb216842cf8999143e4e8c37286f113ae28729d1c7970f1e17243ce873f0eee287421189d78776275a04cc0990a112dfe5078b7f23fe15cc04c85c50b96143a5bfce591ba205e40be93a5274617242e38b7f0b4229729d2c17d1ba217142e48b81274714dc732936186b234ea986c4a71dad47a60208d3aa3b73b8c71d4a0f941e17142e585730a0d3b663f387de9d67476c3534a1b8fce1f2a507c5c90b8a28642e58a0f0756286c34787b70d4e241c43a91a49d3b043c2874ca38906120400a85f308c5145644187e30a2a4b9a64bc14f0a491afe65d8ed90c221afc64b8ca318f600fc22d888310063a7465a821502d20d746404e9d8b92171c09a813d027632bc64686cb0a49328e65d86bf192e3b6430885370a5632d46608caf0ed21ab48f4845b10fe23ec36d835f190130be22891c28d7f3a748f48ed90c22116443c888310f622cc417915d1d661c346178ca318f61afc6608c8123c70d8c15146bf84ae097c2e385cb0eea477430186bf0d8232d41178caf191a4e342c08ca909ae02fc8f1842c99470cec1518c80985f3b648f4861108b221ec8ae8eb30a6e3304617871706e2324a617ced923d2184422c887b22ba3acc2e4870d11061f8c986853719821c5441788791062172c64082a306b2324c9b082c5185e14546518489190a36dc1c183d28a2b21ec8ae88830fc621e4442862d1bda0164328851501094d862e285c91db2184422c887b22ba3acc38688830fc64c342be9361096a30ba9b0c5c90b964b9c95e9249a492328a986c5c90b9606ac0e88c2f25ce021c65180572493122464251e98082320274ecee31d3a32d2771c5c70b963b8633784ce9db317242e5848b092612346178ca31daf01ac2414eb38c2217242e58d5519461224642862f0ca6122c249848300d630ba74ec4d909be32a2746c6f7031e1ed41df844110de20244608917037e151c248871c9d171d740fb83fa8ed7015c04387db0fc620c444182af0bb6116a3a2c7af0e86) (ReplayFast.packedGroup 6 0x286e0348e05142a26f43078652943312d42be4a158b8a172424584930afa07446354a0f98d6127471049d7807614d470249bd8b92172c317862d127735842448e2091a31dd46f348678eea4e52334c4ef115e19a204fc0c300d2095c12f853719f233bc11784dd014a219c468893b0a5a338c308803b13be21e444187ed01b2085c04f8cdc927733e4061825704be08bc67985810b8a171c5208b17042e4a8c66e87751635234605284dd067624ec4598cc70c2600e4468882d0fd6220406c845d042e338c66e852d06da33cc40f8cd492770cec4128cc711a3184c01c82a490cf14dc4338cdd05e2331a433c6210eea331c176939519a1207e2c0938c813f1dd4459916d085a027c67985811d4a4e343338cd507c6334204fc7750c421e5c2e4825f0b8e11448e1939507f901f6360814d06de0cda034c09f00d232ec03e8d3b05e20bb46f58d870d6319c40a7c6210eea19fa04fc07d13ae053c358809f00d2095c12f85c7045e2902358c53700f9053e034814f197517be30c8a54813f01f429488671c9901a603e85c70b9614a47268e59013e01a42c08a0e813f01f429b8cff013e17142e481ab0bde122c2be87351ba206d46378043260d01a603e853719fe027c2e285c9035617bc245857d0e6a37440da8c6f0dd626f4132879d0b8e172c03580691c4e0e9c2338ba7075e2de22f7c07d1cb214a4726881f1c76160440f8e3b11a2382c03e853719fe00fc72c893b08ae21e4459916d013e26f40c785291c9a04f422185c50b76171c28f85e90bde1ac450a80f5099202ac50c8e270a8e127c4638bdb04f6207250cc07d0a5239344688e0b0a6e33fc01f8e591276115c43c88b3027a147c2f78443110626f450a846b002602b46c38a178c424e2a50ace591276171c2e58be6937b171c2e589bd141f46f471d49f1922e23b24dec07d1cb224ec2948e4d0b92171c2c08bec9277234470584d923b52346299807c919b3b64042476b80c618cc23946b78d5a1c448bb407d8d6e382c03e8ee31c76136472c46b780fa1adc2848cba8d6f3b8c71d84dd1cb101f635b8e0b00fa14262e285cb095204b4284407d8d6e382c03e849d1c4e32ec2e4825704be171c2e584b10a4e14d472c8e4d19fe08bc109876b1c76160454d8a9f08ce2a023b5c4b10b8e172c26785f525f901f635b8e0b00fa38ec72c8cbb04ae097c29a8cff045e084c2e485cb09522a2c546876b14fe119c713407d997631bc01786b71c16399404f825704be171c22380a51cb212a429385351c9a33fc11786ad0b0204f4109893b1502147c03e87cf91721f3a35bd1e90d6d1b46902871c8d6f1adc36888679cb216048ed46b78da2399430a845d10fe23ec43c884d1106027c2e485bb0b8e393422891c31b5e016c2958cfe80b71abc401861508860d3c43b813b0db61b6413781e10d6e0c9419185a70b1a10240c688cd11a2216c433881d071a016c93746d19cca185422e887f11f6220c4018879109a110c04f85c90b8e1b447268451238636bc14a86af1cb214ac67f834f10ee04ec36c826f04020c8c41f85ad0db520fe2e285c90b76171c2e58c0b180e065c95580f51033230440c46d19cb2027c732861508ba21fc35688791166146428f813d19fe04d40c788d7110620bc0d586d100f201144de833b26c206140fd883e8da3185422e8883105e1b444dec2a31a751b46637861508ba21e445986ad0a3e04f467f8145026a003c04f8519031e21fc46b88830fda17142dd85c70b964d844de87670ed21b446f589f10ae2305c604827b0b5a06ec553880504561f5c65d80f301a927c619d8cff013e06ac2e285c90b8e172c95c85b317b607ec24781851c4e005424149bd91ae23ec30a85b125761b4a4ccc70d0af91fa603591ca893b17242e5849c813f1fa404f85331c15027e3f48ee31c7614dc67f8e59007e136404f845d0c3234ea04fc7e90a5239347718e3b1cb2160429b8cff007e04f404f857510f2220c45988030a3e059c0b186ab067608548ee8dea8fd31fa472c47d18fa221fa3f4c7e91976027c4cc8e0b0c4615cc8a649999dc638ec04f85c50b8e114c26c899902fa05e44de89e196e6296c2d08b70937b39949b089e09333382c73285c90b8e33fc29d803f22f611448e188831b5e200c09d834f02cd1fa63f489990a5239324ccc5330a6e39647718e3b0b02027c061825f2482382c01d80a5088e26642e485c70b9633fc109813d0ae624ec54d816315021fec23387c31c4e0144241449d80d6127424147e98fd239624d1c4db08b9239e25692fc8fd339947718e3b014a13744de89a313e233fc10980d90fd21fac3ff882d02c6004447349f1937a268c732809f0a6a382c30a89df110620bc69d82a506b227860e98dd0937b00dc01d89f119fd268e732809f0b92171c4d185351c1618544ef887f11f626f47268451238636bc0be81790d5e34ec178834d1bd61b6c3b0842e937b3994705861513be220c3f18879116645b47718e3b09ba029404f89990d5a1604262851f271a04d46d7817d03a607442b98c6f136a389c23392e6936b09942e4879d0b96122424083a70bfe0cd24d1ccff042634ec30b8363254e05aa473c8e71a75266e22e926114a924d62e485c70b96134426780230c06149240fc5c71905168e2e385cb017e19ec26b44198d820cda0a7c2131cb1)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c2c387491c3612246ae862f00ae36dc15692bd0ca6194437c8691031a1c542c447498c5a016427587488ec7137c01d8ea511261172349c0690c2214ac2e285c918ca07443b3845d1c3621ec8ae84b50afa1c346aa41b993ae027c00884df007601a430884430a5617840dc8e311ca6029432f866308ba21e4441887f0fda23ec46b869318ca1d9c70d848d0ec6018c3bc8d5c8ec714ac3b38e1b110a38c40528e530bd617a43e18903026a12fc3fa469389be00ec308845d10f6457444187e310f2221429585c50b76172c2498693021e143c24f8e1b00b21d2623a8653010e1c3c38a8e4925551a4e26f86690076184422e88830fda1e1c249887b22ba16ec06a820512164cac387871500aa464a334c4930c22014c41041b98bd2275c04f801109be00ec03486110b76117443c8883110a22cc3f687631c8206e463084930cd2147c007800d028205143a486930f0e2014410c1112655201645884ee8f0f137c01d820f022603523a4c5c70b9637b444d8bd28cd3124c26f803b0c22117443d915d10f220c444285e10b9216ec2e587490b0a19a46f68e150912356402b8db7055a4af4329932b0ca21be4348818d0e2a044408991928cd31d2424984df0076184422e88791166221444185eb088616ec3c388210a2e19a440248218b8a17244108bd91137127c70a48058b92172c28b88050026385402b84891ab11e1e349874909be00ec308845d10fe23ec2f4859f0da61c3c38a88eb11de237444d823d0ba906e604f87631c82275c00884df007601a4308845d10f222cc44285eb0bd2110c0dc87490ece385424687871042145c402866981ea028c3498668913722bc277480f901e23e2410c5e90bc24ea2402c51708d61f0a3c3c7671c2a1dac6ac8779896a07443c785c50b921e742be82c10e7d1d9e2e485cb261906e60e8807909be00ec308845d10fe235c47d88830fda21e445985c50b8e172c28c851f001e04d40c98787180e284413d81b9096a20144048bd3117a238424685d50ef2151a3b1c9d7013e004426f803b00d2184422e8879116620c42f485e101861e3c2e285c904ae097c3ce80a50cce160440f85190a3e003409a87631b1a36d46a0876718ea01140e884b50afa1cfc1b382c1030a35a411982af07c60e0c198476790f64574441882f0fc6137c01d86110926242c4678651119a021c3d883bd25951d8e2f4809f13ae004426f803b00d2184422e88791166160428f8519026a00348b680a5098a207c333887b22ba21fc46b88fb11061fb432e85e10ec61fd441086d30db21da41ac889b1216311c6288c410ece0f8c00b82e69217184450e489b80d21e3c3ce85c703a615cc39f8c4d09262f7a410c61108ba220c3f18717104206ac0e98c4d0926021a410c7170b8a171c5f992bb14091fd605287878b8a172403c804503a21e1c3b3c6d30db21d9c19d818503f603542d980f304fe1fd408c47638bd2027c4eb801109be00ec034861108ba21e445985810a3e051428c8193026a45b405284c510fe235c47d88830fda16ec3b1804503a2208436986d90ece0cec0c281fb01aa16cc079827f20a920860e885c50b921e1e3868a188ec7027c4eb801109be00ec034861108ba21ec8ae85c50b921d8c61c849310421c3438b87870af920862f086528ec7027c4eb801109be00ec034861108ba21e4459887b22ba178424587630ca51e1e0e98d128ec701a438a870f0bd2242c61c40118a5601a42e285c91bf238446ff860f0d5a1d8c38687171b7e074c2be84b5136a00443c38d1c802316042238ea51132226c45c88210022147a4dac5c90b9618bc31689379aa612246f947878b76197c034870f0e2a198c3c389010bc200e424586ad0c1e315c48588b522ba1a94328490b8cbe16ec33188ef118a2394245858109ba02942e285c70b96146428f800d032605142a388cd0baa03e460348cd841e044c46680d48ec738442958dff0d5a01a430785bb136a28ac6cc8d1d051e1d8c2f086671aea24dc8af890a926f1b4c36c87610ed20cec49b8dd88ec71604356860f088e3a9444c889b11f622e441086d30a32147c314862b0c5a1d8c3b38193246128ae356881f1166242436c834d1a3926d6708852b1bfe160435680690c1e02943c7879d091626d439f8a2b1be612443168c570582354c1488063145e366451180391a3928be1608d53052201140e980c304ae097c0a68367030a08cc51783cb066128be22383d507c635d468e82ed1c5128ae2958dff014a17242e584890902120c6a985ff00a201ac1488c57005e288c6cc83cb2281288e223881f028e1f3a4dac48b0b8a17242e385cb181230342be846702fa05bc0e98df3000e36fc4da83431b3116262c485872325287e2e485cb1ad212247164a1b8b92171c64b4a15829a0cda4ebc9d70a56391a4ebce37013e01a472f89d70a6a381426d860f08ba21ec8ae89bd142a1c342b88a1b18d628762498652943717142e581310a1d285604f8e3700d2397c4eb85351c0a136c307845d10f645742e285c914361c5c6e681d30afa12d42e285c9013e38dc0348e5f13ae14d470284db0c1e117443d915d14361c5c6e681d30afa1c5450a849f00d2027c72f860f137a38dc70284db08ba21ec8ae865118d6220c3f18879110a388402c8ded08ea13ac2a0932b010e044c0dd91d51015) (ReplayFast.packedGroup 6 0x17142e4879d143e1cfc38b857d0a6a122c4da804124391a4e4778011039e0d642a185ed0576355a2f6c0490b92172c24491cb1a9e007411580e68a8717242e58dc30912352a297c28f10ae17c4002884a8007171c64188ef00060514407852f0ce202cc17283110a8514be0348a1f0a5e01a450f860f1a0e35646ab8d471a860a3c22386af0cce208c4178e1d0ece30f2297c60f0b92172c2448d231c2a36746bc828f088e1abc3338823105e38741608c5a8007051440788ef002201a42e386270bce17942ed862f0c5a13b450f81cf190616240018d571a8e472c028801d00d630f40198e1d104a20b43f08881010a043c2a18d43015a1f0c0a38d5d0a5e116c4da454380921e5c12f867105ce20f411583f8800701a42e485cb091228643168d9d069a171c64185890bc617843cb825f07fa35e405682691bba0f5c17582db000645a441288da84d30dc497441cf8b92172c9244145802201a42e485cb039e18bc316924900d2073c317880f0c5a287c31586290bc6179431385e10fb223bc1b3814d0b8e0124641858904d228bc309828f06ce273c3cb825f0b760fec5bb838f1aba355c6a18d4f239602b4175835f00a201ac61e829f00662094416882b0fa645a43f088fb028205148f082d9010e02141ec80f104ee207447c87150db109a602480690c5e18b450f86270c2619c42f680b31aae0b9c8e583e300a201ac6a78c3d06be00cc151882d0fc2021408780e2839f01a43ec88ef06ce053440780110f2e1e3c1348cc100921a4c6b481cf030a08ac3bb8682839f171c6418e41139e394c2248613051e06ac0e78c750066015c04387db10620ab46db82fb0706450494186ab0a863632349c5c7190639044e78e53089201240348613051e0d9c0a6879704be0a9c1c785ed143e45045bb8d8d07f61aac333822b058217c40c28c750fb606ac01992e684d30aec13445ed871e4504301802684d323bc0e98268855720c43ed426991de0d9c13488ef0bda203c15586928bdb23bc00885ec8d2705343cb878f04be01240c2822b07f61ddc8cb8336855723bc0a6825704be19c494182e305ca0f8c00b869284d31f644778367029a273c40780110f421e5c134878f0b8e0c3c16785a3055632146ae8d59009206141158d610eee353c2c0835f0ed22e32155c2fb0fb223bc407801100d20aac2f6c6bf0a6a3272155c367029a273c1d587970f1e01240c2822b0eee20342f686ab0d5a45041c18535055637fc418804122b52036309880d144a111c5158de71bc6160429a8dd90082456c41888b3055a003428f4a2b86be1da429a93411c09289671b87691bbd20364068ddf0a6a0d7c6fc88458db6010490d480d851e17142e485c7108a0d7c6f38de30b022c6c6078c19144a203417b4845888e171c2e586db171a2df448484bf0be11f6647789cf0756203c00880690f2e1e3c2e285c90b8e32046a08d2f190634a427687d9059e19c405982e707c6345c0e98d350eee16043b48b1b181e306451282f5101b063c13d81bb101a2112276c5c90b9613b23ecc5c7190634a468586670526183c4e78d2f0d5a11240248367029a208c3ec8a2b145f08ac8a74a2b86ce05343cb825f07f62ddc19b8383071e17fc68382af00a2018c8e58d22943b02cc1724a198ce2009a485c8b1121528462e485cb1dad275e3f1888e9257015c95f490b8d7e3272407c8ef002222c440748ef802231ec458c5c50b9622c2466c6232299135e2e385cb016a135a45ec0b3232922c6096850c91370cd41fe4821877206ec901843c901f1afc29c8c9c80233b8c008480595a247b23facd790912350a3c3c6ad0db11de601181848ec7015c495469384660612331c31305760c3a32fc14d030917ae24989228b9f124c66445878ce20b9a2a1c6670be113b6317862d0373341c2448d2283270a043dd8441234e489a0a1c5c50b9212d40eb857c813f17242e58c5d0905004606180690b92095c12f85bb0b96027c0088cf919de08bc6818447014a137430781b919c600ec4ef8879110621ec418916d0fc61fb48ae87490a8613242f5865f0cc6050c67484890ece332c61a805709261e1c3e191ed010e0abc0c8870f0e2e1c5440781ba8287340c67c8ce30c1e00ec4ef887922da137405280c304ae097c11785430992198c32f85eb098a1d2444284470b92171c24684ed0326050c23a8bd700b212d461a4143891a183c01d89df10f211ac0a187c28327144c29d414383261d24307803b13be21ec8ae887f11ae17242dd85c719e611448e18cd50286161c37b91ec8b0f151446388c1103a23b410785cf0b65150e3a4860f0076277c43f88fb10f2221422385c90b76171c2c0858719e611448e18cd5052a1abc349870f0e2a17c432f84bf11de23143b185430a8a123403084728ec717142e485cb180a168454c47498b92172c317862d1996122467446938d5e1b641a68cc68cd32a542d08bfc898f2a1c2d08be2837313742e485c70b96149c6798581095206e46748bed17ce119c5e541b98b92172c65140118a6a275c04f80690a56004422186110076137c0dc84c71c623904356845d10f216242f8828f1a5116262e485cb0c5e18b46ac84891c29131e26f803b00d21844221852b0b9216ec2e580a50ec6394c3498493125219a443c888310f62214418916d0fc61fb48ae84c9098e)) (q (ReplayFast.packedGroup 6 0x8046a9848d0372184422d8879116645b402d8d5d039e02ac7718d58815717142dd85c70b96160426c851b17e6147c5f38bcb0bd21ad42b98571099228145fb80ab04f61ecc07c42718b024ecc7524201895217142e5850680b7016c2938d5280b708042458003088a18440dc845b10fe23ec441880310f221342e485c708a2470c6a382950a26073c2dd85291ac235a41a786af00b5080600185271aa618440dc848d0a4e354c2e485c708a2470c6a381cf0b8a14a46b4834f0d5e3e4490e81ab1331073e2e485c7027a04ec6ae8c2f1a8d06e60208d0681db37b4013c88d1059000e0018026813f0d8435b405b90ee48747c886db06460804105805b0b5a20fa013c5c90b9606e2001c64704e223bc001852b1019000e32382710022073c47785890fb200cc309828f013211242768a1f0d5a000c6ab80270be22094151835f01da17fc34940278cba135c0138e14800713b450f86ad089209c432388ef0022073c0248613051e16243ec80990f2e1e3c2e485c70b9612246418d59000617c432e86671a8602cc173809f105a2204494844d0c461a1407384210eed027e2c487d90066184c1518e1d06be14241f185e68007191c00881cf0b121f640198613104a21e4151892906b211342a186230006122c04f44ed84e21f12226c5c90b9624da138c44d0b121f642f68d4504e20aec2a1444d827a04ec276880d0d961422138cd57089a16243ec80330c260a8c413915d105623ec41688810b8a17246a292d30a8606ac314848b0afa1c3439a8a1f04e21b62314c0990b8a172422d86531aa61c3424c857c8bdb0cec1b1835d06ae0d2c50f85430a121b0439a91dd0bcf17242e586be8bcb184c1ab8d45001a358a2c4c7671045161601e936e89db17242e38135027a1494406446d84562cc2138c5c90b8e1ab4357880d23861422013c667004e35e20aec03d23c503b61a683590a12150c1c79140814f213414a85f1064a197423640998c8e189c317862d014e1f643f4809911de03b42a1864b0a6e287a076c7e910790266317862d014e1f6404c8d5709da0d5c1608542814f026419d862d0c5e189c32388db014e287c076801111de073c27681d300920d341af8509029a061411585ed1bb903b6316862f014e287c31489b5092600d404c862b0bb6178c2dd834f08b621e444188b310061f8c28489cf101a03b409e851d02c6147c0f0827081db18bc31680a7143e02641a78509139e203431489b5092600d42ed845b10f222cc2f1815d0a3e06c4316862f0c5226d40538a1f0132057407681ad0b7618ac2f18493006a176c22d887911660d3c28489cf101a14742a388c7103a16144de45098b92172c28440ed892600d42ed845b10f217942f380530f8603b499540a78c5a18bc31489b5092600d431585db0bc617942f385c90b76172c29b87490a52116c4de880d10f204f4459851d0a3e16042c285890b4620640d881ad0a8e231c40e80530f86029c3fa48198c5e18b4294880d137a178c29b8749027a18a44da8493006a176c22d88791166147c2c2851d11061f8c401862b0b76058c138c08b010e09c402a80531032151a46dc62d0c5e191c2a1864b143e203c316862f0a8602641ab84ec8c9702641ac84ec8c53191c46d862d0c5e18a42998a1e8c5302641b184ec813318b431786270c8e026432589b5121e355c16087d90c52236e29a88ee8c5318b431788db143e192c4da862b0c52176c2f185bb006213b41518825105a20ac459880111f62894293880c944b04f428e81670a3e1b6436d818f0e2a1d0c918490f8b92172c24c84808d6f08543b486b691b7192c29989b48c97243c01f85db013218b4317864b143e1cd4512845b110620bc46d4a258c5a18bc04c849302861f62325c90f007e13b42ed864a921f18b431785db0c8e23bc27685370082287c325d33d0bb6178c32592da8ffb1f743fe4857807a059a41ec2c11aad1afe6ee84891a9d14266ce84891a8d0266317862d0a8614244e780990fb21afc018880d027a20f2406c5c90b9635742448e1a8d7f1afc3e2c647101d1afe317862d0a861e3c3ce8647143e1cfc38b80070f8a23bc0be86be8f8b18bc3168543143e1c5c3c7879d0c8e1cfc04c87d90b8a17240ad8031036a47fc2be883d091600343e28086813318bc31685430bb6178c3c785c50b921e74323880d0e92215c04c890f143e1cfc38b857d091612c490e89b4921f14244e7862d0ece386c406874910ae04f42ed85e30a6626d44878825105a22cc40088810a3e05a422e85a51379243e42b85db11b70a8c27640998a12273c31687671c3620343a48857027a18bc2a185db0b8a172c0d581670ffe200443f890f11b6287c29989b508b6122c04c48db8bb6178c64f480d83a21afa284c5090e92203442bc03d09d9203640684ec907b06d4316862f0bb6178c9a48167136a2004299890f193e287a406c5090e9218bc31685430bb6189c2e485cb054620b43f0883d09121d9c61e81b5101920f6317862d0a8614243a48d9d027620f46a287d8907b18bc3168823857a355a284c62f0c5a176c323815b002213b40e786bf035607443ec8033054620b43f085731046124c28489b4904717142e58e9d011520362e485cb0902472c2458051010d1f662e485cb18b6122461e46bf8a6e191c276862f0c5a150c2ed85e30f1e) (ReplayFast.packedGroup 6 0x4f407c45578a4e155a6a2c4151485350e2908cd297af0f3c5eb4d418f66175262dc0cd147131360d383a88f571a5c35a84910895086e10d85d08d2f1a5c62d87ab209108768db821c93af01646a489d70109112e2258c4c8f570d3c1b1900889e31eac2784d3b877e0ecc5da41bfa31e06fa691c3271d05345e0c6838a9a27102c40c4d0b8b563002403c15f100d341e37b85469a071edc2ea4c5b8d2e3e2a35ac6b518b5201e13788070375332e3268cca99ff091c2784cf3892612448134cef89263aa2674c62d24fd338e020845c99bb00240d44cd58c9a2d12668c3ed04d5332e3db8eb30ba92d7e5af81ba999305541354cc787720ecc55f4cc1877e269265dc63308ed32be29a85271fba04f48904c9f8066243c24880592331324e0d383a6990b39ac79184911e51320634d850a98f74dcc4124c75803e0272434c869120931be0aa8c389197232c4364ad180724614996444b88963a3c1a58eb684770f8c1be41c1807a44d20dec1c1047606f2276c36309d911568f68ad108a931964fb83bf17a131863da827924b531761a78f7898b740dc7c1834f20092de60588b7898af07dc1fe4c5180ae2a62626c44b1d4521663da827910b1311e13c843d887a4e1438e4c419db63ba42468ed4885b07dc0f6842c987b01cc2a9848698730f9419b4c358df206348c94c218f66306613d85d4981f0eec1d68ae097db403c5f68e9496f3088c06f483b80922de2156c83b055920661408818943f005c50f4c0d80b24caa604c3bf15f921661c6885908792fb6247901097b30ed44d44bd78f1a1e6c37486570e7d2f4e1f482e6974f09e440c42418376090410c4b8d829a0cd25bfc009030920663dd926910312df68b7808496f308ac610818481df03bc5644b1b80ae4caa550c1530a491b4636885d4953f0ac41d34a9b8df21c7254cc035010a29568e08922948348142ea4a2f922e23fa515c8810bd50c36186869c944b103c2008af0944702cc0714a1f803a0272155c0350926015c8d782ab0109277e27a91b0937b063c91049b580d61212432c86508b1268e221915a8c9700cc3254853852a288a35cc6b910a5266e2238e2890ab0d6c42a49998c1e327a4cbc34d2731255e01e8e12926f0d5c6b1492d886a24b2315c1550c55162613a8588858300f416049298076268a0e7c611039d04be25a812e923b00dc9d0491b8076277a48cc0fb250107960f2925c901b186440646b783461ada2c5c7090b152456208923e921f00cc9ba48db833a3a0245bc0411235223620492b0907f09cc926483d888624a2411c293123120663dd9126901f171c8a1480d808211623fac427085e07ac1fe45eb8c2217aa276c61909d91fa63088d7c8fb318d431b87a487830cfc1e047c58c3e45321c5c6f907151d9e03984828e930964128822e8de718f424246bf80de09aa35bc2b5074d1ad635a834d06963f4235acfa706c642a234bc69721660d8c7d54697869a0d2c7f04693a20a0d3484f442b8292373c6c18dab05d60f5c1c2842a8c974c64041462b84be0974314c6c5066d17b62e5810304d5179e13c81ba8b1714a495045898b4217422a1c27304fa09e44ab453f89b2160440f85b711aa22da28ac401080a2982284c6970c1513b6020899a89af02cc173421d84ea0872264c3b5076628a223ac7b3253d1136357832281df1ecc13d80ef2555073e246921e8373160426e8a8e836317242e385ab0b422fb20a2c5c50b92171c5468a9f0b3a2a8202dc13d25b9000e323880f0a66000c3108d1d0c2614a46ff813d007a22c464e936f1bb21dd402d80f906760d5c1a58dbf132e36620a1c6c10de503e601e91630545016e1098e048007191c407814300b603e4001848d0c22026401f813d08b6220c43d8803105e45741608653028a058c1de8168828b32041098d348287016c07c8003091a18443238143008206e46498011027a116c9b788831b7220bc15086b11add050e07c8c811a26000c24680990c22191c008803708b621ec8ae86530ca21ec438688830fc621e4459888500b604f436685bb028630e402c8ded25ce11d4995868f035a06c429f929f01e6245448e881d11d6162c35a851e80b703e4294805b195e05143238011006e000c246861108b6220c4178037089903e6001848d0c2214a407c87c5007e116c441882f039e113669782c186ae0a8a0e7c0f900b614a40a2c2bb1b8d03e6323880f039e00fc001848d0c22116c43d915d10fe235c441882f100621e445980c300b602642e386530ca21c343d88c830c42113422880f90d821bcc3b0814506ae0d7428a8db9058231420a2cd291a6a05142c084d90b6d114631091dd0eea393a226c5c7190604f40b482a31a5234d40a285811a9a47720e7c003091a18442e3833b0f8a00fc09e845b10f2220c4598803105e05a41518c831a5234d40a2881f06da343a0dcc2bb00b5051669a82151a2d03e607c8d0f06ba364a07cc34b068e345a055c30505c1016e323805b11de00446428d070a563574309828f0006111404c81cf1ad21ab405585351aa612340dc845b10f222cc2f88d610cba135c6ac8145103e351a055c1cf1ad2191c02d88ef0022321468380ab0c2603e400141cf8c8e016c40740f99a961c5c99385351aa502ae024833b0a6e35a41a6835f06b2351c6a78d4b029a28ba02dcd610006))) (q (q (ReplayFast.packedGroup 6 0x10d4082826b03d248f28add1ef061d0f8615d83e0a29f1a44457514b8d220c0c42388ae94831a443528847060522be3d88a408d4f1a3c3d8864d0d4e23fc48288c1115d43f60ce81d89d97439c87e84931d95058601e8160a28b0b2416381d899ff0a5c30085fb252122be4578cfea287193438e5141861e0c4a893c68f1e51445e347843aa13f17cc2fe867ea0ab2b042038ad2a06f19b433f48498dca1cfa1f0c2bd03b10be63da824385020be211cc40305a21ee43488239060208f41219284847321248dc886310d60f8411c92388007000c034443b8f72494421d416b8c32016a0b2c16b000a059281ac28f00ae409e987829c8ceb00c49b6430d8cea0c324d0c7531341345e1db8d16a0131a5492c4c938e12324a4efc67313bd3f8e21092428de713e43794bf786f21dd41be4bdd97c22f742d08a848cd319a45fb4c09981228ea790d0231e9e0bb483a48d58b6221f646a887c870f186402083869dfb3bf41778fe29dd33ba417582f11e413a4e7498f02a00b084c0b4800f01a93d867b08b429feb06340c78baa9f571edc8ef86a49e233c445a14fa78f7209e49c089069f230c9c903463f89b64b1a186c63f06193e0e309849100b2388a7b3c63d09f21a727b0d22f0d413ca678892389cf739b42498f389b7f36fc34c4e739ce6123473d4e7f9cfe3a7a791c493091e445a746c2791d193c469178e4e974b02b45d24ee99fea0bbc7824ea385e20bac7884e6b85d639aa749d01d09b6407a748d20f26cd39fe7518e991cd239fc48f8e929ccb0bbc7484e4d8c461a62724c615209138ee35786da9c631ab436d464b80ae192a4f3c3b513cd38b602b8e23806646641514d0b81460bb48a54c47877e281a572c4b3059929c65388411080a2b92538ca39080629c221ec27308792f666a78bd91375268620f83fa8aaf155c2be421d843a2682604c40508222b9a53cce65148a100c53c421d877e0872520c64d0d4d13262648a41077e27aa5ebcc0913592f0e13c827313252ec63098ad096871ee422049e58c324b1a4cec3b5077e27924aac48f1ec11e5614b82cc8ddf06041c0452f8f6e499a0efc27501a2077a169c2d3084619ac34086ef1aad0b4e297812d026204cc71883110cd61a045eb861b059a0b4c3ca8e2290b30a043dd928c85a719ac3408dbf0a021a243cd8bb31a161ed41698db505c6216493487b5088210fc1df8e4d1c9121663da88590d4a241c43a8441087e0efc726899c90b32fec5548b1d144e2d0c5e180d1077e0b4478f42d38cd61a046df85011a162ecc3448e3b05a514be718831107560f3c1e183cd05a50be693491a485a72ecc335833b0d121a043068d0b0f6a1104437887310da21c442d891711ca210448086a50baa1ed45fd8bb115522c745138b4312aa034437c841105ee216468b82d305f2311c38d82d10c5e1abc2974d0b97661a243cd8d0b1c59396672c8a770806290a350c7b90d413b6e373873e9db318bc93f4e9d8f721a84740d22f24713996208840515d93966208840515d52b461768ad09c770efc1da8e3a9adf481c6b791f89a1721c44808e651cb21eec3528d0b155d38b65d98e2d07563a046da8a7b24be48e460d4e819342290492f84111a9e26ea732c87310e22394480920d1cb3306c727c7b90d4938b621c84410f7238b2726c411080a26aa724c9931c9226725ddcbbb05a22cea724cccb133d38ee4f189eb199627b2718c3110cd61a042818dbe9c5b2abc2088b2297670a0413c8273133916363a181e10b4e16324d0ca6f07662682520c4c9176511d63d98a4108e938a612c826101824512713c67309ea133a70ec063055d386e0c082349c2b1ea48b349c788961a5c35a87ab13ad259e203841512cd25861df89c683bf16ac0ef46d18f661bdc368495b92b60ee41dd896092b7001c1df895a92f338541dd83b512f138568f380068f2b06743ca4daf864e36bc1fc443d8df20ed421e4cbb80c632ea4c0c043013925764c083bf12b926064b083b3130111f623e8076848309bc0af82409c274c64043498f88f601da10ec3b5131d077e0ef821c9993123435a4c3989b2137c7b347a18f461e843cd83a904d630e43d187a102a2332221ec7b50879382e07f80769bff0ed44f64c478f6a311a3cac0710f292f965f283bf13f92a962d5859d15492eb637b86f917590ca635b83289be718f42404deb81fe068c03b4dbf8be636fa6f1c021003a005415a914700ed2e6e4fd83bf17c529f60c7818d17351006200840d081e29f26efc3bf077627426eec3bb173d36fe2fa869c8f2b1e8c3ca87a10f1a36fa6ecc0b1015e09aa6e8c15507ca0cc267fc6f708ce33fc2a34dc78a2615126e1c0bb04d536fe8fe82b89b7310943bb40e7843e039a6dac3271d0636be12c83a48ba31ea42d485d09b3b23144394d9380ce06a26c6c29b0751361e45788729afb17fc301869c9af30ee40034d759aea28cc2028ac09aeb10342008a369adf07cc1724d698a264aaa6b2c0490309358e335867e9abb07ac20e832707f1356614b829b0745355e3ca878d0eed1a6633586808a131a642844d53948a105459248f391e6179a6a7c3bf25e92a6e1da8a9a9a9b40d4247902c843b087490645d3816e0b920f2c1e50ba62462278c0fb032e13c25d3c3bf174d13c623386fb09e1350e6a1857c9a970efc1dd89a69a8f) (ReplayFast.packedGroup 6 0xd1456083751c1a38043bb876915e109a621882688157052421880ab0586375c64c86a904563654212838506e236ea002c43108662b5416186a9085200146ca42c39a32030c9799356800b0014219843115aa02ac6eb8d1902920b0c19d8377063e3834427899722ae000401982af18a618bc1648e06858710cc2188ad50156375c68c8b4b067e0d346dd939b1c190016219843115aa02ac6eb8d19058636540a3813b000a37ec66f8dbb06e22d2c1a685311c190b0e09a843108664c04198836b1bf604f466f40059a320014218843302760cfc66f8b4b06ee383430b883323a902ae68c82eb014f4bcc6b94099876626e2034c43108660d9c19840638d2a13c2030c62f070a194c4788831109a0abc006832280bb0a4c05187c2800734d4458809918d6171c2e580ab1c0a000c71b84cf0bea239a001c09918d602ac70280030c2645540344003996a029404c8c6b0156381424e8e210072029c147913500c2000c02e8e5e80c34554008405da482029c01c9135105623ec4168801104a22cc8b480a5088a0a3c2e285bb0b9648fc1b187d30b0a4b740b486db0d8e018c030805d1bce09bc0fe87d71036093446e886310ba38541c689971b5222344e791e11c8e360428e83e308d62efa001c82d093a38842228325247e1f4c031800305863582055ccb50072029c30c9135105a22044948ee31c6d026665a8039014e02ac72f86172482126c71b9135105a220404c8e050c4a116a04cc0a7007244d4412828f0b8e172c267893509a219742fa8e47002e112423185f109560264034449b8156397c30b8cb5014a111c2968039014e0a3c2e285cb226a14e4412882d1c0a1f0c3f0923f19f2004430f85a3021e126a2d1c08509164682055c52d015514e605386190c4a18fa296c5c90b96015c02c893a815732d40558ee31c6e136c2998e04815732d43e58e370b46360405180ab1c0a14b472384490a711f2e65a8447014a02ac70285398a7248fc19245398072029c14785c50b961f4c3e5882d0fce243c06b810f00d2126e255850e8157029c30c8625258d029e14780a70936381422180410c32212c0558c6b10ce38dc4588cb50a72004405284db247e248c916805700060afc6b04867814e168c6c088d1270d02ae2e580ab1c42172498640ab8156029c433800300c601a404c884b0936381430c8a0f101a0e1c43c887b10624574157865307620b146e64a0f8b4638dc26d8cb5124f02cc8c34867896e17142e58539196a049c2874539814e187429c484b89363814245862518d62844710848d059201a2312c48b0b92172c249848f00d248c4710449b814e189424d8cb50a730bb41788d8110ce379a24dc0a70c4a4892192c53919f1029e05380ab9b020bb492440a79cbe185c2d18e37249a494401e8363014e32d405280ab1c0a498c49440ab8ce20d8c01e923f2482185c147884b0b4638dc223884d0f8602ac4938d6100c6015c50740ab87aa0f8c1928da8814f397c9288363247e49342d18e37088e490430b80b324ba499c6d49269109a029c192862709360f540558d60a4d30d8c01e86171095499e0598363007a168c71b84472482185c14783e305ce0b8432e85fd060a358424d85f11095126e2e485cb013218cc0348e210936120292ec0b324a2056c92e8da9139e14ea92ed2511cbe48fc9208363007a185c2c383d510660c92928d24d24a201a492dc61b2715486649492191c61496630b93651c61494667c8647002232d4059822b025a2cc2926cde705e249264588cb4a487186c33f48d185d6234291fc13d027648fa920c6af0d5a48fe6d489cf1c8d0ab691f85dd0bb60ab416c523fa26a31ec41285e122d20b6291cc613121e49f46c84c7b98f644d28d3d167234e2d0a918c639090107c60fa81f0a45f146c6fe49e9877e0ed44f4520d8c4219f23acc1f70eba0fe2227c44f0c4248320f8c1f10055166e0fb859a8eab1d543ac860aa44f14845f952218c2e1da41af8e30a43b185448d51c78c2a471a90dd1c30426226446b85b2a42719b43378594a41b19bc30552058076470c4498458894f129c97c52038b8616fc0568667099547fe1ad8998813b01140e8809ca303460426551e9a39637f28f3c0b50092038a8f1c0b501c5477e23788851345476e1b1931aa387170c2df91c2a3ab1abc1a68320a38f116c8e391cb8d5a16fc2e0851888df170c2e0846ea387029426251bd842616ca28dc5bf0b8204f428d51b7898a45b446951a58c46118a4a7c02f0109173e317805710f2173c4188b948a8f340c4a78546a25710cc38187a4a0fb02fc97d4ea180ea3a8283cc7010e7d3e9689582b89f033e041b1834d1f493a6e4668535045d353683c907d09223aaa62dc0cf18b533ce74d8cf31a993a8632284849d373a8474c848d1d353e067c0834f20051b1e30b92d88d871b1c36187a4a3330d8c07c519589be17aa35ec6bd0d761e928c7c75307f9090e3dd82428dff1ee412146fd8dfe1bf4305518592fe06ea26bc67109ad45c637b871c9a0f063c6834b9384ee2e4a8b7d2031685459e3db92ac899b133427e4fef877e469277fceeb069e3bfa62ecc5d1fdd458e142822e811708bc06184288113022c000808890fb45ec2dbc87d0b6d21de30a88770d5e1c428afc4811be61d2e32087a484731f6432d41758e9608e2082c17502da)) (q (ReplayFast.packedGroup 6 0x316630a845a98a7124485f4c4d82ee332434b4c35891a3cea613cebd091a3b025dfc48f0926433a5dec90524c90c6e348831b1c9d2d563de8eda95e3124c8414aef85620b32573c703074d23e601a88f895c743047a04ab78f261dda55ad10b1eb21374883444d83c21694208844c94ab3d1c26c8f48942309e45a14a0f8aaa1c2a4f6cea31df9145e8b58d9088d311a428b919a939f3de47ca834d1f3d174613d85d093570ae41664997850247424bfc5070a2225c608184fc88cf119c804494d89b643e24a4d01b20de0bb47a24945a1563cd426d90a49227097c3d2481f8082186426c8913103d250e38183a2927b45b443c8928927707ac1fa49358c3224a22f7c3510bdd24ce1478039014a49e2488d35f12211f5630c87d4924b1f948b68ea4864b0c9c1d183a10f260c922e7c5cf0bd5246630a932a91f3295404346338b02356a312c6331c391816348852e8bf317e43028680822f09fc08b45e38c4a178a479ce6f1cd639a2476c68f0a5d094612c82510461234686e84931d7d0dbe741875306de1dda456c10d22e902ae19380aa911b185490c423b84760e02433c2832529218e3108680868f0d1c1af85e2868f0d1c7c683491ef50d1e1a383612015217e279936690bb09d42d0821a90931ef4424485789be136c71941779f0205da427c66b0cda1e92425c619109d20ce1cc8cd08beb17d473046e390660ecc42546df8dbe1b8c305484f80824c92425c3ad13b920ce5aa83b913d920a605280d683ff07fc09c8168903718649a041bf831e06fc68348118b563eaa402c27f1a811f4e37b818f0d1e03cc27788ad0a890186357834300c11f2e3848c4c8f8f124c40285ea82ef05dc8174747a63a352236ac6450576460c15c46b398b625c234fc4f31d4119ee05f867b05c9193e05c84f709a118fe2ff85f70cb50cf619e882c8c6313a46f64625869a0d7c1b18fa28bc7178c1a5835d2139178e7e483451f59172613985a3968621c429cc9010f724992296c6f7228513c60c68c591a2d12761d98f108803100497740d9814a085c26e80d88937220c22e446b8d8a0ce2226c0d1129910de356813d25e10f7630b93a687b713cc24b9367002e46921e0cd3b1459046e30c891a822b045411e811a871b1ec4437869f10e10c9612c83f8864703cc91b431f848e045a18ec0570c22124c995431ba36a246218cc2e1016e370a18bc6910f6e3acc8b342d59ed64234176904085870b0c6bc8a0a85870eec1df89d2837b06f4154c27912fd0a7e309829e84d319bc26a42078caa195c30541e399ba09aa0d9c1b3161a101c57341b38826100c5de41779f0242941a58fca828f1844724413f80720a9441480d281ef17f42fa865a81571c0c1d240a78f6a063c479917080bf22a411640059a3210cc00280a700be4d8c9a28039028e337c07b8d9526720d8c0558abe81ef0524219834b01ee04fc55f41479a324d8c01c9345014e017c0028149052210c42198b771b2a03dc09f8943157e0c6c19f8dbb058e0b147038c5300ae1f1c6db413f85220c7418b82a91282409a07bc433086a2acc18b8ab4814f0b0c9b1405f8676001468c8c27029210cc21a81771b2a09a455a805f193210a4976815b1ae60f5c1ed82fd1bae0ddc1158e0d146a185c3578273053e08644128811109a1f5c09f832280bf0cec68c8039053a05dc6ca8005104a20c402f800d03c604fc09d814719be029c6fd843304d2250c21a8ab502ee36540028d19184e05241eb83dd05fe0bf416a8dd706e20ddc6dd8e0d0c2e0abc31886331bde152c56c8545118e230440e843711d9017e412884d1a3200e49a2843304d2250c21a8ab502ee365419d800502920a446138323206a1f0c22685df0bc61d1c3598c5301ee017c70682c5059236ec70392f31ae60f5c0d98dd706ee337a0d9c82722ba20ac42f83db05fe081c1e0864f03661ee48c942078f6a0efc47c8161040e2072134c1771b2a0cec0028d19184e052421a831d070a36ec1348dd706e2337c214803d268a0c64223893d1bea4c446b983cd079e0f6c1ee82ff05fa24cc4a482790f6a30d218ccd19029240d41628c5284d300141eb80a682ef0cec0028d190d5200e41348cdf06ce0dac997836f1b76375c3558e0d0c2e0a7441588fb02ee101c1da86d482ef0cec2198405080e28d436a8177077e26a2134c43308624c046fd84491a321aa401c93450676052409e903518a60b2416288c31b7609a46a78161124a084499a8e0c84d310cc21893011bf6112468c81490d5200e419d9345027a40d462980ab058a0b2400287910f3e1cfc1b686e71bae101c57140ab886610c49808dfb089234640a486a900724d1409e903518a60a744168801058a36ec1d98856800b34640a48291086210cc21a80050156337c214803d268a0b0c55b8945055209a419d829d104a1f0c09d813d1b2a4c046fd4269815610a41618cdf1a3210c4560834b266102ae0028d1902920a442188433086a02ac55b8945055209a49a28039063e2ddc5608d9506320cfc3e18dbb104a0b1c4619134863f001421880ab063e0ecc1da89ab0aea2bba18fc005029210d421880ab156e0aa413493450522346401c894506760a7441287c30322056c6dd83cd079e26ac57782790f6a4612134c431000a02ac0a48d190f321e4464c86a91b2a0e146dd82691bae) (ReplayFast.packedGroup 6 0x1b1419a43f387e60b9a64ec7550b31160e09e8213006e160c3fd816897cf45843bd8c2e83973c0480b82131ef9070e0f981ef0055038602481c3039627c45f380e1043e22aa646c0bd09a92ffe201885897f310cc0ce826a97eb0a1447745e38bc638347bf4be982fa1bac1c04be7996a27c40248dcd01c11bce3d280030de52dfe30c8ce296df0c1433d4b058c1e0d34711406d80e201b41354a9780b2124454b4aa1806e084c8bb4a97836a00c40434a8f8c2a487a319c4d90c65298e05d826a86530f0c19446bf84d622a450d400380061afa51dc0031bdd18f6001863c80cf000c033472d80061cb250dc00316fd213e001884e90cf000c4334833800620ca0f1c00303c51f3600187cc8633000c18c446b800611aa314c0030c5108e60018238820b000c08249f180063762361c0030d851af600186bc93db000c8af493180063e92495c0032255242e001917c8fb3000c3ec46c580061b12113c003044d23be001929482a7000c0a948b18006298a455c0032339227e00191fc90ef000c8e4485d800636ea422c00322a520e600188388013000c00447a580061e92135c00304d51e7676f8ed309be39d23cbc0030d862a82377c4230de21bba3c7c003043e2dfa242c0030d7e12120fec039006e3df209cc13903fa05a232fc3bf048504fe10882f1027d175635688448b97209c8ae935283c3078442e45c7806624aa2e2c38325c916ee01182e68b6f00544554011808a026c32f40038022000a2cfc4931035163e15382cc8b0745b445982708a7f00cc92c44c7898e2f7a22ac61108a914e601f816923b2115a13ac0390d8d099630b834d1c75097e1a7887684af184401f845c8433123440d420ba73a18649308ce2840309e47144145895214ea008c2010b8e051410581fb0b1e08640be890b00221684582841710b100460ad85c5160e2fec20b868f0b8a171c5f981e117f62c1c48a82730021086610581fb0b1e05140ad82010b8a171c12f8b0717e62fec50381e10d1e09bc48a8411002321cc40a821904ae004212fc20b0402171c2d0827517ea2c1468188e910ea2452105c683028a14dc10081450416060429a81710ec21e5c3c785c70b961ddc770937907fe08ac210889f14360cdc12f8d2f1a1e347429f8d2884bf097c1a68e531c22207c720425f991a36946d08d99023616042db42578c8e3a72105c1450402163c51d8a930d1e082c4ca817d12161714548828108163ca2105c2010b8a2a443db858f04f6175429c88e2828b080412b825f116208bc4f6820b15261e5c2cf878f0b1e1a3c3db81450eee0ffc49841458b8e080454781450b3e16ec36686f10dca242c54a86f711de26541328cf9253e160c4f8426584ca095c3ce83ab076229ac1f083a691df09ec1de84748417097c12b88b1045e163c2e3820113da16845fa868f041623ba4f6c25f04ae22c411788ef0b1e08042e28bfb15221a3c105c21504163ca22cfc2010b8a171c2cf8bff17e6169c548459f93da2a5c2cf8a8e91df23bc2e285cb0966141a4f6c5a10b5a2fe2485c2010b8a171c4f0489f8b8a172c5ba8b73143a2dba2c7c2010b8a171c2e58be717d21684545420184023b8c2c742018b8a172c28384d909ba08044588c9c840312ac771858f09ba0804485458f840237e426f88b1195106c600a8fea828b06c40a244e1886217143df87530c7912ee0f084bb09c2227c45388c909de1dfc2c749258b52064a374c9ed20963c541768fe88dc31ba4370860a81b3199c49280d88a2f145c6a4443786b606d421b48458c322112730c339066a0d947454e5f8d223a72724cf011e8a0d347954e4786c63e8271bcdb71c430e0c7104e29831e2082710c653263e021a70ec6911ec1022e12e825501151afe03986be9c2b22a41174e0da04a0d3c8004e07821600aa488c61706b224444cc4e058c4646a26cfc0411b3e4e72700d1bf08e537ee09e851e9beb382c0154def87860f245bf40e78162039a408c27510211fe63cd878d0e7d1d2e14790268dbf09dc04087f9115d18f631e874a8bf317e436f42078bf2081a3aac5f90ea907c62fc81f080bf17e402f48a18bf22282454c5f911511bf62fc86fc820b17e40824de78bf238a26f1c5f91bc50ca62fc83288a1317e42844dd78bf24ad26e6c5f92479370e2fc913e94c717e45314dbb8bf247326d4c5f9236536562fc9146834317e40d0402b8bf200aa305c5f90c15360677f8f0e92870a6c14b83c7128535ce109887c92270974489434787fe0d1a36ac0750da914b63d8852c9ac3136c9024d4f8502469a6a0c613266506ee0f781ba81570f1c05543dd80720f720a3c619028d34d630982c09a33107c7c84069829a01a268bc0372009086e13a821a934701044d14d0b8072342a4ebc49113ad31861df8c6093370a4c4cd4cf98f664a924c7c10b131d2a6e3da8a9a920f241c43a925e99bf30841db818d11c1337608782fb062533468c78424999317ec303867e996b17ec3038680943b1a3c498c2811e511c6e8809021069a426a37cc551090d0cae143822e83770cac1fe418d8df20634404885b122e06ec68b871b02b64aa21fcc54b1d110fd61fc83f50cf22872396c7210e5a1e92033d315024e45fc03380651261326631786130ca531ae6358ec5092243aa635c48f091a3b3a62dc27922de179a350cfa70d41))))) (q (q (q (q (ReplayFast.packedGroup 6 0x415c82c84dd1e2d47f63bf890ca3ab1ef43bb46e188661b823acc75920f90ba61f682e906713fae01d8fea9de700e401e8ef2a3a32c2c8d3c9af0cbe2c1a429c0a310a541fe31087712053213c340499b8d5e266a783c2d31d39384658489731a9e2c1a6bacd751c2240ac26e8f049c23136426d8f0a9aeb3c1c81484df2075295e0e8907e80e301c4708413f86ba04fa29fc3590a7d036617780d880cf12d4033449d84f2127202fccb500bd04161418104827304e46ba440f8816103a09cc40b14ad00de01b81389027106c40940a7877e029a364c6c9234d4736256885c913f0a9c44f4e9b89523a6a499c44712651276348849c904309e4410436f883e0dba419c433106547261ae835f1f75466e1af8349200d37761d28d591b2927fe1dc89fe875b0eb46ee517fa02e4314866821921b927ae8bf89db075a27aa8bfc3b307722d4a5ced2df075a0ee44f14b5d973a0ecc4fd4a7782aa09aa44dc02303e6226a21ecb53000e10f4530451594ee14542068b5c94ef145453b479d89ba1e7258ac00510ae10a256bcafd076a2b5a4ddcd4b1af226ea588c9b7077e2c7a570d19b22fd018e5708afd15762c440318b1497d32fa45695055944a41528dfc27b0f660ffc66f51b584862be28d9c37d083e0ce28d3c3e70665134605e84d099a7036c06e802a81df2b3400380ef134d2fd62be852b19a507ae0f681ea884f10bc5fa842691430694450519d8756090a8cdca39081a2b0a8ccc27308812fa620a8a3287a30f445f44d4584862c7a590c243136d1d7e6a28b2083d7097448981eb0ebd2bfe57f84151471103e207840d1491463e42c8b0699a33344217489f8292227a8c2c243159945fe40c8af8a2fb088c4d649a99352109a8bac2ed1d5145c678582ef1ff13c9e17882eb1e4d45be12c80c11b2942de205841314c935c69798d7094e7100c2088a72a0e742dc75c900d1f0642ea52bc4030822295a830cf37201a0bb48304f4da0e63d341769020a2d714dc214515f88663654015826b02aa0ea28abcf471ea23d2c2ea8f029ae3345464a82ed1ae1423e1bf92990671418e310939b228e1c8a7c8c3271f2140062d285a117993fae01f8eea9b33418c79c82ed201d3146218826a82870db40a14437806210da1f5c61918a10c667b6904305da423a001c0031b3209aa171c2e308660fac1f4900085c710cc17183190cf23faa8aad20b1799100620884008d8b2e7c4ff83b513c51af635e86c506fd454e364837aa28f1dbc81b47018e0206a25dbcbcb166a2f3491a8bb6973f0ecc1df8b9e9743090c5e6499d933a2e828a1c8b724b12f4e05d8bd2a27f157c38586c38d7a1b0a895c25504c60762883c0bb05cd43c630d8c56a1c7186c3404f5798de09aa38ec7b10e390ff67ab83fc981b02d427e41778d6a05dc2258c0d0d6a05dc247844a8c7718ec49850cf8c36309484f87730ede08e2073c04901cd42460da816aa11b186454c47578eae1d6c103417382e600aa841c37107a53ab67568318a0ff16dc971506f838e287a62bc84f0cfd228606d88a087d719e41f5475d8eba315a3afc84f0ebd3d267a4857ca06b1c5c7fe45f58c4217d433f502783de09ac0a883fc9d8f007476350098aa215f2802c14702ed40061358feb872e1e921f5c3eb05c53e9e00184869ea726b44f881f89ce7227c49847058ae215cc1e946e18e0a1e921e3c3c70dc21cfa1a7d01b1ffe0d3c7be49559ea639cc24989549f4b000c2414fa18e060f1c5aa4f958f7a24aa7c8c3c524a93de61cf826a9ea73d4c7ac84911ce112ee2d284ba9eaf19b43ab860a9e93153429d4f158bb215647604eff85be00aa361c6c30a75145e38b8516865f0cbc1fe875b0c151c1638387050c1516660f885989dfb156c385460385ce180c19c46778cee1e92771c6e106f91cbe3d887b317c11c8e391872f0f493b7e8079019091a404276dc70b0f493b3e338860a9d8f008c0d44ec184d6078c0d481530a753af62aa87a49d670fa42124eb187d202ec2c34ead87d209aa751c81b1ead3a763b787730f491cee394873b0f493a0e2a887a49b773d3c6dd8f469cf73ae485a848f216d39d67368f39091e3cea599cb330766272a6a6c71721d91c46388816895e3353473a8af11d5939d6246848f1d6139be342874d0c1525a606880cf12d137be0e281cd04d531ae6358def21c539ae73d8f4280c31c5c3078060816702cc1fa82e081bf02f49b340b18162037a59bcb371e9d394e427860a9c8341fc84584d92121094e12d8253046138ee3c987890e7d2a262098411151138a6384884e9c231554321839f035215ec3854a8588222a12706c28d04d537fe0258a229bf304f48cc4defa1e2124c7634dd9a17a0d8c7d74dbb892639ba42ec62325f91bf632d86fd10b9369627e850c9b43188c3404d998aa6120a432c61110c934ee1b192588d9f1b3c3294d2f871e357a0eac0570c5e4d620e3c1c703aa09aa694c35b20492cde38b8f509387270c1df8b369a3b27c40714c0f913e0ae24d9cf0d0e2e3c3a4d8c8a904d526b6094811d04d526a614281eb045d26964d489a5135a26c403189b292ef303c55f83b5000d25be4b783b512ed343e060802a8eab1d542ca43c19a7637fc1e04ba987662ea2573cae7074e18dc32d415d8c2e0572414c039105133e635692d699c73f4c1b190389953) (ReplayFast.packedGroup 6 0x35d4151882b11f611ec4be82f124dd25f67aa915688f73c9c7a64345929a0d146ba42df8ad60c4c11a868326f232d423d83d3057644e489e8d57156e0c3c1d48a15029a0b7c286898f02fe00aa18fc2430882276c4be886f10e6033c40487f7063e179a2eac9a70cbe2b3223dc313046a4de43419139227a355c55b8a9f171a47947f1909312f611ec1878a2b23de188c571447b82e205fc3418761091632d415e82bf05660c1401580c10cde1a04311850d08f614ac2ea50238562324a6ecc243183526364c680069ba340841ac91009a5337445a7cb4f1bb234a47bf4dd986aa0d4c7c64dd19bb2472480d83611ef926fe55585a5182d26864d083388bab17544df84df22fd263e04882b50346263a5f1cbe320192eb638b9022971344dc85c4aa78b56167455344f181e213c25a7c35706a20d647e449bfa01e430c8a190c88bab3c047a28f390baa3cfa4c6c3bf137d260e1df898c92db0efc4ee496792ce260c202896c9657274c5a78b2b093a2dd237dc783175a1bea5a8cfc520420d8c88040c183d20302596c4330726213a52fc9e10b3a16ac52f49d997122d444ec849d165936966d285108d931b246e88e7280ef49c403f824f04b607cc1c9807722bd351e1098d46a21f1efc942502d996a125c94f850c9b4b125c6d24c75803231d20a3d10f028e40bc307902ca2a734c41098cc2a26700e4994494588620cc21a2c35f068a251287ac03b08ba220c3f6882f01ae4cb49c79152a1d3184c2c24fa58bda3e92850ca6b132a2a4c24e8a4c9e5f3cbc26e90a0a1cf15645b650058eda1dc411c47fd8ffa021a66fc27b19bd359687484db21e91a963d886a485af0f5c16b497b96ea25ec6a78b728253359409492549a1f281c9558bee950316742d58a8082ef40140bb4b83a51e1432517d37b1b6d11ee23d8d0e8e3b1c744ee8e8d17051c7632686a3145e1c72872ca5d1d1a26321f8c39107260fc4489826aa12f10c42004853805e414c838909721ca439c02b8852a1333a2c2924e93a4c2246a687c17f02e222a4687494d9d2644cc94084db129a0d3484c529f9c0e13f2882d1050a754a469488440a5331da492c5295949e14ba948c18d10dd48861218f1117f5447694887a49c0f041c7034f59909e3d9c3d242a5916e185c15292d504c93d567aa84d91ec648847b44c139e1a082c7ac4b2f84862e3c88e8b2e8a2b090c28a4bb5979e29fc9298b34956f1e2c55b4bad8a863c4237dcbad176a1bec6094e919d223b82675cceb04d125364a68f50a523227c34e528d863a4072943c0a3021e04fa687c47b09f613cc68752859b521dda940d01d212e0d348764b5396a62cbc4ed849d171d0fc613583f11c1949fe1088f70a4fb0e345084f559e8e3d6c9108f54a21f051c30b8613221d49e676690e9092643fa937c4dd09be439288ec6911e21442e8858f7109b64472428c75110a2483c2ca81f104b6217c03b5269a48214328f8d13d075243de11a91f114291c6e87b871a822b033408a519b9de2136c7e04ff3a03e2e947f95153814a3fda882c237068d43de8cd9047068a42c2646c66f1919314662883349e473a249204d1d8c7a182a677d0211efe084c7814c41864e3e443c983f693ab001c1df89d4955b089468e467998823c8c8828491221d16ee5dd8aad19de41d2235c67907de16ec2354ddf9d92124c87b4aad977641c23afc75f08261044556448589f612125a6c03f006a3a1a1d6c3ad1699298e05b8a62969b001c1da8b4c98a7174c75649f1838a27c45984985829a18a2359c6b31309309e38b860f086d2bfe2438aff1f4d2efe2a8923c95ff00740fc48d189be2342544ca8915fd25a66298bbf184d1ace4b486b28803100482a49b793120ecc51a4959a6a225620d2c9b707662b72085c1a5021530368a9924c8d8715743618b6c93ff377c4ff800688fb02bc606410b821611f2629d0c718a63aea751cea31e1545be130916ea4cf02e41355263a4ce0ee49314bbb90b22eea268d1f31d161342623cc4717f9499e00383bf13b5498e1dd8a28a36746cc1c0525d84b601da92ace3d1ac94946249884aa49b0dec9918380a4930cdc1a343a79d420e9a8adc15106692f8e42590b497732ee45ff8be28c831a6c456810d22b50e9e64984810ece19041d34a2ba7161a641874835a35e0aac41a80cf1455490634d923f821a0c3a91ec7a50c7a1c2a91bc2ef1fe11b760a883388253047409480088daf0fb40fc45df8dba177c36b47fd8ffa0592851c059123105ce0c18172a057117c015447988f214321fdc15507f537666ec900c9c1b054419b4c5d968611043da8c1a96cf0e5c70649cf939e31741a5836320bd2ca691b901c86372d9c5b18b2916d60c6c5b25003a05644341a690a2949f1a443478a4e8bc70e441f2826a86930d241af834521490d26817834920050d1e1a385e283d707ac1165237a0e2342c7a3432f8ee21db437042f781a20bda0f7c1ef065d48b614d88a89afb08a4111826a94ef0cdc6be862882a3054453b5225a0fe1a0a82cc79f0f221cfa7fec1ed22c5317662e8ffc95c74304571905909b23cf290fc621109e1db433f44cf8ce6133a24dc7ed093548661218b6898a305540a88c51066519de3de873e8ce719cc33b4c999932184c9674d79877e35e2902c4330e06213a82cd0c11e713bce0208ef2a0af)) (q (ReplayFast.packedGroup 6 0x4114892834d215d3da68539033069a445221ec81908793d6e326838c9eab15cc091856f0abe141c793c6230d021a649a191a50cde00548a4444d950611345ed4b8f9e4e2fea21ec007087a2e3a7a9c68326864a124d0c68326f24e2c4d04f4d8c464e2a58fca47161648ec58f4da78d22204221ec64d08792c065818b0b15e62c243538b0085d309ac0a882e892af34c46d38cf512ae39523e0cd63213e1f02796c5a518293c9e60d8b1d182a2aa43da844c970f29842d28b869e3b16946038eed84e6449a553c5cd154e19a26c0cd811dda057478e4f179e2e0bb4826434986924a0276ad1091eb63b5481780a505da015c1564eb59c820bb47b984d91ed11c1620890b687173c9c2b5868307161c1418984331d69105e73284171f7a3f0c7e0881f1f452d9e9a1870b20fd0e2e34185730ad615c424f8f2700221c14286843306260aec1c5810d0d3649042108e9d1d622d9a793c6830de21a0c1e780110ad6107c24f838b0a1909b6136822f176532a6209890c928b25146544f19a0ae136426f8f18955b03940248aac9a3b213c68e4eff84420612729c6bd0e16394a5dfc66d177e213a773c8191599105e20b8cee9d6b1884286938b20fe0e549204ea3809e1d24117925d1c293a7e3ae839323453746427911c980b3a7c773834d1d692e262de85c10b86301244fc89f0571298652f8a60818344e406049839306001a1aacb891ba20d541a890469ccb399467782131d453b3e5528aa89d9b39947e24ea386963cb2732d0210696426a708d19b1f790f1e4a183c697530efc5d4478f84ba1e3a3e4d2891a5113463e484d085d302ec17441ef805207ba512c40b144938063d791ce85330a647674dd98f1644fa234c44908d106361db818c825704ac7a94da5888a38021e3c703078d1e3e127878e947710cc51d47c1a32e40dc3e08eda89c7138c1a883591ade2cda346d0d921aa437c862888d1e811a2e345868d0be136767a88d6fa0ee0bb48124d4d9a522e348494b3f8d1e2cfa23dc47b22e23d32687c9b3042e08547774ceb9f063b32608ce651d2d30261218b1c9683090c55c496192c22d02572c4b515c92eb615d8baba4820c4a3bcc0170ef12e060f482328183030456ec17f02e200aa1fdc33507f60cca514c671242926ce7d790b904263cda4bdc40d0816290a008c5730021216e5398c088f0745bc1d246fb8df641823acca43148a353c4b146fb85e248da2eacd4d21d5138e4d984e305de2eb481244e3a06a3fea18fc5a514850c1e9379156851b0bc477482eb09b23c92008c683002232d48d593430c360a34887850c851b12844568312802315ac00840978ce235bc9364011802212d424f850d012e0c7c146830726f21a0c1898435115a1a6c086800909c60b3491f83670eb20e2a271c2bb060a0dec92681091d1633aa18fc011093e143404b93790d060c7c1b38fe30715116e1218adc87170c4c15d8640863f12d4183924d059a0c4c1828548860f0f0c5c042f5a53a423a143c623221d06869b580e50a920ce204bc56b012d02fe23587a4812f025c1628097058e12a414392f30022025c1e183ab26864de43418313060e0c24167837f062a32d45c184b923de02fc83e83ed05ea03941468bb3009e09ac0c381a10e16468c29d87a70a260c7c12184410df621bc460885b0a8a0e2c5d542f58afe051c3b081fb046a203c40b80c301c6144c3d38231005a09b4245855b0676116c18f8243088221bc17a88c11a1d0bd6439886d11462104271881b05e90c7e6ec8b4304863c444378a2918221e0c4608ff50a890a1e04b8313057649a204bc381002102463df8776802315cc2b58011012e0a1c003815b176617543da809107560c7a048c011000e1ed42ea82871766025c0ad809123ca0c7e18f897a81230a1c18982b108660a349bc8683131e2adc9c586710746186c0484011812e4de4008809b03a6424c6ce8b8c9a270b7c763826880230a1c04b801107a610cc3418d570ad614342b5828d0a560c4c15d923f021a286c00b8587256e344a008d37921262e340088d9d89662e0204bc573012d344e83e8b82944719c493685d322b635ba04bca23012d2e061668a9f85620c4a511c6230d0219bc34c93430d0632d488783130a1a04346d241598f7e205a04bc56b02b20a1c07280970ba9229679c881b1e01025e5d980070916229493182c312b6260c06785ab1d45024665a82cd0122025c189921502a23bfc706498fa4d20c4a0acc2871a5205641e948ef8b0e45020acc56b1a520d1c1c884330d060a340ac86710a7645843a983ed233e09aa0acc34726f214ec8b081590ab6426216fcc8d24ce09a2143c2df050e01248f18683009215ac07180af1aae2e0a143c573050d210e1e490fc850f15ac16f936b050e188c702804b0d3240b2143c2df050e0d1c18986831fc6135c9b593790a76355c2ad852524d607b43378231125a09b415891e511490a1e16f936b26f21a0c19a8337086615243a992832716288c50c8309060e1834311861b005a025c16683ab07220e4c47787a504da0a1c3d38843114b001c29d85130ab6090c4ed8b8118ba36749554843859e030c0fd8761091614ec2ad8c2f17ce15fc25c845b1a26102c4218c5c88b7384445284e309ca116c43f88d7048616d2452d38111490b7e11a817905bd17562ea800692fb) (ReplayFast.packedGroup 6 0xea24e3c05f084a178c3e5857c913736847148f26884f1a0c3b78cb50266048c15d812d0622042402f842707a6226c2808a7c9137017c1e986830ede1dcc89485070d62013c44d89c71d45226e341877300be141c9bc876f0756226c4e3cf5909f2223244dc05f17663144087889b24ea3ab4763853d138e2cba44dc42518a23344813889b04b237d2358c55d1e4d109e341934326f204241e78f070e16156c3418f0705a61dcc02f85071e920a1e9bc8da10cde2efc4b8410987560a2c2828503084e32d4341937926861efc0ac83111b7e042409682bb02461ac41e583f1068e1f2c04b831b0d42120414381768d63017c4fd4109884e1a0c14583c306fe048c0a881090121109e281850505160eac02f810f07fe1a0c3b9876f084e0c4409691290576048c53a8dbf0e763a741e986f507261c241c186b105c61c7435a844b0d2e1eac4e7844500b202143ed87dd1062209c6db8d8105da01747f2813b1eed1c7602f80070e3a2742213c5050a061a0c3b783ff07560c4453a82bb024629dc2138a7d9b7e1cea213c28b0756017c1e986a1084e1ac43d54a7795f6445c57a4a758d064d0c9bc83c3079e3c1c2ac870a940b0eac1e1818c82eb090c5c787b902ea19342268ba09353216452149a5935210ba434c7b91041125632688af10d212523b3c55919451ac621387cb09021d9c3588fa488b71f2c0d3816f04d5063602f845b164209e46a287b519be06344378c5c80c7017c03189a51d1a09e43da929115b1274602f89d116d62d9413c9126884f0e4419687bf084d0cb61c8815114ee0cb47ab46a180be001c5598ac3159e269c32686910d4127f602f819316a527ee2b683d283cb21640f249c593ea281491a89c483cb2ae45878b17063e0794575417584862d1460b8175178927e62828d8e93c7175c75e49bf954e26fa4d5cecf154a3cb2202c4050822100c53a49778b560c7a4a5c05f093e141c085857c9023017c4fe881113f5237e2d58f1c911b1cec804419794fa27e40cb89e290cf4cac02c805720b5210e3b98682906f017c4dc8b1d174e2c8a3e0cb7d0ca51c161ac820a8333066452c8b651dda2daa2e4ca3915f6172457a463d8c7a121a358c5ff18de4aba301d10b18722ad2207c4f5017a103c48946019ad64592271c4e302f5164e87790ff19d64082271d2070271066e705819a851341841448b3689a721645f044c7817a134a23fc2a70292213c1f6440f8b261352202ca3d080a2ba21f6c7730ede3a74185911c86631edc10d4289a0c23c8438b8d6e847732d46d491d483e32164541417782ee31aa0f0d2791b763b2c0f08ec91da2223476241e19d96214c2498ddf111a440a0e4c96915ae46d20cec0bb02a20fb4301417795e20bbc4aa416f81760fb49d58e0c80bf04c4096805e81ff2edc579405f80be03fc0bc82890e92451202fc0ff02f20a2442180ff02f20a2402f874903b1017e1e681c9075615d42b7857301fe05e47aa804f0512157c087812310ce067402f83ff16f6385419886010c1205bc24391dd02ed06760e48123079a0aec2b785731c16141c27c847f01fe05e47aa8235011615d407f81791eaa109c6ec8e9c833736348af417b881e05ea0ccca7123f22a220b7c8191295055e75591e11da5020e01a845d2382020a07fc12d02ae32d40b7826101fa03fc6e18121241105ee3828be882df04c40bd815702fa44ac14488370aea15bc2af816f0702188437887c082f70a240cc8bf902ae0a2487e819d0ae605bc7aa817b0c360afc573417b8a6e05ec0ad85750ade15cc2af8cb5059a3a2415a8dc303e207cc05d813918d607848308bb910b2138c5b441998aea15bc2b9855f02de055c7aa81990a6e0c44341934326f230945c68d4d059a025c9038e89027231ac1d692188333055c904819b0aea15cc1889343184a26aa0b7c13102ae3d54144831102de05f42b98837241244ac2ba819919fe433c11d866f0d064de40a791b28477013c1668de711be1ac411d416f898e055c1448311084a10c465a897702f605bc6eb8dee92ef10bc3b984250ea610c487e85730aea39cc86782cc92af0d6c6ed472f987a13f2263c56f0262131a216c5950ede10b2263c5750ae609748678157240215d42b9855f02de05ec0be815b04ba09641ff8f55051233fc1668eb3084a3a240fb81f300560ad439782df10a20eb457184c690a333cc57882ed12a91f464b48cf306b219e2397c1e112ee25a20abc13103a6055a263d15514fe40045e5431d91e60c747a3443d9d520c748384417976e131c540872f0899078651c8afd15f22bdc39781e0854b0d3415243e19d120c3c9208df2879318543e84157996a0f340ab85290ae60a242b782c7039215d42af8f55009e0eac0d5810f07920f847fa843d0c4217d49bc934327162d9c3b68851089e0fec00288c308522c544ab90f51742105c4f0443d884a10c421e4ff584ba17d49bc8b66882f102c93c84171b73090c548443d8bda141a0abc1c9051215cc2b781570d06141c2f6879108621e646dc41579eaa14ec1e485750ade15cc2af83ab02ae4de429285910ef610948829219027210f27b4c7930f12487a5c3ccf312aa0bc46354a5fa1ba3ee41098f429337266c7fa431f962e0c7c58349e194be2e1c4f046d781761b5a4cdcc051ed218b464f90071ff2411c4cd903a9feb))) (q (q (ReplayFast.packedGroup 6 0x214c6dd40b78bae14d40e983710ce21a0c3bb8753220e0b9c00e80b707863c520f7ce791ee212447af40ff8482018c1e7828103de04b4100831107960eac2b886830f7a205c9a19379171a0a1451182270ada0b8c3418fe30f7a205c1428233191a0d1407f828b081616ea145cb070dfe3022113c6230475080603183cf0482017c2db877903de0f2c3419379171a15741888123026649d400481e3240e0e320f7c0630aba0eac120815b00c60f3c14083ff00be080434183cb03de0a141888221024609ac0c3856d0ede108411385350ae20a2c936807310a20eac39d84d30d1210ea145c28b23090b8e02f89fd16562d4c2ce89d88517017c590886918110a0632b87270e7240a20f7c063079e090402f85b70ef208041ff83cb07561a0c9bc9343084a1dbc3b98b8d0aba07bc1888123026649d40f1856d03b62ecc39485710e762cbc7ac868924420e3c428819703e20344403881083df017c6d0804d0c4619c40f78184840308ac094419b90d22f3a0afc7b90401055e7ad8a108217017c597828104f2276a060c1a70af9018e1638062812f32d456e406380c64de4341812d00be0f4c0858097050a0aec55b91f0812f0904031813300be0f4c0918a3b009a051c01682bb0ef20c4493a810b012e4de4341812d02b60eac0878d57156e057c1c883f11c1a1e9c1ea8e8b05be055c374847b018235d4301828d24de0c72060c47b13c2051c0cd848b081603020cdc47b13c2043c28382e909d2117443c916d0336090c4bd419b8dd20cb4790831d05da3fca0abc10f02ea35d43019135104a45a40cd848b1096415c3b1815683372b84604864d1a89057e08783a9240e061c0af86e902723c8421e831d05da4a3474b415f8a2a057a085c06300be0f4c04b82410d06048c18881330216088413581a7072e3a746df81998a0215f2085c24100c6025c02f83d302660c4409182bb07fe0eac0878779084a2ecc51d92750bc61d74016804d0f96051c2be849f165e122c28080c106ce26ac46f8a4f0875030602f8bb30215025e120806326864de4341812d00be0a2c28185050f7e0c446df82bb024632d41e9800907e21f2c2408deb0336056404b8ee10182481c0ac805f07a61f2c18885050a060eac3bc81f90a6a0b8c0bb813903320d145da42e38d420d14580419b8576018c02f83d30a0a4d0c096850326f20a2c1888dbf0d061efc09183f10f9612046f58cb504820eac08783ff05c63a7437a83970a6a09ac35f81470a56088406f802d084a10b41ea819b0e3a21445da830706cf30144339002860f35d478c8bc3060e0d349c18e411d6a3b545ea8a8717be0bb417e84ba860f3cbc26f84d91e61066e0a3810f0d4229dc580899b19e6255430184df0f3a327c349417580be47420afc05f106e3b9c4348b20821720640af406384820604120837100c61a0c1b3812d0622025c15d9207060e0eac29a81470d061d8419d810f0a56042c24585011d2205d46ba88b712f905d6539819a821714ac23d805f196a141c2be810b02e6483c0ba84171e4205dc42d84f30c050c1e1b88cb503061a0c3b0934306ce0cec08785030a0a0564048910f06223b848d287530a56156430680970576120423d885114e20c1c0cd406384820dc450283c30756140c28283110b921564031424794f210144768e5884830b1c03b41bd8c3e118a0c5c6911e51057e02f810f1522281c5fd8953167610e40af87b90d2221bc439886b037a208440488152372091c0c5818904820c04042805d0fb50e3e4d48c0924a62d021c6c1f90ea24752196d04b087a41d217ac64d159d07ce0f9901c850f104454141f3a0a638b4762419b9652066c3748b1b1d2d06a684f862319924e541fe419b83360e1c78b8d0b1c5a3aaa0cdc3871e2e38b47384151963e017c8d3407380e606a2084c4d9041501de084815100ee0a1c17a83cb071e0e441c98123025a04cc135804f196a4de470681f322be252c0cd42f5850e0544091813326f23142143c32d068e054408483ab00be0c44096823517662cba03bc151065a32d408483ab08a6188c6d08e4d26f24e2c336866f050e0fec1e5838f165a0e4418887a7024604b409982351c1a1dec174849708be01da174c50712e2119402f8bb3165e0ba423d842708163c82174cae1168230246a2869109290a1e0a8832d0212017c14383cb05761f2c254857c850f4d0c341862300be08ec1e94151865a1a0c0918133025a0c4415d828702120f0c1bf815126f20ce417a805f071a49d4174855b1d8d0e3602783cf196a47cc12c81f30056252c70542f587860dfc0a8804f05a6017c28382f524ea19ec17489710aa63b1a17ac50707864de419c82d3079e32d48f98e61191a07cc4b8894b00550a1e34182d3065a0dfc1e18cb50212188c9bc938b0576048c188812d02660bd40a883391342398412c81f3050e125c705902a850f141c311938b079e0f0c14387a700be2ecc1e783c30756281423d84271e4211344d589bf071a2d0a226c05f08224282213c427135626fc32682430899109e5d082430cd219345c7432d8266048c15d812d062204243419379196a1dcc3b7842707860f2c3a485011b7e0cb474e82e30f960e5c13584a90f4210940f681e716d91e863e590271d3e2db23a4c6830ede1dcc9bc805f0a0e226c4e391630e923a8c63787a1111a) (ReplayFast.packedGroup 6 0x19bc89d822f04623a6c4ef80b5236210849c8876f0b0e140c27b81b1011609ac3d2856f01b23c5204bc3851b35019e03385370a56203c6418a03012e47bc11085350ade15642ec8ee11c4e193c28192f704d200743378ec11d3a0b7c06cc39f125a0c4a04bc5d9191a08ca037c23303d2025a033c18100ce074c037856d07a610cc098853700c501be2b6806f0302019c1c580d90a6e090206cc38b25ee074c1e983970626320474e40a7833627da037d3430ada0ff429b817102fe14ac2ac85d90ad6060403381d3014e01bc29a92f7196a0eac2e6876103f64de42858a151c0e1afc135801d0442161c6ab84fd08ca359c03a80d9068a35d43018007116e041407340d981b22bcc4d7897316062c2c13b8081037d03660a3820108f603642dc834911ae00d49c940d981b22d8a082c147068a03644be40e785ea2b0a053c22b155a14dc3cc809080df10c45568a0280cf019c0e8856d07fa071402f8cb50626041415982cc80cf15ac2b683fd030214d43df8537014e01bc115827b0eee2adc3cc8753130a019c84981dd201a42d475c859f2175029e0c0856d0a6e4d0c1fe853502b617643df83ff04f61ddc55b87990ea6261489680f10ab205fc053815f01ce3e9c0ee840508062d620eed1e5074a04b4120415f97022b8c6ee91e481e3001c4e98b7501e22d8a037c18126f2280c50a93430ada0ff42ec806f0866460c0af8c3d1d120e82077c9bb15c603ba0afc53702fe14d40ad815f13fe0b0c30181dd000e19344b641dd929a1f4411088ab2609057e5718405179e2d8c5e4815f13ed01be501856d07fa060429a815b0ab247949a181dd080a121c2408e89003a01bc28184f911dd10164b482bd02620e4428543fd89660fee9a18c2483bb2e7457181dc81df2c2c58189af01de2b121f8ccb5114244f213dc79b0f4641fc6ab41dd96c62f3c0cb886913ed03d601c930b05c503be0c787b51041029e2b585590ada15bc5618ac9000e269c17a80a68027269c13d87b30b9a1c344a0893f0a7a1bdc0c78acf1a963084077854708ea26f436892b911ba18b430786ad09220164018813d114e232407a87db0ff6242404291771c6216b41f88ded1b4a223c4458013117207746fd84c324890fc628985bd127e1a3c5c292c909722b042cd8acb098212fc23440f5827a00c4316888511661a2c2f88ded1bf612fc07a84ee87b30bb483643d59aea2b8c1ac8eb4879727841e3c40d0816021a1e2c9bf0cd10ea609880fe87231904189438f846e4adc5c54367859a03fc189432d8946144208bc92b0e01026e32686a2810f021c4c4856f1486291408b8a47010e262402f896304fe340c471890111ba17343ac89a907760ed41ff8a33146a0cb43518a37076a28d41d591b90f6e16f4043898900be258c323864d0e2628e404d8aef14621a448e983d911d50cb60438989078a475c19282b11461045e1b38087810e0cb45194087822e290c0438a490f5a30644748875252d0cb608b8a43010e29243d68a45183223a443a8a110756045c521808714921eb460c88e910ea06ac49c89a9065a26dc1ff8407148e1c0c51b838d864a36bc3ad82b70f120dfe3ab83c6810f045c521808704850dd6357813b0e21021e0d5808712720efc4db83b9148e3e54519874d0e9e081c7d0432d822e3fbc521431d831e2e4a18bc2790dee0efc9c141178ad628e408b856d148d045e08b8e8d147d045e08b8563148d045e5228117147213fc51e868f0659045e52280f18c9a0efc93e4087948a045c523831714721a24457890511ca0dd44b180f11312021c3538a3f0aca459c52140f186ea258c08b8a470d120c5c51c88af120a1fdc04082770dbe4624078831c86eb045c523831714721934344805f131209e41df8f60822f045c2b68a42822f173408b83678aea262218bc375062e15e4521431786ce0c5a1baca45062e262408b8689065b14144b18277077e3c4218bca470af6291c4c48577022f0cb45214087947a1a6c51880f113120c5c5218087022e1a1c4718804862f1a6c5188a450d121e6c27f8565147228fc457864d229623fc15389170a5a0eac9278a9b1469021e4c48a3d0d3628c40788a450d121e6c13f8ccb1472159c51f8805062e238446e88e30c9223048dc868723ee04641538057005e021c46d87db146a2214239925686cf15cc32f8988865b291413d86890a5d0c76518869b147907ce337886283c30cec0f08e97204a3fa48a880571231078640d90ed0c2e07ca06cc47b0d061d840f080d9051a35d2004c0091dfe078a18ccef31fd5026602f809915bd0c1e64784df1b910ba630d86fc85c700e489a428b8066384a039c55300e502de97b80b68503193453d419d836218842858683268641fc34c86f909f902de1c5819d016e18842878bad0de24e520cec0b706ea0dcc65a873507861bc42eb86211ac6427c2ac8e52817f00c43fe40b7871614441c5831319020e2c1e783c3016e142c18985d9175a0434341937926863ac474e8a0f04d502de1c580b70bae0f3c1e186bd06fe142c5d693430bae17643389215033a02fc235826b13c61c2a130cee5032a39e2120c2610a161a0c9a18d570e5d089e02691a4816f0e2c28880b7175a0e2c28540d98402036423d420191e63044178917481b30804249820b006a0c6481e8c131e4203647fd42019dd2)) (q (ReplayFast.packedGroup 6 0x421a094c057021e0214245848f0926420484486390c3a4d2a070ceaf03ae0734070803300ae043c04287dd104e1f6c418805f273a0cec1638311211204a42e28db6839b122c0e690890c3a1ccc32d86392102123c07041d79af603fa0e6c49301c107060988eae8363419c08781a9105a1f8482786751f36220429a907b025a3c9490e90868353185c01993328113248404441298c5e184c01980570ca623d418987e1021e0212070c53320f502ce0188d3a815f36449a98ded1a921f4c9734065893e3a82015c065105a1fac3f088250056414480580af01c2188c8e6938b1d6e417c01980570166043c09680851e6a122c051822701a608c47d640b3a39a3adc311938b20be45b40b88f350166142c11384e91f5a04a485483db21562e9426e90b0825300ac8288057201600cc222805d027a09ea059c0e1201636cc24b84ab215242cc09480b282e34e5c341804b119a38149b58e4d02e240b2057c02b035202bc79a41a9a14a019441688812016186448d90b080cb0194859900b03623cd401c81c1271e0a7485284ab044e3eb41ab81a883830194859900b03623cd430d82ed2716417a0d8c02b015d06a61639094815f04b49cb868302da019c4c740658056402c323806501c242949ce833b03523cd40e080af1d6e0b3409681b121621364855921702da2eb2057c12d058a010c19d900b1b6242548498d3516f23eb441d846d015e242a0e0c12d2016122c246849321523adc035898103d2075c0e041a980ca0384852900b0352123424990a91d6e01ac16281e9038334d484a41a980ca0384852900b2162137c0d4939d0676010401590510c5e184c22c887910f620c48ae91ed03623adc16290951a6a0ec47d682af00a24b8a0d8d00b0082184c22c887b22ba220c3f18879106200ac828862f00ae173c6db8e21212906a601590512016043c0988eb709260faa070d00b01c23cd41768f4d20bd0386805812d009632d46ff81b101ca417c45482eb213a08a474d4065a016184c6d8938f121e0a7c9ba82e30382429475b833b005a3cd47d68127095a0384032930482db135c0728fe30d0502d602c848f129d00ae01582bf216500ae015830520be0bec8058db30c260af475b82bb212a02d479a829305da0b8c412882722d2457441182d9215617843328661051606a205ac02b06220aec84a82bd1d6e0c1482f900b02da3eb405a82eb0456427205ac02b060a0af475b82bb212a0c440b68fad05620acc82f82fb052e402c6d8890f045620941bd909322d2208c66390ab134e02d46e681cc82db402c0da835702da07ec07241cd839a0d120d4c65303521942145c493092242941ed90a883531ec438991788253243c412888500660a3c02c8c9f247202c46f68d49022604443d886f7031e2ef4462824d01421512059c613121e12442e540b18c26124402c828a80570b7c0158fad057e42cc80582bb06924252015c0b300563cd4149900b00720afc859861302520bc417680b1213a417c1f4867b271242ac98b82f50ef207ec7f190b109ba03543f68883125206a485242f580be0c4a094c2bd1d6e4c5c80582bf2166327c17a40b385be0cec15f90b320160c4c0878f8305e902c680582ed24da417a015c3e100560aec1bd402b805636c41f080b3068e42740948fad016208548584347867604a41a340b387c202cc15d9092816707ec15f90b3201600ac15e8eb707c24274058821f01660fd482f82eb057642541bd83fd1abe2afc8549239076e269a1fec9bb20aa0806381867681630af475b82bf21663eb40b681b505764252015c3e1057e42cc0d5802b1f5a0d1c05881fb05be05b68058201263502c602f80e48057017c6d88049005602c41fe8b30805705b402482971b620a0c10f806d00560ff60578dee82db017c0b68e3c87c308ac15d9095057a3adc15f90b320163eb41a4cd35105a1f8454b82f585ea42a21a2c05f13e10bd632280750daa127c24342df857a3ada115c22b272d0a4e05280a321562dbc82f427b8a4e42b2120c21302c908c610990b0840345640b240658b6e019400a878f044a22aa0f4cfad03cf04c497141dd817a41ba0e9c229090a35f20e2d0c71d7642fc8078ded037f009c487419d970614420cdc98d07760ee44e5415f80560ad419c411f80ae0a2a06cc3e11159022e9bc90e680cf057c07387bf00ce14142b0857707164de49a1831315ca0ac4385847e80cf019c0b8815f0eea039c06c926b26f2142c04585d921ce14ec5bd811f02a505c60af87750ede108c21080e700ce17643df8e9b095239348e686230ece096412e862b1226142c9bc93430ab215b42b788390e1605c41d589ff07420c443d582a7000e27544c6896d030303ec8a5417181ce12a4285831101ce12a428585d91d3647340af8223021e1efc726876f12261bd46d0865d234a00b4311825d268620e42b68559084610843158eb10ece1dd41ff806700ee05c438e89490d2e112c4e787ab0d6a183c149844500b218b404287db0fc617c447b86ce82e31a843d58a7682bf019c11a812d2642039e03385d901ce08c40f3825d04b613fc11a88cd0a0603649359379033a439a073c4ff0a06036403387bf08421dbc073825d1d620c4c082c8ad24821a6c7418e8881cf13fc28185d9045e3a6c26b808b062622b437985511e45036603385d90f7e) (ReplayFast.packedGroup 6 0x2f4c13581a7028e15f41848f9482531a0c080805f25e60a14338830d17a610841358587025215541848e9c861b0a14338812d25350bd633892f318a50bbe3df85611db50b7e6b8937d05de342216cc66b0d390abe1ec9018853b136412b429994d2264c058c3b318b5010e021812523c5029e1e1837c80e336a441c406589e626d202acf8d016204b477d80651f9604c4747829d1fc2124c038829900be043c8468af3070e015417880a68533019414c429d80e23404145c61b196a4d0c34c80e10f9a196a038c4b301624de43418501025a3bec0988e8f0266048c0878f8d1a023f8414e828b05da0bc47cf8fc91d624e241868e9d04d6008c038428b9fc2327c24f8fd081633e340328fcb05b23a3c15780b11df61a0c1949379091612cc1898fe1052a0ac4182849f03423f440158059067e0a2c6cf40b185b23a3c7c680651f96186402080b10c364e2c16f8f9f226a2094442916d096601947e5850b057e13a417a8f931fa2123c3b540b19fc201947e582d91d1e124c0738f8d053a0abc18983051f3e127c1768fd101620efc91c40e78d06142c28880e70d650abe16c8e8f1f760b1c1578fe085b312d41948efb05b23f4419684b5268615646b34329a72e1a0c18fc0670a210b660328fcb05923f842468f8d1fbe137c4068879110621ec418882f22ba0b147dd87e905923f840328fcb1aaa0ec431282d885eb01947e584e909e63f6426d8ba480cb019425582f500be15bc28842f585ea01943e28efb0c3e118c00b82c71f761444283831f0bfa18d431c897109aa3ff432a8d43043a26740688bd8863f019417a861f0a22048c28386b10cb50bd6032861f0ada4d0c32d429f8ada0fea032c065239a3a3a032cfe102e23bec7c6829d05ea243c412916d053e12447e8806507b63d347ef84e91fb23e7c26e8ba4853f0a7c7028fd8853f0bd40b8829f09522bca17acf8d0c4605c477d82df85da0b7a14fc29f1df50b7e9c58f9e855f0abc7dd4171825a05c2157c2bb055d0b6615e8f92855f0a747c6429f89ba3f7a14ecf930c260a74019862f00ae31ec17d864700f234041b3429d9f260a7414f8efb05da3e7c3388da11f96124c41a8cdd07d50a7e323807905290a763238079052a3bec1768f9f1e9a0a667ef84df1f950a56341812d272e019c288838b05990a4e279921685173f2c3088fdf006a01e42458d010c5a01641458fbb052a3bec14991ad08e50a5626f87c7077a0e1c7c6429380b200d4149808501e613a47dd81b70c5a030c90b8fd909b213ac3e388650e32462a149c0590c5a18443ed87e3110a220c2399195124613a477d84d9242e3f62145c0ff07150a2613091210922444213dc6c5075a05f4378837d070214ec20f9300848f2d8c1dc89f684631b9436140e9810e0c7c4bb80e883eb1cdc32a928502a107a614a933683cb12cc285418580be4bda01fc03f02d2476422e41758c4240120a8c61b213e054432d416f8eda113c3108299020902c674780b11fa1057e512815f15a6100c5b0415f8ec2104c82a4155860a0b320a8c7370e4a43c20a5c84b1d2a4044851901a81fb052c77f40ef81fa09ec07740fd81fa04c49bb80fe81fb4de42598cb502620e04166814d030603f43a881510a56165a0a8c1f703ea057a07ec14d025a386c25985710262122c16680fd0dae15ac28081850ab6122429a815081fb12cc09880fd05990546770805f17660cec55b8761021e05546da824722ae41cc2c9926f062208c40a8415580be2ecc19d810f02aa0f140ba818d20e6090c0f4415588f62f6434640ef896615c49bb9379025a0a24127825b02aa383487b816f0ef603bc0c2c55b185d03be098855b028a03fc282805f0916056c0c2845f05160f144f083cb03ca08ac07783d505850a2e1aa847b00250a269bc812d00be156c9618be7095214ec3bc8a1523e60c4493a427b8cde14042638ee11d2213442918b9082eb132410e85a113d103f6098814726ee03fc9a1812d2586156c2598571156e017c07e91f323f24e2c61786230a760c449c4801d0ef236d415c40fd826203fc9bc92c30ad60c4493680fd078a017c5d98501048e0a240ba40fd81fe32d402f835508f6004c1bd8381249a060c194839901fa04cc1354231878a311c1df89c4828f1404091813326f24d0c0a38131096615c42ad82cd0ee60a9c23f81491ef21c2a0a3c571096604b4098805f021e122c07f8433029212a41e98147000a0cec1b8836510362c6c73f41e58baa42d20bac05f176605d412381e4845741845f142298c2a1b6a0f4c411153a168c55441d784062d7a0e6c0391931004e0038acd00262b220e0c8a9038610920b0c5f5169d04a67638a6281c319b4737407b801a01ec0b040759fee01d407082bb209d01d603a81e9211101d683381291f3601d483d80e1209e043c15e8eaf038214cc84541c18e2e184c1ab8f83011210dc840848b07f24212094c0750a6a41ea03ac075210204a424781c08253070403a908100b204b47928619021e04a454c4075893e0734070904f0c8a01d44fc8619021e075c5e78bcd0f6e04c47578a9900a60c445208b3483d3038415f904e83af04b40948f24839b0704070904f09260afc84441b186ae4242044cd35036a0222094c4df210d038609882a71d5e00cc07081b1211614cc83d81290fc6220c0968f250236)))) (q (q (q (ReplayFast.packedGroup 6 0x34dc05182e3055a209441682fd00ba1fac331810f027e192c069826f0312075a0c8d2f30132025c03e80690292015c00280351186110c3d18267092649446118d151a12028c331810f010a0aac04181d50fb61f7c17e82ff106201743f386a51b6e0644069890504e6080c126409980fa01a40a48057000a1aa48b5937d1a0a32dc65e8c8b09264d6c5824069a5e602640348c4902d704c497b406980fa4bcc04c816b000a05242188433058a4d3c6278c37183e30fc1759375104a45a40d88d0500d230ac62180a307ae0b5c56a82db05fe0e243328aed0f7245e20d8cc37189e4bcc61f807d118610a4618928725ed05ae63682c51b9d026603e88c3000a02646f48d831a6e0bac0209135104a20b4426888102d61aa408d8e5482d70d446c183ab029236ac215838507ae17a41904099a6b60262084c4b518e9026603e83ab02920a9c21887a30f220954219879f0132030c04b81b102d60424386905925a21b0437383390032007c8b981eb059a06dc0a48d15039a122c98241b7886204c44b34109886604244ae416b80fa026406183ab000a095412e84330356017c0f481d1045a25bc981843108664164968833b0dce259c68a8cd902d637820d8c07d0132025c1d58433036206dc0f481d106f215d44bc41e980fa163c0a441b7886625620d8c3ab02920a9c08fc1310599042602f843317b102661d5843322d64164354837b23ca017c4bc40978186042416f408380ae00d4308862f09261f0203ec09701060b1c688809900fa3414259863f1a2a0524131843104aa09742198435046634c410b821d00be45149978d0d070a29a45368a6712ca292c53783d723a6211c8a74097810601f468a8d0504aa097404b873104664ddc84b4097858e01f4398809681334df4041c07d1a0a05242188433010645ac65e8c950d52322c1a682c7191e0dec1c28b4b08062afa041c2c70106001403e82c9189e312417885ef105a220430c891b18cd020e1638d0500fa042404c8d05000a1cc430c8041226a209441884b3184a18fc31c811f091e37040419303265e385c0d88ce4823f052430c843313ca047c5cf830682130bc46b84099800a01f421984310f924e7441688810c32341412a825d123608cc04b843126ee10046f24097a67e4ddc8cb40838292189c31c8097172901f616382c9000a3414084807d0c32010489a882522d20ffc323814904c6095421984350c360bd497b810f2352020c6158c87191e32943258099104606dc72f4083821e18640209135105a1fac42b8ad1105201d203ec2c9010600146828c7d03d204249ad807c86df10c4219836b16ed07a626f8d3080fb4bcc01d8d0900fa4cb430a849a80fb00ec0a48431186e342469e805701464cb403e87e51a1a07a42958d2a8213020c682800504c6095421a82c925ee043c0848c7d186e186c17a91a91a1234c46928d7506de34f43ba837725d50dbe333814900ae185490e8a9910f2122c247916d1a3e3a945d28d2b09d2152c91841098592341497b810f058e00141318255086a186c17a91a906de45ac65e8c8f196232941ac810886df05241768857187e35b41f5848b091e35dc31c8c250e621c146c44083800a05241318255086a0b1c1648429075a18641b782ed25ee043c30d82f52352333461f8d6d162a015c0da8082875b05241648c3700ae0b1c6888cc3268e10a46829355000a110c1318255086a0bd497b8d09021e01743ed867486df10a4002826304aa10d430c82e3105a1fac30d82f525ee043c8d48b1515a220a46bd436786760d8c1a68eef171a3caa1b2c7b923310d861b58c6e86ab1c5c6c8434986c21da453240ad888e02b45ab43478bd6220c3f188791062124c3178057235e36dc22a92bd09e202121a2c345042a084c7a74345a4fe43fa19ac13d0c010cbe10a82111ee50c669378d64861b0f2462c421b8f6e16ac10d42e58c463814293875481b7036c10f8d95135907a622481e882db01cc0b640d9821a036214cc4990ecd019625180648517114c18c4107820e1332143cd590f0509ee310832e80ff01cc03f92070cfd07863ba8fc4833312cc612418d8ab230ba039c31100e504a62128d5680e701cc34140bba25e182c15b8334811725c42834073826219c404580730252438c9368a170ea6475433882e5003a4bcc05d40738116285c33882e5003a4bcc03984b326860ae4031c0630599040668789b31e8208447db40bb8ea61dcc60782cc80e704cc3388da100be06642be8101142e49b45d9808b05ca02ec33d92330046005c2e992f30ec24a0c135818700e6153c031853b02b6286c20f836f0f4e09ec323863b031a0f04264922b0d45063619d805f021e063434681e11cf62fb41788e7483c30cec5ee81e1114a085c14c427b85a625c419d805f17661d84087827b20e606344b4868d050e2a144528217252909ee13d8b8717b106660458a1724da1d4c33882e5003a4bcc3df8505181e0a2c1b3408b8ce20b9405d867b2466008c9368101142e017c6918779033236840454199942e496c33882e50176017c094820103322adc38481470af9066650b926d0ce20b9405d812924b6080416685d3033204cc419419980be47e48c18773033211fa094ca1725e603fa080c2850d06040494191f524d90406094810100be1a0c9798067050a285c338830d0ede) (ReplayFast.packedGroup 6 0x9ee0028d1c84e70014689426f800a2bfa136c005247909ae0028e0c84cf00147b44263800a19ca12ec005099d09560029224849b001474e4003800a000a120c00522f904ae002812a8473001476041c7800a071a117c005219d08b60028e72841f0014391420b800a1cea036c00500d9081600289ac83eb00143cb41eb800a1cb20f4c005109d078e00281e283c300143e641d7800a18a20eac0050471073600289ec8373001449841b7800a17b20d8c0050fb1054e0028152835f001445841ab800a22aa0cbc00510ed064600288448313001441c4185800a1e920b7c00504d502c60cb8bcf173202c44fb416ba3aa00420b0c00715862b3c56386a7159105261ac805481ff00141d440d3800a0a0c4d840bb80e60392056c0050c361cac38f8655109e17e462b4099a32237b200ec0bb003a3a1c0568099003a3a1c42e8fbd1de2137c7e240bb803a12d47434099800a00747438f7f01763bc401c80991f8e32d406980ff10ba3ef409885110a164de49a1868301ce1efc3b0848d06263efc0b784a700aa34a492c8fc281ff00747438f7f01a63ebc05d8ef1091603fc1768f991e9a3ef41c38a17169d03fe24589e509623ef2069c01d058a3a1a05dc01d1d0e02b6092868301ca0ca44938067057a152425183910a19007600e8ef102e200747788079013202b415d8294815b3ebc7de80991f8e124c00e8ef100f204b434193791efe0a5454f8a1903423e8c19f881a803b3dfc04c8fc7003a188c8d48f4d1f823e641768069104a45a441182fb1f8a137498b8bb0803b02647e38fbd0926184c03c8cb51f8a137c4f28387003a0bb41f58a991f323e3c02c8671060a3efc15d8f671abe34a413d920c813302b47de861b23523f0416482bf017604b419486830132196426c81e1002102ee7de8e11013102b625585331efe015430b82c91d0e0afc7c78057119a3bc4056864719b60b1c7e282351f5e0e046948a5925822dac7118205041e06bc088824d120a1a8a056c2c90c46122c29988cd057e3bc47c782c71f8a34a405684dd23523f02056c48b119a3ebc7438f7f00aa0e040d48825106202b47e282351f7e18941c183851f4608dc1c78a5b1f862dc42d3853e815b001431c8c25196a186c0fa40999d0e3e3c7bf80990916123c7df8639184a1cc439e8d29041502660028f7f0c323a1c02b880d070e23e443c833b10620b1c7d78d29075e1cc431281611f7e12940ba401d9efe3a1c00e8f8f0b9e02647d7401d9d0e3dfc4068883105e4c6c19d8cb5015a3bc41768f9927120c14338801d00460aec9368faf1a520cfc31080bb1f4502b67438f7f101a220c417931b10f245b450c8f99021e02b47e08ba509d21a0c07280670a1902b619d91e3190600649bc81f31d16492204cce870bd6220c4178b4d119e0cec43d915d0fc621e441884930c22015c3178e36810b001407f4061996a1c0c1c6405d9aea11ec146831914a901360478095038500160c2800500c2013402e8149054e0b340928a1f230d001600285270a6a14cc04c805d04aa0974219822f015a27bc10e818922a605ac04280391caa396c0698e428313017463e8cb718ee32ac65e8d350d5a4b548ff416b80ba454c1098085007233ec02a8cf101a70a8c38b8cf8815b01346888c8f19ae37246e98dc5010a0d8c6a34099809a01748dd8004809b034c02640978552179a026c04d00c24694002408580ba184c989404d813200140268047009600b400d8019002e005402e825d086605ac19d846106564bcc05b810f0a064d9c4d09343193a27e42938085012e06240d580ad0322021c07c82ed0c26360a0d5c05d19f63e0c6724191827604f46d14189a2a634ac69881b91a4905ae04c84330ade27ea04cc005003610c43c8809903f605ac23084251ea505ae1e783cd013207ec002804d008e00b400b806104c610c43cf84350aae149c97083db05c202148a98097015a33d466682ed01d102b602e81490522084c72a8e5b1c8638cc6bf86130d5a04f433380ac810b00140268047009600b402e8149052230ac65e8cb718ee32946438cab0c1e021433386ad015902660c2816b000a0184133809882d70014026804b0756095412e843307a64b84117826d02d60f140c98aaa82d70184219816b14d207c44c991bf150505ae17c843514a22aa43268e1c81a714cc002405d80c20a7c002806104ce017404cc6b10a0d017697b805f000a187c03082630f3e017204bc005032a318a042c13b027a322c9818caa810706d4120407d9752279c50940698c260bb417140618952001202ec65b0c72155a002c069058a020c03e806900c201740028c371862098c12a843505ea4e6c61f8c7105da13b426f8c66810701f4061806900c201741318255086a0dbc1628371186e310c17a92eb273630fc3b08c7105da0a9203ec06900c234141628c2a80d305ac0f44061800a00d402e807d029210cc46180690d5245ac9be84291a0a32dc65e8c8b09260d3403085c71db2323c0d5870d210501a603e88c30292015c002803500f20174153843300d2124c97b810f00be020c042870d0fc6220c16683d306760dc41b98e2319862a3c69e40699a6e4d6c0348ad1269901a626f8e5480bb01f40a482a700d201e4166807d25e601a40a48057000a00d446184430f46099c1d58099012e06446148de91b06)) (q (ReplayFast.packedGroup 6 0x2e40358039005a326c0538ce11c0613748e18899117214ac8f440b9807201ac30a80b90072029c016806b18f232cc05e88791166472c2958cac817b13645bf8c7e8073029c0348039005a01ac6538df719da02f471a40c58c361a0c9a1869900e102f690e88791166472c2958e2e814f01a401c802d00d6031405e806b005a00e403480a70c1e031405c80cf1132470c26e8e02819f0314053860f0172235c70180c98b7e16f426e91bc818b029c64d8ca7018a21fc14e8cb2818b235c341876100f632ca053c0a71972030e30d90e326861a643368188814f029c05ecdf701771a0c3b0809d1c69029e05380a51c12186c2e185bf0d06438c34c87610cba19b407b84cb0e1a065c44c8dbd11f60d6c2ef40a78c2a02e2034c06b005a01a401c80a71c9a02ec69c90e301ee19b40f040bb86c6057441588fb104a45b43118da10d064e2c3b085df0e1a03dc71c92031b09029e053822718f1029e31185c30b7e468467e8ced198a438c05286172716197466784cb05da44cc44e4069807200b411380a719da331463c806909ba33da034d1c3113a20bc0348f4d199d029e035802d0072188c47385bf0b7a029c06180bb1a4e02f469940c38b7e16f462f8c69017b137490d40bb8b7e476c41288b322ca02ec2938e2e817716fc41288b322ca45b48e184dd0a4e3912053cca718fe30b48ed882522da480c9c58c88807319bc016806b21c646a431186830ec200e465c8e091cae02762df85bd243a137c46a403980d600b48d4862315b61a0c2e0809d1936346c6f8803918aa04c40e1851104d2029c0ac4039807212444eb810f01cd029e035802d23522b6c311809d1c06326c68d8df1017637f434185c10262070c288850b04d2176403384f509ee1644295824d02a605bc0e38ce10ab2364c1b18213073a029c52e40bb807216fc2e086ad23961d1c45d8c55105e35041628dbc813b02f404e8ca1017631fa04ec03b013a348470c91cb117221fc08d8e1e817b1a0c3b085bf0a560a2c04e8ca11c3e339c26f8d728177010404e40b989b624f48e1409d891a477a044d18d08dd00b6096802c80f716fc2de84d90b6100b6016804381864e5c34187850b7e08fc125877d0b7a019c9358c152316261a016c07b00d619bc70292170086479c8f191ab0d0200b4341937901ca18343b081fb0626490415882bb034202247c08ce106ea365a044c06b013a022467e825f1b5902760358c4b1866215462240898b7e16f4249883d10fe21ec47d88d722ba16d449787171b9501ee26b8073011205b434183e307de05aa035c07b00d6034c65f408980e60ca2035c06b1c1e3d3469f8d8b051e028c04e406b8b8601ec03580891c7e02e40018e2b18e616f42478bcd178e140c07340b99a7e022471f806b18e60a3c05c8d8b261238ac05d8e0f013a03140648c9f2356398a05dc4df1cb902e60448e3f00d631cc03d82ed0172186c3118adb1cc619e471581bf08dd02e604491a91c7d02760448e3f00d631cc017807b044e0f6c02a8e2b088a016404e85271ca1027628d813d0f9d0226155807b0112383c69f822700aa188c0358c73005e470c44e938b0fda362c17692cd04263972044c06b18e6136c8e1889d22da20bc43c85eb1cc6186c9c58d3f0542362a035c06b013a32fa035c07b011201ac09380bb0659027603d8089017238fc8e68e0f1a7e186403585c30b7e029426d84c5113a04c4162882f013a375416080548177049c2b789808173022403d800390be13cc05c80bd0006141a044cd3f03ba38ac8e68e0f091a11bc4428879164d01ee03d84b518e501ee03d8e3f1a7e122c0448e2b26120a4c24b8d8b197e383c176884a811302247318d3f0066184c2458785047e11bc44788850fc620bc478935d263636449a983bd1e21022603d91ab1c7d01ee19c8e0f00f6398c25b84a10c3631cc71581e51112225c9c592031b1501ee0678cbf091601ec63984a3124e38ac6c5846f112a480a03dc3391c1e34fc245807b1b16480c8b68879101a136472e407b9a7e0ce47078619019e32fc2458073017622f41c581fb0092375402a8357126e01ec0444339819e05c465f40cf9a7e122c2e080390672383c8e68497095631cc7158e6308de275c4478889105e225c48780cf23850ce630c8d608557137472e41e58b86170402c848f08e107761648e62838702e40ee41298c421e6c3c6861b010a1cfc02f857d17ea069c31086230bf604b4099804f036e1a0c70a81c305a604a20d8c8490d0501d605180a500e9034e0968328812b04c430d866f25fe079428884f709ea1efc0ee82ab04d21d440d8408f996a025404780d284bb06143a8825c80071764001432b8906120400f8419255d0c2e185831286431b844a24319a02640542c09016860f3c3c109904685ff1b6c3078617208a3c347c58aa120850bd682082131f0d0bbe1a782ef00aa0d2c01542ef869a391a174c94906c63e5c1768eee85c33d141b38f0085bf0f3c5aa42d7a63600cc19e4005800a0bba06dc00501b5018e0028062858f001436e4231800a08c20a8c00502a101c6002807082eb00140ba41d3800a074a0eec00503b90afe0028a62801300140044105800a0412156c00507e101de00280768557001417442a9800a1b22152c0050c790a8e002845a852b00146e8428d800a0fb2141c0051119) (ReplayFast.packedGroup 6 0xeac031801f0dca195432b823a80c71b94034401f8756007c072831320462a7c0338ae50af9007e07283ab00ce01249bc80730a92045c211801f003203740bf83371ffa460c29281450af9007e1d580e50092045c211877300e615249bc934302361e6c031801f03460ad40eb83a080c703941d5934326f2012408b811b023a018c12c922d0741018e0a383fb0262018a08ec285052e0e7c454824102de2dec6eb411b8622012408b87730ede108c0398549050a019c6ac824d0d6e0b6428488a9020606dc0a3826b034e0e8c15282bd0251045e55b81058d6e01be142928b196a334c037823481cb0eac37791e481c727045994061820a36e40718a8d020a01843da8117132a017c4b5827d088221bc48b8a930a5a039453f411780c2038c5468e8d0ad629fa082c3ab00c20ed41df83bb14d6265452d81050ade2a42082c05f12d62a4c42c916707fe216c46e8325188246e415882cf23a62932071c061020a0efc0718994820b018408282f9152104160308565132a0efc3da82790882041453f8f5b1525041603081051522159c32f8994820b04142b3854300c21ed44ca83bf088221c448084ff1516499454941058a0a2a4402f89950cbe018603083ab04860412030c117132a04140308a6b0766090a030ca95022e2654082824310b20ee41ff885b00c2296a08bc10500be17342b98510820b2a542b68a9081e304c44b440e590e2240427f92651515038e2b48a950aca0ed41dd8a9114d6296c3848f9110b6216205ccc93046d016e03983130d060c14572925b02aa0c2451480730ce24e2c2f985110bae176402d8d67187a154415f816f07e6061202dc30515ca01cc92d8155271614442ec80670bae02e43108079061219c46d08a29115a0e4483e8753256e07dc0ac91a30a5615340a981c702de06ac1ff83e3083e045c0c3805b189a27fc177405b8ce2368403982cf000e03c407180e500b6256c4dd811524520bda02dc32914be1934073805a81cb31844ee40e3a1ca296206bc78d0f3607a48714075821e01d406b40db90b22c7201ec03d02ba20b4400882511660d8c92c91650b4e45da067c3570291033630a845c8193017c1b486e507a60e4c12a40bd820a142a05ccae50a1501263b8876d0c42012434c8184814f13e4240404980921dd429b823480931aec3ba8cb50dca02e4112821f0092029c08e820501b60ab405dd3430e15029e05c80490d761e6c65a86210eda1dc43728067065214349b580e31c0e029c23e40b9825a1dd412980b919061e6c033819c817318848d4926a814f019c1898a2b056211e4136408fa3f60944129808e800300041a3409d8002464a04ac00116bd022600087d680f7000440e406b88460e02034ce3b23a9016e17788a48087088c0e9402d8d3e0b32006c357036a016a005c61d0d324d0c1338191184900060058001025a07cc021400b805a01ec05c803b000216fc2de806909be002c03582130b66235c43f825708ae122c001800d1c4901ae01680c919ce00e624f8002801701ec05c84df005a03240008089001633f4259800d8e620272005c07b0172137c01d87850f02170c2df8245047e092412585c10b7a084c2d988d311b2235c8b4888510061fb443f81e500722dfc48d84570bba176c23b800b001a49ec06a816902c604643f987ef0fe220248dc886110822e4c181834106a60f7c16e82f280d300b406480b919ee029c25a80691c3e01ac72b8cb5012901a625a8069005a13cc2ac8ed6814f032467b802d0172000463485291c8a146c45a88b9110e21fc0f2883d1c3e395c2508002811302e4308807b007612340448458805b01ec05e80a7238645b443c80c901722dfc0168cc4814f02f406480b900f616fc2de8e3519da084c2d988d710fe2dfc69340698b7e16f403480bb17b602e403d8bf309be033405340bb8b7e16f407280691546170c603807b0a0202ec5f940cd8b7e16f42e18069180e13cc05c85bf0b7a170460580010b162ebc70f848d091e395c634855d0abe0b2c60b8a21076e372a053c5bf0b7a0334034c11b0002029c03480ce823700040f980bc81cb032411a80010b7e16f431087750d0a451c337924b0199033e1338594819b02f45f940c98a6e000205ec0b900f6136c26f8e34805b34cc0168d268173000429980b8817703344c340ad829e181c05680f68173380c03d80010c4202ec44c80b9235237da05dc8b9000214dc294922f19c102e626e91c280f701ec65380a783e6000204ec66f02ea490a03dccb30002027464d862127163224901889911ae49dc03d409d8a660002035c48d0112073a034c5bf0b8216f49138bee8073170c2e08cba805b02942e185bf09ba46dc064400180d600b401c848b014e01a430a809d000200ec6b091c71c5e46ac7258d2d093e386423788851345000624585c30b8232b48e391cb000200d445a8c2d110e128c2388ca0813b01ac0168039014e01a404e86150b8202e41c58c910966127c25a8cb91942145c61640b98b8616fc2de80bc813b01ac01c80a700d218542e185bf0b7a02e43418761013a02ec05ec5050a02301c2908b88817719bc25a849f21c617041c58e571c3e31a428b8dca817301ac05380690c2a00e42458d610175029e254803880d300e403585c10966127c25a8e091be2315430785171b7a02141c5403980d2))) (q (q (ReplayFast.packedGroup 6 0x18540fe833b06fa00dc18a80f5055e233c7f8901703963f9c809803f1a2e05945d2813704ee03cc00080890fde462207ac0412182366401a8065129245ec441882f10f245b430a815d06fa0cec01a8ff1202e072c8098633007e356c80a81350afe1b2c2928c930ab646cc0a84065808243046cc814f0bfa03d419d836d0dd601940cc82ae80cb07f401a861104ae220c41788cf1ffe072c03240f5829e19ac13381eb08a103763ba82670fe9019609d803e80833c7c07a8f3901f2045c8d491ab0cde17cc2fb86831e863c043b082eb1e6e010406e82e90b3e39b403282191e75010678080411e8a3924795859f0d5e39b41868065186903760a6807506d60d841c183370842046c78980dd1cda04c452b411b87362a7c1cc828d026606da08bcf411e723c7c79e8ae3022e00d47808b7f10f245b4319852b1e7d045e79c8f4515c645ec441882f02ba3c0207ccf010c4246a479e80f51e82099c79c82eb1e6e1dd46b181eb028614a4795881f1e7d03d63418f0105d63cdc3ba8f011e823d1429a8527006a00f479f40e586b21c5c67440dd945e20f204fc47b0e36004a03ec61b0d32027a029c3c100a61a3c03e40c582720072059ca0912be0c8c50040a998ca27dc5e78bd117920d940c786f7062e21bc36688c11b8e14ea04fc1e103a902766608aba811700d404581ca813312ac30f846300360312045c363019e00c203dce691cee39f401e8e6680af3d0479f8f45007a3c02029c4c90a5e0f0200cc18507ce075a007c499119a12643118463002a006c007914710860a942a8937904f5003e00c84990a6a4734894808b0a4e14cc007805300ae01ec1af929880f70154197813d06ba05a43ff882b06ba4b1446782f11ee9015e29984990a6a022c8e680190a4e003c0298235003a00f47a8821300c213741ed90f880a708d402b80531e0633bc03084dd07b6407a02bc055060e3c3c03084dd07b640fa029d12900a63bac10b806109ba0f6c7c24053813e085430780611e1a13741ed903c801f08d4224862308c6005c8948261001e3c2c8108f89208e411448e8211027a1ab430787fb00c222cc8b2851d0afe14f41348e8920763fb405284bd01b9003e0078b5106ba0d7c02a400fa2521194007801d220243fc09e815d24b21ab430b882510564b7445988fb22ca14743c387431a0e1c548e288be801f003c02a91251ee604f4874400fa252119430b800f027a014c2c287ff1ee220ac98d400f8d5a08d48948ef71fba0bc413a89110e2a1c3c01a808724b21d943b08ef707ba2094459916905e2185c106820308121ae47d48057001e05049ca8f9d05b647ac33082fb013a34bc17e8f1a80af3bdc30b86ad0a3e14742bf853d04d23a247ea8f1b00ae24ca029c6ad089204f48bb891d03fe059c1a28209035a4c6c0598825083622cc36391650a3a15fc6838269118e3d94029807a803312643118463239a022c29a85270a6600648919041224209847ed860f06c6476c4168801015208d487d8f6b042216140b2800f036a04fc86c810f0102047200cc53501ca026427480f50a4e0f6c7b185330932473404585350c46118c00d801901523dbc7848e771eda3bd48ed882b11f620b4400882522da0d8c3078f4b0ed2085417f82650bbe03e42f486ab1e661c5c00784cb1e7e15fc08b8085016d045e10a8a6106920cdc270910e81eb126429a91cd0116149c299811709ba046c07a83db1dba40e47e9911b19c6184c10991db01f202a4416800f21e6200409f808302ca043c04090d3023b02dc52c411b87b6446208bc53501ea018410982170152007207ac53501cb08d4054c499013213ec7938da10d0615443b981e880a7014c054874a81bb0a445ab409989320a642834093810a0b32046cef9007a3dd2045c4990c3e18e40de865b002a15744e6407586d62e32035c0e3043a0f046d384c880d3062c42c8b3f1e51010e17088a4806300c48e68ec28063406c254803521be00c46948381217a085402190d707b64344466823514b212448d590e08087233486f8035217a08547a2823509ba0182018c0350062437c02190e124463d1403482132356435c26e8d510fca45b4459852721b604f413840438952437c01a8613008643440b88069121e327c412810f110a0262021c3db21ae01ac8a685f3187a010c9cb406b9e8a01a410984dd01e901a602d8948806b3edc0358eef00d23ec426f80350faa3df2034c06b1dde00d404581fd1efa3edc02d8f9700d23ee48d58fb500ea0b8c30b800b00a901d641687eb104a45b425c807480d3022c8d280171f2e01a4742806b1dde07f47be8fb7121e2094416888522da1fac0468fb500eb13745d28075232102360348e8507b64d9c3188fb2806b00d47be408b811612a47d8408b89163df40358eef1f6e137c01a89e480d74de4341808b1f7201a474281711f6204b49cb805b26d63df4024854900d60cdc177859e811712cc06940699efa0b247dc8613239a016c7d88f97096a034c77782a1105a220448d8fb6806b0bb402d8f96803f00ec01a80411cd1002600f8571063e01a4004864708460ffc00f87bd00ce438c90289eb0dc6241c3514009803e1b943de83ab00ce080483c8e3b0ff2022c1668423050a1ef40908093011a04948e6800916f63ff4118408b86220a141168e8903da32340454069803e) (ReplayFast.packedGroup 6 0x2b402080b5877e3002056c04d01a201cc0698131196a25540f78c8505ca16941688bc08157017c055831112c2449c7768279131502ae02f86911c9e494c0c588fd010e08f413c91b906020b444c84097a6f202ea035c05f00d615f2047c05f13920efc5a44081967201047468b3c80f318140cd407780be4792035c70900be0024188805f00d62672026c08f137201e402683bf1645013603b81fb161215b40264079812e01dc584808f137201e458980ab12ea15ac57d8081063a202c3438114815715b42828b23011e26e403c8b131d1a2bea04bc07703f62c24026cb1d0b56013203bc0771646021c584808f012e002459280ad0b5202aa056c08f010e025c0048b250f5e26e413c894700ee2c8c1d583b9159e0ecc56f80ad15da101c21f887311ca15b49398b1c815b107419283271aba0adc898875b06fd025e03b8b23015a025c59240ad810e019c6044097812e02ae2b68b1c812f24945844077810e01e4589808f1372063c03b8b1d00ce2c943d482791d1a0c5c1df937f012e2bec366886f02b623046b4814480ef023c03b8b2500122c244dc807916263fbc0c9886f0b3a230458c80ad255501de04789b9161201dc2e8404d80f22c4c905804d0325023e2b78b1d011e497c43988e500be25d440285751645023e58e919d07fe02ac58e80791626090c047804c815705f40bc8acf078e036a03cc0790abe26e203cc55d00f2156458e40798cbe2c8a03bc8e910ea3fba026c3c7159e29e46a983ff009a01dc6918adf07660ed44dc857b164501de12c80770ae626e203bc3bf00f101360438afb00ee093c12c804d13723a3403cc3b3164602ac56f40779a462b7c1d983b513720f44591404d8f76017c4ba827f128e09640fb8b190b4216240c988e307561a1c0be81d900f2013408c80eb02dd00ae177802b06b201da032c4d500ca0362059c83f1196491a056c513101d029e02c80be8007016c0988bab0005029630783548097012c14440a387fe138a002c577000902860ad8e6481371dd40a34047808e098204ac79b0505024e04c8cae8113098c2074019928a0e6c00c407786860d6c7bd402b80aa00ac1a082ee80eb47f4794406586120b9c3a781848083010493b8a0c808326bc504806500ce018448a8871120201044fb856d0136282a032c9af140e01d45038a0900121bfa020c0410a0a26bc020806700c210444af80cb09fe02ca020c9af140e0104032807580c201462088858808326bc028806108221404020406580ce281c004895f1a9e2822028c0510ea61084039929280a327d40338051080626ba028c859140d00fe24885e4803712a4007801b0a1600fc70288ac807f0c4c00dcf4d0c4612a4231801b002a14cc29a800f02e202648e6805f062201dc049869923524d0c4bf897101c20ae42eb856d0ab20a541cd8b01007e0b0c000404587660efc42c8ba31f2a2ff2020ca0914022874503403f97ee1a0a01dcd7913ba0eec5164037955e0efc4cf402f93e60ecc5cb401f803e22dc74c802f1e09000e25a850a8003010437d8041000214d46cc803705da41ac00189490c42053c29891a90cba41a4833893511263a92001c0010a6a3664020803705da41ac90e887922da00fc15780030cba19bc8338ea500c9000e90e887f11f6220c41787e310f222cc1768089000617fc2fb8609232e1d348d487610ee6419c132822920ba0cec0a686cb064241a401d858120ca146424f853d014d000e8b684df05da14ac834803b20ca127c0019067014a160440f84c520ba13a41d38074807722cc44282ed051e00ec0ad848d0c5a4ea42a080511206028427480451d4e02d408892e702260252022c13103a2011409784b50212287c65a88cf035e0cec07e405180a201640f38ea681131ab4032c52b20d100fe90e887f11f618642598151045e1d843b9870d0e4a1b4c0f486ab196a081a01bd0170082000429a8d9909be3fc434187751292487443c888522da00dc30d82af007e01948098d5b0a560c62032c61b0d06405c02085351b32137c56d8edf01ce14ac5d085031d2100fe80b84b5093e3a548088ded09d214ac80a8e910c66404a01bc68326f246a434c9013049a356c2bf83190a9a325a000c0410002473404c8e051c9a1a0c9bc8775049a00dc80b81cb2026137403084230842019c01f82ef06660e6c166403f96b62ffc5b940378082381401a82ed05d241ac83385830a4e41a2000c03500823664000861905da41ac48d8883105e00dc0ae8948806f00d4176906b0426099c310814f0eea19ac01b905d02760d2c01f4001808200041338621029e1dd433580370396405c6cc80351ffe04ec01f833b01b900fe26f803f0a72184424580ad055d00de0f5814280033664020901709be3fc405181cb000207f401a8949019a247c43c88831ffe45b43f680d5021e00dc8d48064806f17dc01b4065a026356c5d2857f063213a40c68c2f0ab6143a01bc68300c2108c2108a9f066500066cc803507fe010400091a9235618343108683055e25243b080371fe2405c0e584df10fa01842bf842100ce389c327830f177500de0fe82e905da233c749906a800336640208035218201944a4917b10f2220c8b6882f000205747f89017202618cc48f90151ffe02e45f34001808243046cc803500ca25248bd8883105e1fb4401887922da)) (q (ReplayFast.packedGroup 6 0x300a011c311003e017c0208503001626741df8b3d17d603ec3dc8c93054e290200fc003001604b400f80730001007e02f80411616055c026401d8a0a0a7a001c50500160c440018b350a062f1c34a80fb179e1ee402f804104f2254424e8a411e223ca45cc82a718ca091c1ff8325003a06ca001c3110a0a002c096850300be01cc001801b0bae1a0c6df856d17ae001c126825d00b9000e001801b8a660032001c00b025a000a00bc05f00820efc0408bf118022fac13c87b9087e361c233400f809a10445584005a36a2d0c7ad8d4480072b8c33790e3000a122c001800f11a239aa002c01f15ca007c571934326f2005c3418a9f0616006c2748ee10a1a1d44002401b803e2b8c24f805b000219bc871800326f207cc0e2801b09be010a00fc01715c6142c02d84e909e646ac0008003001e006c26f8f011e763d0c73680ed271d006e7a090cd21ba41ac80b8ebf1bda009c150401795c600e400b80730002004c0878003235607cc0a5800e802f2b8c8d580f080070af4001400f95c63ce40078ebb15c6431c08780730002403c64f802d217d003e28584f312d2039a006c00d239a14d40b884a9234a149c02391a50036188c8d4807b09ba065476e400d813200348e685350036003c0b886230016149c25491a5002e008c00f9016804744a40198031208e41240118f0e80673bac7c58f89004713748d48022806306d41ad80311e12410c81882f50922029a018c35b036a309c19a90450afe1604134903c801b149c0068535003605c401880991c0a00ea018c00d001600cc01a80310132449201ac099224100ce04c90dc80631ab430b800d0a6a033c29f81a90ec220ac47d86d90e1a00c47ee8093036a4b72018c623095e03dc33e400d8066473429a801b001e05c400586470c260034293803f0952469402580450d5a00c406781a925aa2662018c03500ae031c6fc400d8a6a006c00781710016149c309800d0062033c0d48717105a20ac413880111f645743c380a51f9a020c7ae40318c2600cc01a815d06c600f40298825105a209c86584b9110a1f848ae8491015e3e0a006c03100aa184c067800d036a444c24882d680a700d402b803d09ba434a01fd0df222a00fc02a40458096011401a8fcf09220392022c28f02ba0114412404b809643640729110808b112409e8c270f860164866403b807613740468f6c8077447c7eb803d2231008e81f9039184e3e1200fc1711e0213747029012803b1ef437380490eed0066059858d0b021d12005c01f0016144407f86210026002c283810300be07cc13382550d32025427e400b8ade15b400586830032188400f80228033002c31080fe8017019400980690d061efc29b8533008a032403f869900a6002c340866f0a060c4402f8cb5268603840c2806727161bc409c83d30ab214a41cb83950656484c01d82c5003a31ac00c831b00ba02840434045808a01a607f8065803e4e2c0324023804601965d6850a804702dc0118eb10ce20f4c1899215061209341cb85d902dd008e9a180910ea619b455b815905760c4c03483c30a162eb4320810d00461764151402380ce1efc2ec8065004609ba034c0b707a5014e133820e80931d3c3a682071c75002e259800a808b1dd4342866b06e61dd483185f4803f0e2c009c0130d0601ac02f850500922ecc12a872100e61bc4096807900f9004e035807300be1a0c2828571025a1404254801300120a1400091d115c6037c04d823280271a0c24f84a90a02156c096806b0ae232d4282813100e6017c5d9807d00a6004c3b9876f0136093c12d80df00f2007c16981f50a56378c0278598803f140434180130136037c0ed83ff0ae204b403e84a90a0a017c29d939f02b6007c0268087162203a4198401f8d06017c0358505176615c4280812d00fa014c009809b04b24de4254853b06c20e943cd8131003e037c039807906761dbc1ff848b273e1d8402f831100d20b540228d7510364964886406980be2ecc03489ab008b0114020407980be01e44dd40138d06017c0358505176615c4280812d00fa014c254855b26f201cc55b80ef074a09640cf801324660a1c292853b0306424c4f0809e80271a0c096806b00be141425985710a0201f40778073240e156c748852b21260dec06280a30026260c1a289571b3901f625485010d0601ac282807300be00048e8808715c6037c748809b0a56040203cc05f062204b401bc037000101ae09880850d061db43ba81f304aa188434084a900e603241fb850500920eac02f933b0a6e30ec09c852906220e5c909803b003a042c76680a101d20174030403ba6d204aa01bc03b00f2498a003c05f0f261e2c01b80070aa20734281857c806f18dc6124007826201cc003879b01a6000401b87090ab225fc70281c8806f0b34321805f0afa140c0338073000e034c000812302664de458080870e160e7c1cd816f01be2b8c299853501162fdc0b0401981520182003c78b0f26001c37681d50a661bc402f877523ca27fc384857d1376140c0e6807301a604c40bb400780be00243cd87930f162adc03585590a0601cc03e81cd012e00dc4ff803b0622066c4dd84250376034c09888510a6a0b3415380190056001c0c089d4806f2adc0358559012e1c1c3c9878b0a06073403e83ff00be002420f80ab0622023c5f2805f006e) (q (ReplayFast.packedGroup 5 0x16341813100160b3415a8009025a0c4403980130002000c02f806300de2ecc01b800480131a0c3ba813100160b3400482b5026604b43ca81230026000400d800300be080400a816f001e013c0e040158026000c02f80c0801f088421283e5230615f2004c13100160b34099812d0622000400787750011003e84f89a5085e08840dc40098262002c166813306220ffc000800300be1dcc3b782a9113e08b400a80fd005621645a9400180e60002002c04d0006017c00240018026002402f800317660c44000804d002e00160028b110c0a0272000c00b025a000400b83110026002402f80031766003c00c801d003e0f0468c8a78803f340c30288e301c6270c4808d1905021a8a00ec4c91a32396200cc00b025a000400b83110026002402f800317660064001805f10b22e6c00e818b19a9007602f801c8033002c0968001002e002402f80031766216400c801d98360efc5134017802e003a00cce810d45003e004805f00062ecc19d800f003e013460e8aa91c0221cc43688a3108200642458bfb01a216bc00e401980060cec004805f1766003c3af801f009a307455485071c0221cc448801910da21044518815000613a45fd80d10b5e204c48692b309ca139c9ce87412301007e0018009001e1d7c02f8bb300063ca40c5877f0622007c59d8b4714a216bc654400f8012003c02f8003176600840118051161a16ac7d5869106222af2011c00900be000c5d9800f00420c443028a52804300840438061082616a403a40218b5a105403a400f801201344cb800e803b139c40d8812801f003c42c4009801204c401083730109002602f801d00121a0a010c12d1c35007e001804d03162ae200ec073025a0c44001800116820134348805f00062c8413c8f10802f007400f82d3002e0074105811e803f1e4c16f401d85a61b9c39e81e10e4a1d4c00e8423020a303200ec6e70e7a0b4c0f087510ea604cc091805f0092009401080290536250c0fc837d0aba078a00bc0170e7a1b9c14b82d30092078200bc2970f7a0b4c373801b000604c402f8fa10016004c039921116aa41e42838ab726f23a2408184fd07fe108c20f866f025a04cc13982c7020e3b8c0b9815b00da076c003801710a207c40588b5d03be00ba00bc00300be01348c7808704360692003c969000246d2001c5590036007c00b801d0006002c188812d0a0a140c0988683268636fc03387bf090215b4003825504ba061412686790c061d4c9b88c6a803f1414281801f2686120200fc0030262002c00e801b12d1005e2b6805f0082007c05a805f003e010400183110a060efc5858023002e1044209806100ce) (ReplayFast.packedGroup 3 0xa1a0c00580030dda1efc0f9876d2716000400340038ada001c9a193790ade1efc2ec856b0ab200340048003021a036492082b3056208e43858088801715ac002c005096a1a0c9a180130016186c008400b800a15c400580050d06004c007934326f2001c16682b11df9003e00581b104aa0934007401381ae002c00982cc8003000405e401380020c2a008ccb500e1003e000801080130004285400780020c4a002c0010a21000e005805a8003030c0998123025a01cc009800b0002006c001813100be0c441668009000a357c007801500c601dc0034015a32e057c0bd8c511275003e6358b9d0455)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30957 : (runProg 6 (evenMask 217) (s30957,get4 s30957 0) p30957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s30957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R Z7216 u82 82),(R u1 Z3 1)⟩,⟨Z678,(R Z5021 u102 102),Z678,Z678⟩,⟨(R u32 Z1501 32),(R (R Z5814 u102 102) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2533 113),(R Z6554 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z159,Z3639,Z7453,Z159⟩,⟨(R u32 (R u15 Z768 15) 32),Z5152,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1812,(R Z6036 u82 82),Z1812,Z1812⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),Z6733,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3829,(R Z7729 u110 110),(R u79 Z334 79)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5382 u86 86) u102 102),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u104 Z2063 104),Z6166,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3050 127),(R Z6905 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4836,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1340 u82 82),Z5573,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2300,(R Z6336 u110 110),Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R Z7043 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,(R (R Z7244 u82 82) u110 110),(R u65 Z26 65)⟩,⟨Z703,Z5047,Z703,Z703⟩,⟨Z1536,Z5879,Z1536,Z1536⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6588 u110 110),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3672,Z7589,(R u1 Z199 1)⟩,⟨(R Z887 u20 20),Z5179,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1850 104),Z6067,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6761 u82 82),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z385 88),Z3868,(R Z7837 u110 110),(R u88 Z385 88)⟩,⟨Z1257,(R Z5414 u86 86),Z1257,Z1257⟩,⟨(R u106 Z2110 106),(R Z6199 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3100 108),Z6936,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4919,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,(R Z5619 u102 102),Z1388,Z1388⟩,⟨Z2352,Z6420,Z2352,Z2352⟩,⟨(R u127 Z3260 127),Z7095,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R (R Z7279 u82 82) u110 110),(R u1 Z45 1)⟩,⟨(R u15 Z731 15),(R Z5083 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5972,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3719,Z7644,Z244⟩,⟨(R u84 Z1004 84),(R Z5328 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1886,Z6100,Z1886,Z1886⟩,⟨(R u113 Z2947 113),Z6826,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4259 u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1291,Z5486,Z1291,Z1291⟩,⟨Z2204,(R Z6232 u82 82),Z2204,Z2204⟩,⟨(R u63 Z3126 63),(R Z6978 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4953,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1418 u20 20),(R Z5699 u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6458,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7120,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7423,(R u1 Z103 1)⟩,⟨(R u79 Z751 79),Z5111,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1758 106),Z6000,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2713 49),Z6706,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3760,Z7686,(R Z295 u102 102)⟩,⟨(R Z1070 u86 86),(R Z5350 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1946 u40 40),Z6131,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2995,Z6860,Z2995,Z2995⟩⟩,⟨⟨Z480,Z4749,Z480,Z480⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨(R u108 Z2273 108),(R Z6280 u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3177,Z7006,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4978,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u31 31),(R Z5783 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2514 49),Z6510,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z7171,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R Z7224 u82 82),(R u1 Z7 1)⟩,⟨Z683,(R (R Z5026 u102 102) u120 120),Z683,Z683⟩,⟨Z1510,Z5830,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6559,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3645,Z7465,(R Z166 u20 20)⟩,⟨(R u79 Z789 79),Z5156,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1817,Z6043,Z1817,Z1817⟩,⟨Z2806,Z6739,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7747,(R u79 Z343 79)⟩,⟨(R u88 Z1159 88),(R (R (R Z5387 u86 86) u102 102) u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6174 u82 82),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3063 127),(R Z6911 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4905 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1356,(R Z5578 u120 120),Z1356,Z1356⟩,⟨Z2304,Z6346,Z2304,Z2304⟩,⟨(R u127 Z3248 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R Z7249 u82 82),(R u65 Z31 65)⟩,⟨Z711,Z5052,Z711,Z711⟩,⟨(R Z1549 u96 96),Z5943,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2595 49),Z6598,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3682,Z7604,(R u1 Z207 1)⟩,⟨Z934,(R Z5187 u120 120),Z934,Z934⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6072,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6782,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u88 Z393 88),Z3881,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1264,Z5421,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6204 u82 82),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3107 108),Z6943,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z562,(R Z4939 u86 86),Z562,Z562⟩,⟨Z1393,Z5630,Z1393,Z1393⟩,⟨Z2362,(R Z6436 u110 110),Z2362,Z2362⟩,⟨(R u63 Z3265 63),(R Z7103 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R Z7291 u82 82),(R u65 Z66 65)⟩,⟨(R u15 Z737 15),(R Z5087 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,Z6662,Z2652,Z2652⟩⟩,⟨⟨Z257,Z3733,Z7651,Z257⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5334 u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1896,Z6106,Z1896,Z1896⟩,⟨(R u113 Z2956 113),Z6831,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4307 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1295,(R Z5506 u120 120),Z1295,Z1295⟩,⟨Z2215,Z6246,Z2215,Z2215⟩,⟨(R u63 Z3138 63),Z6984,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4963 u120 120),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u84 Z1428 84),(R Z5755 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6478 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7127,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7428,(R u65 Z117 65)⟩,⟨(R u79 Z755 79),Z5117,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1782,(R Z6015 u110 110),Z1782,Z1782⟩,⟨(R Z2724 u54 54),(R Z6714 u82 82),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3764,(R Z7693 u110 110),(R (R Z299 u86 86) u102 102)⟩,⟨Z1075,(R Z5355 u86 86),Z1075,Z1075⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨Z3006,Z6882,Z3006,Z3006⟩⟩,⟨⟨(R Z484 u42 42),Z4758,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1318,Z5547,Z1318,Z1318⟩,⟨(R u108 Z2278 108),Z6292,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3196,Z7015,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),Z4986,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R Z5792 u102 102),Z1481,Z1481⟩,⟨(R u49 Z2518 49),Z6522,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,(R Z7177 u82 82),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R Z7229 u82 82),(R u1 Z15 1)⟩,⟨Z688,Z5031,Z688,Z688⟩,⟨(R u32 Z1514 32),Z5858,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2544 49),Z6568,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3658,(R Z7485 u110 110),(R u84 Z177 84)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,Z6055,Z1828,Z1828⟩,⟨(R u63 Z2815 63),(R Z6749 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z354,Z3849,(R Z7783 u110 110),Z354⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5395 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z6186 u82 82),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨Z3075,Z6917,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z524 15),Z4909,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1370,Z5582,Z1370,Z1370⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨(R u127 Z3252 127),(R Z7064 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7259 u82 82),(R u1 Z37 1)⟩,⟨(R Z720 u110 110),(R Z5073 u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5958,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z6608,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R Z7629 u110 110),(R u65 Z225 65)⟩,⟨(R u84 Z948 84),(R Z5191 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1859 108),(R Z6086 u110 110),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2926 49),Z6790,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3886,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1282,Z5429,Z1282,Z1282⟩,⟨(R u106 Z2172 106),(R (R Z6218 u82 82) u110 110),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u108 Z3111 108),Z6963,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z576,(R Z4944 u86 86),Z576,Z576⟩,⟨Z1398,(R Z5647 u120 120),Z1398,Z1398⟩,⟨(R Z2369 u42 42),Z6446,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3269 63),Z7108,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3557,Z7331,Z88⟩,⟨(R u79 Z743 79),Z5098,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5988,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u20 20),Z6671,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z267,Z3741,Z7659,Z267⟩,⟨Z1025,(R Z5338 u86 86),Z1025,Z1025⟩,⟨(R Z1919 u102 102),Z6112,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2978,Z6838,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R Z4554 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1299,Z5516,Z1299,Z1299⟩,⟨(R u108 Z2223 108),Z6254,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3153 127),Z6991,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4969,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1436,(R Z5759 u102 102),Z1436,Z1436⟩,⟨(R Z2477 u44 44),Z6484,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3324,Z7144,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7434,(R u65 Z128 65)⟩,⟨(R u15 Z760 15),Z5128,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1787,Z6026,Z1787,Z1787⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6721,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,Z7702,(R u15 Z308 15)⟩,⟨Z1093,(R Z5362 u86 86),Z1093,Z1093⟩,⟨(R Z2002 u40 40),Z6146,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3010 106),Z6890,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4789 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1326,(R Z5554 u102 102),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6306,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u118 Z3214 118),(R Z7031 u110 110),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4990,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,(R Z5805 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6535,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R Z7190 u82 82),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7235 u82 82),(R u65 Z21 65)⟩,⟨Z692,Z5043,Z692,Z692⟩,⟨Z1518,Z5865,Z1518,Z1518⟩,⟨(R u49 Z2551 49),Z6579,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3666,Z7580,(R u84 Z184 84)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5166,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1846 108),Z6062,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2849 127),(R Z6754 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3861,Z7805,(R (R Z378 u24 24) u40 40)⟩,⟨Z1238,(R (R Z5409 u86 86) u120 120),Z1238,Z1238⟩,⟨(R Z2104 u42 42),(R Z6194 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3089,Z6924,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z539 79),Z4915,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1381,(R Z5608 u102 102),Z1381,Z1381⟩,⟨(R Z2345 u110 110),Z6412,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3256 127),Z7071,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z7266 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z726 15),(R Z5078 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5964 u82 82),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2623 113),Z6619,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R Z7639 u110 110),(R u65 Z233 65)⟩,⟨Z969,(R Z5323 u86 86),Z969,Z969⟩,⟨Z1871,Z6091,Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z6818,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4126 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1287,(R Z5475 u102 102),Z1287,Z1287⟩,⟨(R u106 Z2182 106),(R Z6223 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3115,Z6972,Z3115,Z3115⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4949 u86 86) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1406 32),Z5670,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2374 u42 42),Z6452,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7115,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R Z7358 u110 110),(R u1 Z92 1)⟩,⟨(R u79 Z747 79),Z5105,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨(R u84 Z2693 84),(R Z6692 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z272,Z3749,(R Z7674 u110 110),Z272⟩,⟨Z1046,(R Z5346 u86 86),Z1046,Z1046⟩,⟨Z1929,Z6126,Z1929,Z1929⟩,⟨(R Z2989 u42 42),(R Z6852 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4735 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1303,Z5522,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6264,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3164 127),Z6998,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z612,Z4974,Z612,Z612⟩,⟨Z1456,Z5775,Z1456,Z1456⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6496,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3328,Z7151,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7444,Z141⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z5135 u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1796,Z6031,Z1796,Z1796⟩,⟨(R u113 Z2744 113),(R Z6727 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3808,Z7711,(R u15 Z318 15)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5378 u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u104 Z2009 104),(R Z6156 u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),Z6898,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4813,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1335 u82 82),Z5561,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 Z2286 108),Z6316,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3233 63),(R Z7038 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z5015,Z669,Z669⟩,⟨Z1496,(R Z5810 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6540,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R (R Z7198 u82 82) u110 110),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R Z7217 u82 82),(R u1 Z4 1)⟩,⟨Z679,(R Z5023 u102 102),Z679,Z679⟩,⟨(R u32 Z1502 32),(R Z5816 u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2534 113),(R Z6555 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3641,Z7458,(R Z162 u20 20)⟩,⟨(R u79 Z785 79),Z5153,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1813,Z6038,Z1813,Z1813⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),Z6735,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z3830,Z7731,(R u79 Z335 79)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5384 u86 86) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u104 Z2065 104),Z6168,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3051 127),(R Z6906 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4848,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1341,(R Z5574 u120 120),Z1341,Z1341⟩,⟨Z2301,Z6338,Z2301,Z2301⟩,⟨(R u63 Z3241 63),(R Z7044 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R Z7245 u82 82),(R u65 Z28 65)⟩,⟨Z705,Z5049,Z705,Z705⟩,⟨Z1545,(R Z5887 u82 82),Z1545,Z1545⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6590,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3677,(R Z7593 u110 110),(R u1 Z200 1)⟩,⟨(R Z888 u20 20),Z5183,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1851 104),Z6068,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6763 u82 82),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3874,(R Z7839 u110 110),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1259,(R (R Z5415 u86 86) u120 120),Z1259,Z1259⟩,⟨(R u106 Z2116 106),(R Z6200 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3101,Z6937,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),Z4920,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R Z5621 u102 102),Z1389,Z1389⟩,⟨Z2356,Z6426,Z2356,Z2356⟩,⟨(R u127 Z3261 127),Z7096,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R Z7280 u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z732 15),(R Z5084 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5978,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6658 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3721,Z7646,Z247⟩,⟨(R u84 Z1006 84),(R Z5330 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1891,(R Z6102 u82 82),Z1891,Z1891⟩,⟨(R u113 Z2952 113),Z6828,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4263 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1292,(R Z5503 u120 120),Z1292,Z1292⟩,⟨(R Z2210 u44 44),Z6236,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3127 63),Z6979,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z593,Z4956,Z593,Z593⟩,⟨(R u84 Z1422 84),(R Z5702 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7122,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7424,(R u1 Z104 1)⟩,⟨(R u79 Z752 79),Z5113,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1761 u102 102),Z6006,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2717 49),Z6707,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3761,Z7688,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R Z5351 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1947 u40 40) u54 54),Z6132,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨Z3002,Z6862,Z3002,Z3002⟩⟩,⟨⟨(R Z481 u42 42),(R Z4752 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1308,(R Z5542 u102 102),Z1308,Z1308⟩,⟨(R u108 Z2274 108),Z6282,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3183,Z7010,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z630 15),Z4981,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,Z5784,Z1478,Z1478⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R Z7173 u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3436,(R Z7226 u82 82),(R u1 Z8 1)⟩,⟨Z684,(R Z5027 u102 102),Z684,Z684⟩,⟨(R u32 Z1511 32),Z5853,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2540 113),Z6560,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3647,Z7467,(R Z167 u20 20)⟩,⟨(R u79 Z793 79),(R Z5157 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,Z6050,Z1818,Z1818⟩,⟨(R u63 Z2808 63),Z6740,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3843,(R Z7763 u110 110),(R u79 Z344 79)⟩,⟨(R u88 Z1162 88),(R (R Z5388 u86 86) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z6176 u82 82),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3068,(R (R Z6913 u82 82) u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z517 15),Z4906,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1364 u31 31),Z5579,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2314,Z6347,Z2314,Z2314⟩,⟨(R u127 Z3249 127),(R Z7050 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R (R Z7253 u82 82) u110 110),(R u65 Z34 65)⟩,⟨Z714,Z5053,Z714,Z714⟩,⟨(R (R Z1550 u86 86) u96 96),Z5954,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2596 49),Z6599,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3683,Z7611,(R u1 Z212 1)⟩,⟨(R Z939 u20 20),Z5188,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z1856 104),Z6078,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2912,Z6783,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z394 104),Z3883,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1273,(R Z5422 u102 102),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6210 u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3108,Z6959,Z3108,Z3108⟩⟩,⟨⟨Z565,(R Z4940 u86 86),Z565,Z565⟩,⟨Z1394,Z5639,Z1394,Z1394⟩,⟨Z2363,Z6438,Z2363,Z2363⟩,⟨(R u63 Z3266 63),Z7104,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z7296,(R u65 Z68 65)⟩,⟨(R u15 Z739 15),Z5089,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5983,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2655,Z6663,Z2655,Z2655⟩⟩,⟨⟨Z261,Z3735,Z7654,Z261⟩,⟨(R u84 Z1016 84),(R Z5335 u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1897,Z6108,Z1897,Z1897⟩,⟨(R u113 Z2958 113),Z6833,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4406,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1296,Z5509,Z1296,Z1296⟩,⟨(R u108 Z2217 108),Z6248,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3140 63),Z6986,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z602,Z4964,Z602,Z602⟩,⟨(R u84 Z1429 84),(R Z5756 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6479 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,Z7136,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R Z7430 u110 110),(R u65 Z118 65)⟩,⟨(R u79 Z757 79),(R Z5118 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,(R Z6016 u110 110),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6716,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z300,Z3765,Z7694,Z300⟩,⟨Z1081,(R Z5359 u86 86),Z1081,Z1081⟩,⟨Z1989,Z6138,Z1989,Z1989⟩,⟨(R u106 Z3007 106),(R Z6884 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4759 u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1320,(R Z5548 u120 120),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6298,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3201 u54 54),(R Z7023 u110 110),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),Z4987,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R Z5794 u102 102),Z1482,Z1482⟩,⟨(R u49 Z2520 49),Z6524,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3378,(R Z7178 u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R Z7230 u82 82),(R u1 Z18 1)⟩,⟨Z689,Z5034,Z689,Z689⟩,⟨(R u32 Z1515 32),(R Z5860 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2545 49),Z6570,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3661,Z7567,(R u84 Z179 84)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5162 u102 102) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1834,Z6056,Z1834,Z1834⟩,⟨(R u63 Z2820 63),(R Z6751 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z364,Z3854,Z7786,Z364⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R (R Z5405 u86 86) u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨Z2083,(R Z6188 u82 82),Z2083,Z2083⟩,⟨Z3080,Z6920,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z525 15),Z4911,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1371,(R Z5584 u120 120),Z1371,Z1371⟩,⟨Z2341,Z6408,Z2341,Z2341⟩,⟨(R u127 Z3253 127),Z7067,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R (R Z7261 u82 82) u110 110),(R u1 Z38 1)⟩,⟨(R Z721 u110 110),(R Z5074 u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5959,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6614 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3697,Z7631,(R u65 Z226 65)⟩,⟨(R u84 Z949 84),(R Z5313 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z6087 u110 110),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u49 Z2927 49),Z6792,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4059 u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1283,Z5441,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z6219 u82 82) u110 110),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3112,Z6965,Z3112,Z3112⟩⟩,⟨⟨Z577,(R Z4946 u86 86),Z577,Z577⟩,⟨(R u32 Z1400 32),Z5648,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2370 u42 42),Z6447,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3270 63),Z7109,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,Z7343,(R u1 Z89 1)⟩,⟨(R u79 Z744 79),Z5101,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R Z2671 u20 20),Z6672,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z268,Z3742,Z7661,Z268⟩,⟨Z1027,(R Z5339 u86 86),Z1027,Z1027⟩,⟨(R Z1920 u102 102),Z6118,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2986 u42 42),Z6840,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4607 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1300,Z5517,Z1300,Z1300⟩,⟨(R u108 Z2224 108),Z6256,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3154 127),Z6992,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4970 u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1443 u96 96),Z5763,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2478 u40 40),Z6490,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R Z7440 u110 110),(R u65 Z129 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z5129 u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1788,Z6027,Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6722,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7706,(R u15 Z309 15)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z5373 u86 86) u102 102),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u104 Z2004 104),Z6148,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3013,Z6891,Z3013,Z3013⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4790 u86 86) u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1327,(R Z5555 u102 102),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6310,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u118 Z3218 118),(R Z7033 u110 110),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4992,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,(R Z5807 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6536,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z7191 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7237 u82 82),(R u65 Z22 65)⟩,⟨Z694,(R Z5044 u120 120),Z694,Z694⟩,⟨Z1520,(R Z5869 u120 120),Z1520,Z1520⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6580,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u84 Z187 84),Z3668,(R Z7584 u110 110),(R u84 Z187 84)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5167,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1847,Z6063,Z1847,Z1847⟩,⟨(R u127 Z2852 127),(R Z6755 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3863,Z7807,(R (R Z379 u24 24) u40 40)⟩,⟨Z1241,(R Z5411 u86 86),Z1241,Z1241⟩,⟨(R Z2105 u42 42),(R Z6195 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3094 u44 44),(R Z6928 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4916,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1382,Z5611,Z1382,Z1382⟩,⟨Z2347,Z6414,Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z7074,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R (R Z7268 u82 82) u110 110),(R u1 Z42 1)⟩,⟨(R u15 Z727 15),(R (R Z5079 u86 86) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5966,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2624 113),Z6620,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3706,Z7640,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5325 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1873,Z6092,Z1873,Z1873⟩,⟨(R u113 Z2940 113),Z6819,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4169,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1288,(R Z5477 u102 102),Z1288,Z1288⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6224 u82 82),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u108 Z3116 108),Z6973,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4950 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1407 32),(R Z5676 u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2401,Z6454,Z2401,Z2401⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7117,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R Z7366 u110 110),(R u1 Z100 1)⟩,⟨(R u79 Z748 79),(R Z5106 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u42 42),Z5996,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2694 u120 120),(R Z6698 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z275,Z3756,Z7677,Z275⟩,⟨Z1048,(R Z5347 u86 86),Z1048,Z1048⟩,⟨Z1931,Z6127,Z1931,Z1931⟩,⟨(R Z2990 u42 42),Z6855,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z459,Z4737,Z459,Z459⟩,⟨Z1304,(R Z5523 u102 102),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6270,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3165 127),Z7000,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,Z4975,Z618,Z618⟩,⟨Z1464,Z5779,Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z6498,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R Z7159 u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z146,Z3633,Z7445,Z146⟩,⟨(R u15 Z765 15),Z5136,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1798,Z6032,Z1798,Z1798⟩,⟨(R u113 Z2745 113),Z6728,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,(R Z7719 u110 110),(R u15 Z320 15)⟩,⟨Z1129,(R (R Z5379 u86 86) u120 120),Z1129,Z1129⟩,⟨(R u104 Z2010 104),Z6158,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),Z6900,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4817 u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1336 u82 82),Z5564,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2288 108),Z6318,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3234 63),(R Z7040 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,Z5017,Z671,Z671⟩,⟨Z1497,(R (R Z5811 u102 102) u120 120),Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6546,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R Z7199 u82 82),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R Z7218 u82 82),(R u1 Z5 1)⟩,⟨Z680,(R Z5024 u102 102),Z680,Z680⟩,⟨(R u32 Z1503 32),Z5824,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2535 113),(R Z6556 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3642,Z7462,(R Z164 u20 20)⟩,⟨(R u79 Z786 79),(R Z5154 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,Z6040,Z1814,Z1814⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6736,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,Z7740,(R u79 Z340 79)⟩,⟨(R u88 Z1156 88),(R (R Z5385 u86 86) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2074 104),(R Z6170 u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3057 127),(R Z6907 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z506,(R Z4859 u102 102),Z506,Z506⟩,⟨Z1343,Z5575,Z1343,Z1343⟩,⟨Z2302,Z6339,Z2302,Z2302⟩,⟨(R u63 Z3244 63),(R Z7045 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7247 u82 82),(R u65 Z29 65)⟩,⟨Z708,Z5050,Z708,Z708⟩,⟨(R (R Z1547 u86 86) u96 96),Z5891,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),Z6591,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3679,Z7596,(R u1 Z201 1)⟩,⟨Z889,(R Z5184 u120 120),Z889,Z889⟩,⟨(R u108 Z1852 108),Z6070,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6778,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u88 Z391 88),Z3875,(R Z7850 u110 110),(R u88 Z391 88)⟩,⟨Z1260,(R (R Z5416 u86 86) u120 120),Z1260,Z1260⟩,⟨Z2135,(R Z6202 u82 82),Z2135,Z2135⟩,⟨(R u108 Z3105 108),Z6938,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4937 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R Z5623 u102 102),Z1390,Z1390⟩,⟨Z2357,Z6428,Z2357,Z2357⟩,⟨(R u127 Z3263 127),Z7097,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,(R (R Z7287 u82 82) u110 110),(R u65 Z63 65)⟩,⟨(R u15 Z734 15),(R (R Z5085 u86 86) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5979,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6659 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z251,Z3722,(R Z7648 u110 110),Z251⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5331 u86 86) u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1893,(R Z6103 u82 82),Z1893,Z1893⟩,⟨(R u113 Z2953 113),Z6829,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4267 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1293,Z5504,Z1293,Z1293⟩,⟨(R Z2212 u44 44),Z6242,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),Z6981,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4957 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1423,Z5703,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6470,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7124 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7425,(R u65 Z115 65)⟩,⟨(R u79 Z753 79),Z5114,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u49 Z2718 49),Z6708,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3762,Z7689,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z5353 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1948 u40 40) u54 54),Z6134,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u106 Z3003 106),(R Z6870 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z482 u42 42),Z4755,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1315,Z5543,Z1315,Z1315⟩,⟨(R u108 Z2275 108),Z6284,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3184,(R Z7012 u110 110),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z634 15),(R Z4982 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R Z5786 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2516 49),(R Z6518 u110 110),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3372,(R Z7175 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R Z7227 u82 82),(R u1 Z9 1)⟩,⟨Z685,(R Z5028 u102 102),Z685,Z685⟩,⟨(R u32 Z1512 32),Z5855,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2541,Z6566,Z2541,Z2541⟩⟩,⟨⟨(R u84 Z173 84),Z3649,(R Z7475 u110 110),(R u84 Z173 84)⟩,⟨(R Z810 u96 96),(R Z5159 u102 102),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1821,Z6052,Z1821,Z1821⟩,⟨(R u63 Z2811 63),(R Z6744 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R Z7765 u110 110),(R u79 Z346 79)⟩,⟨Z1168,(R (R Z5389 u86 86) u102 102),Z1168,Z1168⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z6182 u82 82),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨Z3071,(R Z6914 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),Z4907,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1366 u31 31),Z5580,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2318,Z6348,Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z7052 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z7254 u82 82),Z35⟩,⟨Z718,(R Z5054 u120 120),Z718,Z718⟩,⟨(R Z1551 u86 86),Z5955,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2597 49),Z6600,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,Z7622,(R u1 Z213 1)⟩,⟨(R Z940 u20 20),Z5189,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1857 104),Z6079,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2920 49),Z6784,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3884,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1274,Z5426,Z1274,Z1274⟩,⟨(R u106 Z2170 106),(R Z6211 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3109 108),Z6960,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z567,(R Z4942 u86 86),Z567,Z567⟩,⟨(R u32 Z1395 32),(R Z5640 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2364,Z6439,Z2364,Z2364⟩,⟨(R u63 Z3267 63),Z7106,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,Z7297,(R u65 Z70 65)⟩,⟨(R (R u15 Z741 15) u31 31),(R Z5093 u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5984,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,Z6664,Z2664,Z2664⟩⟩,⟨⟨Z262,Z3737,(R Z7656 u110 110),Z262⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5336 u86 86),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1912,Z6110,Z1912,Z1912⟩,⟨Z2965,(R Z6835 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4413,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1297,Z5511,Z1297,Z1297⟩,⟨(R u108 Z2218 108),Z6250,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3151 127),(R Z6988 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4966,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u84 Z1434 84),(R Z5757 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2454,(R Z6480 u110 110),Z2454,Z2454⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7431,(R u65 Z126 65)⟩,⟨Z758,(R Z5124 u120 120),Z758,Z758⟩,⟨Z1785,Z6018,Z1785,Z1785⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6719,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3773,Z7696,(R u15 Z302 15)⟩,⟨Z1082,(R (R Z5360 u86 86) u120 120),Z1082,Z1082⟩,⟨Z1990,Z6139,Z1990,Z1990⟩,⟨(R u106 Z3008 106),Z6885,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z486,Z4767,Z486,Z486⟩,⟨Z1321,Z5549,Z1321,Z1321⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6302,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u118 Z3208 118),Z7024,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4988 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,(R Z5802 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2521 49),Z6530,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3380,(R (R Z7184 u82 82) u110 110),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z7232 u82 82),(R u65 Z19 65)⟩,⟨Z690,Z5035,Z690,Z690⟩,⟨(R u32 Z1516 32),(R Z5863 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2549 49),Z6572,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3663,Z7577,(R u84 Z181 84)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6058,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2826 63),(R Z6752 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3858,(R Z7793 u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1235,(R Z5406 u86 86),Z1235,Z1235⟩,⟨Z2095,(R Z6190 u82 82),Z2095,Z2095⟩,⟨Z3082,Z6921,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z530 15),(R Z4912 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1376,Z5586,Z1376,Z1376⟩,⟨(R Z2342 u110 110),Z6410,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3254 127),Z7069,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7262 u82 82),(R u1 Z39 1)⟩,⟨(R Z722 u110 110),(R Z5075 u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5960,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6615 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3699,Z7633,(R u65 Z227 65)⟩,⟨(R u84 Z951 84),(R Z5314 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6088 u110 110),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u49 Z2929 49),(R Z6814 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,⟨Z1285,(R Z5464 u102 102),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6220 u82 82) u110 110),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3113 108),Z6970,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z579,(R Z4947 u86 86),Z579,Z579⟩,⟨(R u32 Z1401 32),(R Z5650 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2371 u42 42),Z6448,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7110,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,(R Z7349 u110 110),(R u1 Z90 1)⟩,⟨(R u79 Z745 79),Z5102,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1733 u42 42),Z5991,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u84 Z2682 84),(R Z6690 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z269,Z3745,(R Z7663 u110 110),Z269⟩,⟨Z1038,(R Z5340 u86 86),Z1038,Z1038⟩,⟨(R Z1922 u102 102),Z6120,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2987,Z6847,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z449 65),(R Z4711 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1301,(R Z5518 u120 120),Z1301,Z1301⟩,⟨(R u108 Z2225 108),Z6258,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3162 127),Z6995,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4971,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1447,Z5766,Z1447,Z1447⟩,⟨(R (R Z2479 u40 40) u44 44),Z6491,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3326,(R Z7148 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7441,(R u65 Z130 65)⟩,⟨(R u15 Z762 15),Z5130,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1789,Z6028,Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z6723,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3799,(R Z7708 u110 110),(R u15 Z315 15)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5374 u86 86),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u104 Z2006 104),(R Z6154 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨Z496,(R (R Z4796 u86 86) u120 120),Z496,Z496⟩,⟨Z1330,(R (R Z5556 u102 102) u120 120),Z1330,Z1330⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6312,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u118 Z3221 118),Z7035,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4993 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,(R (R Z5808 u102 102) u120 120),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6538,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z7192 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z7238 u82 82),(R u65 Z24 65)⟩,⟨Z695,Z5045,Z695,Z695⟩,⟨Z1532,(R Z5870 u120 120),Z1532,Z1532⟩,⟨(R u113 Z2569 113),(R Z6586 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z189,Z3670,Z7587,Z189⟩,⟨(R Z885 u20 20),Z5168,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1848,Z6064,Z1848,Z1848⟩,⟨(R Z2855 u120 120),(R Z6756 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u88 Z382 88),Z3864,(R Z7812 u110 110),(R u88 Z382 88)⟩,⟨Z1247,(R (R Z5412 u86 86) u120 120),Z1247,Z1247⟩,⟨(R Z2107 u42 42),(R Z6196 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3096 u44 44),Z6931,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4917,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1383,Z5613,Z1383,Z1383⟩,⟨Z2350,Z6416,Z2350,Z2350⟩,⟨(R u127 Z3258 127),(R Z7078 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R Z7269 u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z728 15),(R Z5080 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5968,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6626,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3716,Z7642,(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5326 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1879,Z6098,Z1879,Z1879⟩,⟨(R u113 Z2943 113),Z6820,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4255 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1289,(R Z5479 u102 102),Z1289,Z1289⟩,⟨Z2189,(R Z6230 u82 82),Z2189,Z2189⟩,⟨(R u108 Z3117 108),Z6974,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4951 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1410,(R Z5679 u102 102),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6455,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z7118,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,Z7411,(R u1 Z101 1)⟩,⟨(R u79 Z749 79),Z5109,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u42 42),Z5998,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2700,(R Z6699 u110 110),Z2700,Z2700⟩⟩,⟨⟨Z284,Z3758,(R Z7682 u110 110),Z284⟩,⟨Z1049,(R Z5348 u86 86),Z1049,Z1049⟩,⟨Z1933,Z6128,Z1933,Z1933⟩,⟨(R Z2991 u42 42),Z6857,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z462,Z4738,Z462,Z462⟩,⟨Z1305,Z5528,Z1305,Z1305⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6272,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3166 127),Z7003,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4976 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1465,(R Z5780 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6500,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R Z7167 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z150,Z3635,Z7450,Z150⟩,⟨(R u32 (R u15 Z766 15) 32),Z5137,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1809,(R Z6034 u82 82),Z1809,Z1809⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6730,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3826,Z7720,(R u79 Z328 79)⟩,⟨Z1141,(R Z5380 u86 86),Z1141,Z1141⟩,⟨Z2029,Z6159,Z2029,Z2029⟩,⟨(R u127 Z3045 127),(R Z6901 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4822,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1338 u82 82),Z5565,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2293 108),Z6326,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3235 63),(R Z7041 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z676,(R Z5018 u120 120),Z676,Z676⟩,⟨Z1499,(R Z5812 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6547,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,(R Z7201 u82 82),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R (R Z7223 u82 82) u110 110),(R u1 Z6 1)⟩,⟨Z682,(R Z5025 u102 102),Z682,Z682⟩,⟨(R u32 Z1504 32),Z5828,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2536 113),Z6558,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3644,(R Z7464 u110 110),(R Z165 u20 20)⟩,⟨(R u79 Z788 79),Z5155,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1815,Z6042,Z1815,Z1815⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),Z6737,(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,Z7745,(R u79 Z341 79)⟩,⟨(R u88 Z1158 88),(R (R Z5386 u86 86) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z6172 u82 82),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u127 Z3062 127),(R Z6909 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4894,Z512,Z512⟩,⟨Z1344,Z5577,Z1344,Z1344⟩,⟨Z2303,Z6340,Z2303,Z2303⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7047 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R Z7248 u82 82),(R u65 Z30 65)⟩,⟨Z709,(R Z5051 u120 120),Z709,Z709⟩,⟨(R (R Z1548 u86 86) u96 96),Z5915,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2594,Z6592,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R Z7601 u110 110),(R u1 Z206 1)⟩,⟨Z917,Z5185,Z917,Z917⟩,⟨(R u108 Z1853 108),Z6071,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6781,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3880,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1262,Z5418,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6203 u82 82),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3106,(R Z6942 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z557 79),(R Z4938 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,Z5627,Z1392,Z1392⟩,⟨Z2358,(R Z6434 u110 110),Z2358,Z2358⟩,⟨Z3264,Z7098,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R (R Z7289 u82 82) u110 110),(R u65 Z65 65)⟩,⟨(R u15 Z735 15),(R Z5086 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5980,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z6660 u110 110),Z2647,Z2647⟩⟩,⟨⟨Z256,Z3724,Z7649,Z256⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5332 u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1894,(R Z6104 u82 82),Z1894,Z1894⟩,⟨(R u113 Z2955 113),Z6830,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4302 u86 86) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1294,Z5505,Z1294,Z1294⟩,⟨(R Z2214 u44 44),Z6244,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),Z6982,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4958,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1424,(R Z5753 u102 102),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,Z7125,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7426,(R u65 Z116 65)⟩,⟨(R u79 Z754 79),Z5115,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,(R Z6014 u110 110),Z1770,Z1770⟩,⟨(R u49 Z2719 49),Z6713,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3763,Z7691,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R (R Z5354 u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1950 u40 40) u54 54),Z6135,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3004,(R Z6880 u110 110),Z3004,Z3004⟩⟩,⟨⟨(R Z483 u42 42),Z4756,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1317,Z5546,Z1317,Z1317⟩,⟨(R u108 Z2277 108),Z6290,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3189,Z7013,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z645 79),Z4983,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,(R Z5791 u102 102),Z1480,Z1480⟩,⟨(R u49 Z2517 49),(R Z6520 u110 110),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3375,(R Z7176 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,(R Z7228 u82 82),(R u1 Z12 1)⟩,⟨Z686,Z5030,Z686,Z686⟩,⟨(R u32 Z1513 32),Z5856,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2543 49),Z6567,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3651,Z7476,(R u84 Z175 84)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1822,Z6054,Z1822,Z1822⟩,⟨(R u63 Z2814 63),Z6747,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3848,Z7767,Z353⟩,⟨Z1181,(R Z5393 u86 86),Z1181,Z1181⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6184 u82 82),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3073,(R Z6916 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z519 15),Z4908,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1369,(R Z5581 u120 120),Z1369,Z1369⟩,⟨Z2319,Z6402,Z2319,Z2319⟩,⟨(R u127 Z3251 127),Z7057,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7256 u82 82),(R u1 Z36 1)⟩,⟨(R Z719 u110 110),Z5056,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5956,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2598 49),Z6607,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R Z7627 u110 110),(R u65 Z221 65)⟩,⟨(R Z941 u20 20),(R Z5190 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1858 108),Z6080,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2921 49),Z6785,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3885,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1280,Z5427,Z1280,Z1280⟩,⟨(R u106 Z2171 106),(R Z6212 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3110,Z6961,Z3110,Z3110⟩⟩,⟨⟨Z573,(R (R Z4943 u86 86) u102 102),Z573,Z573⟩,⟨Z1397,Z5643,Z1397,Z1397⟩,⟨Z2368,Z6440,Z2368,Z2368⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7107,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3555,Z7299,(R Z87 u82 82)⟩,⟨(R u79 Z742 79),Z5094,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5986,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),Z6670,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z263,Z3739,Z7657,Z263⟩,⟨Z1023,(R (R Z5337 u86 86) u120 120),Z1023,Z1023⟩,⟨(R Z1918 u102 102),Z6111,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2969,Z6836,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z441 65),Z4415,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1298,(R Z5512 u102 102),Z1298,Z1298⟩,⟨(R u108 Z2219 108),Z6252,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3152 127),Z6989,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z605,Z4967,Z605,Z605⟩,⟨(R u84 Z1435 84),(R (R Z5758 u102 102) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2470,Z6482,Z2470,Z2470⟩,⟨Z3323,(R Z7141 u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7433,(R u65 Z127 65)⟩,⟨(R u15 Z759 15),Z5125,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1786,Z6020,Z1786,Z1786⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6720,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3774,(R Z7701 u110 110),(R u15 Z305 15)⟩,⟨Z1084,(R Z5361 u86 86),Z1084,Z1084⟩,⟨(R Z2001 u40 40),Z6140,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3009,Z6889,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z489 106),(R Z4786 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1324,(R Z5551 u102 102),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6304,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u118 Z3212 118),Z7026,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4989,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,(R Z5803 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2522 49),Z6534,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3392,(R Z7189 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R (R Z7234 u82 82) u110 110),(R u65 Z20 65)⟩,⟨Z691,Z5042,Z691,Z691⟩,⟨Z1517,Z5864,Z1517,Z1517⟩,⟨(R u49 Z2550 49),Z6578,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3665,Z7578,(R u84 Z183 84)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1845 104),Z6060,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2846 127),(R Z6753 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3860,Z7795,(R (R Z377 u24 24) u40 40)⟩,⟨Z1236,(R Z5408 u86 86),Z1236,Z1236⟩,⟨Z2096,(R Z6192 u82 82),Z2096,Z2096⟩,⟨Z3086,Z6922,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4913,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1377,Z5588,Z1377,Z1377⟩,⟨(R Z2344 u110 110),Z6411,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3255 127),Z7070,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z7264 u82 82),(R u1 Z40 1)⟩,⟨(R Z723 u110 110),(R Z5076 u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u32 Z1625 32),(R Z5962 u82 82),(R u32 Z1625 32),(R u32 Z1625 32)⟩,⟨(R u113 Z2622 113),(R Z6616 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3701,Z7634,(R u65 Z232 65)⟩,⟨(R u84 Z952 84),(R Z5315 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1863 104),Z6090,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2930 49),Z6817,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1286,Z5471,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6222 u82 82),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3114 108),Z6971,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z582,(R Z4948 u86 86),Z582,Z582⟩,⟨Z1404,(R Z5663 u102 102),Z1404,Z1404⟩,⟨(R Z2373 u42 42),Z6450,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3272 63),(R Z7114 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,Z7354,(R u1 Z91 1)⟩,⟨(R u79 Z746 79),Z5103,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1734 u42 42),Z5992,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u84 Z2688 84),(R Z6691 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z270,Z3746,Z7666,Z270⟩,⟨Z1044,(R Z5342 u86 86),Z1044,Z1044⟩,⟨Z1923,Z6122,Z1923,Z1923⟩,⟨(R Z2988 u42 42),Z6848,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4733,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1302,Z5519,Z1302,Z1302⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z6997 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4973,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1452,Z5774,Z1452,Z1452⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6494,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3327,Z7149,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7443,Z139⟩,⟨(R u15 Z763 15),Z5134,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1791,Z6030,Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6725,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3800,Z7709,(R u15 Z317 15)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5377 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u104 Z2007 104),(R Z6155 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R Z6897 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z497,(R Z4797 u86 86),Z497,Z497⟩,⟨Z1333,(R Z5557 u102 102),Z1333,Z1333⟩,⟨(R u108 Z2285 108),Z6314,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3226 u110 110),(R Z7037 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5012 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R Z5809 u102 102),Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6539,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7194 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7240 u82 82),(R u65 Z25 65)⟩,⟨Z702,Z5046,Z702,Z702⟩,⟨Z1533,Z5875,Z1533,Z1533⟩,⟨(R u113 Z2570 113),(R Z6587 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z194,Z3671,Z7588,Z194⟩,⟨(R Z886 u20 20),Z5178,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6066,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z6760 u82 82) u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u104 Z383 104),Z3866,Z7816,(R u104 Z383 104)⟩,⟨Z1256,(R Z5413 u86 86),Z1256,Z1256⟩,⟨(R Z2108 u42 42),(R Z6198 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3099,Z6934,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),(R Z4918 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1387,Z5615,Z1387,Z1387⟩,⟨Z2351,Z6418,Z2351,Z2351⟩,⟨(R u127 Z3259 127),Z7081,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z7271 u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z730 15),(R Z5082 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5970,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6627,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,Z7643,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5327 u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1885,Z6099,Z1885,Z1885⟩,⟨(R u113 Z2946 113),(R Z6825 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4257 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1290,Z5484,Z1290,Z1290⟩,⟨Z2203,(R Z6231 u82 82),Z2203,Z2203⟩,⟨Z3119,Z6976,Z3119,Z3119⟩⟩,⟨⟨(R Z590 u44 44),Z4952,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1413 32),Z5683,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6456,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7119,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,Z7422,(R u1 Z102 1)⟩,⟨(R u79 Z750 79),Z5110,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1753 106),Z5999,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2712 49),(R Z6700 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3759,(R Z7684 u110 110),(R Z294 u86 86)⟩,⟨Z1063,(R (R Z5349 u86 86) u120 120),Z1063,Z1063⟩,⟨Z1942,Z6130,Z1942,Z1942⟩,⟨Z2992,(R Z6859 u110 110),Z2992,Z2992⟩⟩,⟨⟨Z471,(R Z4742 u102 102),Z471,Z471⟩,⟨Z1306,Z5530,Z1306,Z1306⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6278 u110 110),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3175,(R Z7005 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4977,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u31 31),Z5781,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2511 49),Z6504,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3353,(R Z7169 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z154,Z3637,Z7452,Z154⟩,⟨(R u15 Z767 15),(R Z5148 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1810,(R Z6035 u82 82),Z1810,Z1810⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z6731 u82 82),(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3828,(R Z7727 u110 110),(R u79 Z331 79)⟩,⟨Z1142,(R Z5381 u86 86),Z1142,Z1142⟩,⟨(R u104 Z2061 104),Z6160,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3049 127),(R Z6904 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4824,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1339 u82 82),Z5572,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2295,(R Z6334 u110 110),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z7042 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z677,Z5019,Z677,Z677⟩,⟨Z1500,(R Z5813 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6548,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7215 u82 82),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30957 ok30957)
