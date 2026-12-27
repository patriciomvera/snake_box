import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s34897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 765702099425329172) (lf 57349)) (node (lf 1564833) (lf 1080983770423492698) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 900818886352961588) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 860288695038050342) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205138888510980100) (lf 3424599) (lf 6789167521225479897124) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 10201333784) (lf 12416508041) (lf 12416508041)) (node (lf 8043708269824413548682) (lf 1117010363385823296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952557) (lf 105015977476156) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 107212852977692) (lf 8707691958588081111082) (lf 1187857)) (node (lf 8929061900174174208146) (lf 7527082315773431414812) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650839) (lf 860278797419986952) (lf 16577650839) (lf 16577650839)) (node (lf 8255332411) (lf 127556167565416) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330428900450345598996) (lf 1335392) (lf 8707773033276978577468) (lf 10330428900450345598996)) (node (lf 12416639157) (lf 16643981376) (lf 12416639157) (lf 12416639157)) (node (lf 1892515) (lf 122606552645652) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 891787497708224520) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597575) (lf 3506487) (lf 828755793682972692) (lf 1597575)) (node (lf 2214797329) (lf 95667175669776) (lf 2214797329) (lf 2214797329)) (node (lf 56630151028807) (lf 1080962874132398132) (lf 56630151028807) (lf 56630151028807)) (node (lf 110016824881924623630630988) (lf 105014501474342) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2885902347) (lf 3162467) (lf 8707691955289546227748) (lf 2885902347)) (node (lf 102816082649227) (lf 9150395792063801491480) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758980237) (lf 1117002666804510792) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867123) (lf 111055641018431) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1319057) (lf 10939990040) (lf 828760195756130354) (lf 1319057)) (node (lf 31339638464533) (lf 963856088607408156) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626072694811) (lf 909801897895477256) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 801715503818244104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107127827) (lf 1080971124630487086) (lf 127551134302276) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 13825212494) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 108858027065364) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 738667307118788620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1062950674377408532) (lf 4630814725)) (node (lf 1368227) (lf 810727102059282448) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 927841585239539766) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211023) (lf 1004403883919212594) (lf 7584211023) (lf 7584211023))) (node (node (lf 42332338626565) (lf 3285391) (lf 8707773020082839044132) (lf 42332338626565)) (node (lf 11745452199) (lf 8043699234030272217112) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 9298276019115222040654) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465157) (lf 900827138327379996) (lf 1062947376379822130) (lf 29139004465157)) (node (lf 103366442524836) (lf 109963242962996) (lf 103366442524836) (lf 103366442524836)) (node (lf 138553096503452) (lf 122604941901836) (lf 138553096503452) (lf 138553096503452)) (node (lf 1007727) (lf 738665113464373256) (lf 1007727) (lf 1007727))) (node (node (lf 15944730714125) (lf 963877534855512118) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 7600869301964008489006) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 1004396186398179364) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 8560027917512914272268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 1044943972181000212) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 702645109048705048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829174317131) (lf 927851479636181056) (lf 58829174317131) (lf 58829174317131)) (node (lf 8855513644349823500462) (lf 105015709040696) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973579) (lf 3449251) (lf 891803990382641190) (lf 1140973579)) (node (lf 63225610018867) (lf 102265050841116) (lf 63225610018867) (lf 63225610018867)) (node (lf 131955221397648) (lf 105015306608690) (lf 131955221397648) (lf 131955221397648)) (node (lf 113643749955258445950943288) (lf 1044957722653294666) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 12483584058) (lf 8560199078488010473528) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 891789698409218060) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 801715508247674888) (lf 1958111) (lf 1958111))) (node (node (lf 12684894365) (lf 927853678659469347) (lf 12684894365) (lf 12684894365)) (node (lf 138551150198940) (lf 9150512897748741242926) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196222757368004680) (lf 105014366978084) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 8707691942095406694412) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 90164517175316) (lf 155655)) (node (lf 1564827) (lf 1135039060579942512) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 981883680853590068) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 105014501081126) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004103) (lf 3359067) (lf 765702104391434276) (lf 13490004103)) (node (lf 12416491657) (lf 6641611576436974796824) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 131948912312384) (lf 1679437) (lf 1679437)) (node (lf 2105585) (lf 909832140706365500) (lf 2105585) (lf 2105585))) (node (node (lf 1224988445433233416) (lf 112163272884259) (lf 909820588183814186) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 7379517370382741323804) (lf 31339638579237) (lf 31339638579237)) (node (lf 2040023) (lf 860285394489851912) (lf 2040023) (lf 2040023)) (node (lf 16980599019) (lf 129750157590623) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893321) (lf 16107724912) (lf 1062952873937961020) (lf 10268893321)) (node (lf 16711622839) (lf 117661166649416) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 122606955347988) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 1062924286098440200) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3391803) (lf 828760191729549332) (lf 1597587)) (node (lf 6509830161) (lf 9664200720) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 7527109351664846848054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091627) (lf 1004403883382341674) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3342691) (lf 8707709969688055742500) (lf 10403029131)) (node (lf 1053944579064422562) (lf 8855256894083166552088) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15906480269) (lf 963882476886474828) (lf 15906480269) (lf 15906480269)) (node (lf 13724936103172250681396) (lf 12818464836) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 846774594265645106) (lf 3422724115)) (node (lf 64325524299813) (lf 102266258800686) (lf 64325524299813) (lf 64325524299813)) (node (lf 12765696389844702937114) (lf 122604673974280) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599021) (lf 891787497707831304) (lf 16980599021) (lf 16980599021))) (node (node (lf 85232590957988797898440714) (lf 900827139937992756) (lf 909835984165224518) (lf 85232590957988797898440714)) (node (lf 103916399583387) (lf 131955757547606) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676901) (lf 12818464788) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 846753699786293260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 90169349832837) (lf 3260741) (lf 909830483788398612) (lf 90169349832837)) (node (lf 1315079680977813508) (lf 837748701971038224) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1477237857281687620) (lf 1135007169977778230) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7449927727) (lf 1004411580500721714) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 7453250308979743342630) (lf 9887797105876965343236)) (node (lf 16040452263) (lf 927825092565123096) (lf 16040452263) (lf 16040452263)) (node (lf 16174932173) (lf 1135024762163822678) (lf 16174932173) (lf 16174932173)) (node (lf 16577880247) (lf 122608834723910) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836929063844724740) (lf 981891931620196380) (lf 8560136028093227171896) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 131953475846196) (lf 31339772698647) (lf 31339772698647)) (node (lf 778327) (lf 860278797688422412) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 747672310437429256) (lf 2105595) (lf 2105595))) (node (node (lf 33537319477269) (lf 1116999922186387510) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 9150404811357684154414) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 1004403882979688484) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 6936723446222775697420) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 111058459639828) (lf 11208417415)) (node (lf 15503581351) (lf 8855139800492854706200) (lf 15503581351) (lf 15503581351)) (node (lf 50033081278475) (lf 1135017065582231616) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 1004411580903374904) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723147) (lf 3219847) (lf 91267250290726) (lf 5301723147)) (node (lf 63225878437907) (lf 113260167282716) (lf 63225878437907) (lf 63225878437907)) (node (lf 63227757748243) (lf 127558314950719) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905775456441) (lf 111058459811914) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 1335360) (lf 8707908139066776682552) (lf 14429642899)) (node (lf 1515577) (lf 113262180548666) (lf 1515577) (lf 1515577)) (node (lf 843811) (lf 105012756365324) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 7453313342881852227592) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 112156629106755) (lf 270351) (lf 270351)) (node (lf 532543) (lf 1135002771931267118) (lf 532543) (lf 532543)) (node (lf 16712016101) (lf 1044940127917113380) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 8560136003903971360780) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 90167738400788) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 6715299469142098378768) (lf 1826967) (lf 1826967)) (node (lf 42336097181701) (lf 1135006070465888308) (lf 42336097181701) (lf 42336097181701)) (node (lf 9224444023324234301610) (lf 1004411579695415334) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490135177) (lf 3318163) (lf 7305712384087305895972) (lf 13490135177)) (node (lf 1908873) (lf 9150368770466037219352) (lf 1908873) (lf 1908873)) (node (lf 59928551661581) (lf 1135039055815114816) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 1044940129527726140) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 10939924496) (lf 8560199070791429079082) (lf 9731956873)) (node (lf 33538661834773) (lf 963856087936139292) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040009) (lf 860290892048072712) (lf 2040009) (lf 2040009)) (node (lf 16846250203) (lf 6789032397843495747592) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416393353) (lf 16912769148) (lf 1062958370958917700) (lf 12416393353)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 105015708942356) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 8707754990291166740488) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 1044932977064558612) (lf 1409359877)) (node (lf 10805780625) (lf 117657408552976) (lf 10805780625) (lf 10805780625)) (node (lf 118211393167559) (lf 100062001102902) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 891817740988891178) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 3309929) (lf 90165456961572) (lf 13624270987)) (node (lf 1433647) (lf 918817891968090136) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1117004865827766348) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 127550328922180) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 10469269532) (lf 1044932977064706098) (lf 5570453523)) (node (lf 101716973740197) (lf 113261375242286) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794253) (lf 1062954524547579912) (lf 1794253) (lf 1794253)) (node (lf 141304224653501) (lf 6567779555349635563528) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 981891933230809140) (lf 1044946171204354122) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 16107044960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 127558314950676) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 1062926485121302540) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 108856349327380) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 1116971880478670864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012103) (lf 1116994970222854202) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 1044940128856637490) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093893) (lf 3178869) (lf 6936804525309719674918) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 1080947480969609240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174932113) (lf 9298276025712291807322) (lf 16174932113) (lf 16174932113)) (node (lf 9150697582724241866934) (lf 1062958370959122502) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677910035) (lf 11678277678) (lf 909828284765208632) (lf 1677910035)) (node (lf 93696104730988573316399126) (lf 12214337590) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827023) (lf 860285394758287372) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 7305676339897124077576) (lf 2105535) (lf 2105535))) (node (node (lf 10478020867438799962132) (lf 6442999872) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11658900736126696718364) (lf 927837185984954414) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1908841) (lf 90166329376804) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 801717704049704972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3539279) (lf 6272640672762163413028) (lf 1122313)) (node (lf 8486322024707295297670) (lf 100065759117336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 1117004865827602496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 122607895199800) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956871) (lf 3506557) (lf 6936777505910978658346) (lf 9731956871)) (node (lf 100617462112403) (lf 136349911810076) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668770955282) (lf 630578720997998600) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249018041) (lf 129755190755410) (lf 17249018041) (lf 17249018041))) (node (node (lf 7896026202252887867526) (lf 13423370312) (lf 909830483788464188) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 138550948364346) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 1044912086343999500) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 828737106011947016) (lf 8658034801) (lf 8658034801))) (node (node (lf 516123) (lf 1135019264605519907) (lf 516123) (lf 516123)) (node (lf 1564859) (lf 7527091336166825705524) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 1062972118612672548) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 76973599129612) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 91264028819476) (lf 1597573)) (node (lf 2214830105) (lf 85771570872336) (lf 2214830105) (lf 2214830105)) (node (lf 11953940559313576148996) (lf 918833286473154612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792478797) (lf 1044940128051331110) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885787659) (lf 3473761) (lf 6936804524210208047140) (lf 2885787659)) (node (lf 58827026554891) (lf 7527082313574408159256) (lf 58827026554891) (lf 58827026554891)) (node (lf 1679563) (lf 9150503904843137646664) (lf 1679563) (lf 1679563)) (node (lf 8255332403) (lf 122608163913788) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 878301992559493136) (lf 8707908131370195288106) (lf 10805715085)) (node (lf 64324987412501) (lf 9298059818845317169180) (lf 64324987412501) (lf 64324987412501)) (node (lf 136353804779672) (lf 122604673859592) (lf 136353804779672) (lf 136353804779672)) (node (lf 2072701) (lf 7453115184498247565320) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 918841538044854318) (lf 111058459639876) (lf 1946378251)) (node (lf 32439015923739) (lf 131955086458956) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 12818350100) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1044909887320637448) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 101159633616916) (lf 2483134469)) (node (lf 319523) (lf 136349106503696) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 9150485880549023481910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399366860) (lf 1062954526829281322) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 8560181053094384680996) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 1080947480969347096) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339913230) (lf 981897974907617358) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896951) (lf 129757338239044) (lf 7986896951) (lf 7986896951))) (node (node (lf 29138736029715) (lf 878297595318222876) (lf 891810590539431986) (lf 29138736029715)) (node (lf 846777897163571364) (lf 138550143057966) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 2072781) (lf 74774576095240) (lf 2072781) (lf 2072781)) (node (lf 1056891) (lf 7305649318299359805448) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 107214598045750) (lf 1062977062656868434) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 138554572243056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 14966226964) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 6789140486433576091660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 129749620391956) (lf 4764917767)) (node (lf 1368103) (lf 981863890047156240) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 8043699252721969889338) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 122607492825138) (lf 16040943791) (lf 16040943791))) (node (node (lf 918820095555379338) (lf 3342709) (lf 8707691956389057855526) (lf 918820095555379338)) (node (lf 1974417) (lf 9298275989428408090648) (lf 1974417) (lf 1974417)) (node (lf 131955221430472) (lf 12818571284) (lf 131955221430472) (lf 131955221430472)) (node (lf 66528440295481) (lf 122608835002438) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691175955) (lf 12080144436) (lf 101162854940728) (lf 3691175955)) (node (lf 135801968418983) (lf 117659958689846) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 105012756250636) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 6936777487219280986120) (lf 2056383) (lf 2056383))) (node (node (lf 10537361549) (lf 981894683016511560) (lf 10537361549) (lf 10537361549)) (node (lf 139100905971869) (lf 1135002771931004974) (lf 139100905971869) (lf 139100905971869)) (node (lf 66528037642313) (lf 1004411579561197604) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 7305739392490930634764) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852209157) (lf 3277139) (lf 7305658340891777351716) (lf 40133852209157)) (node (lf 15637733541) (lf 112160387203096) (lf 15637733541) (lf 15637733541)) (node (lf 113813212455051) (lf 1117005965339246656) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974511) (lf 1062972119954849848) (lf 1974511) (lf 1974511))) (node (node (lf 11745222791) (lf 3408255) (lf 6936804527508742930474) (lf 11745222791)) (node (lf 133603213631667) (lf 783712103512260636) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672278) (lf 122604673466376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 1062977062656868415) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143619751945) (lf 14362632278) (lf 103361878196284) (lf 18143619751945)) (node (lf 66524816023605) (lf 14362001472) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 105012756643852) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 846751502239760392) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 837768491032854580) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960523) (lf 860280998456541222) (lf 7449960523) (lf 7449960523)) (node (lf 3227943) (lf 8707908114877520871436) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 801730896981164052) (lf 90117)) (node (lf 1826977) (lf 1135026965952036954) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 918833285130879028) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1004403883113906214) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143286557491204) (lf 3473751) (lf 765702101170208804) (lf 9740205143286557491204)) (node (lf 1515685) (lf 131951596797976) (lf 1515685) (lf 1515685)) (node (lf 8634004080183119200394) (lf 1135024762163740736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974509) (lf 103360468910140) (lf 1974509) (lf 1974509))) (node (node (lf 9346855575561) (lf 1335363) (lf 828755797709619242) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 810733701276532764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 747672311309844488) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255266875) (lf 127551134302303) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330428896601853558792) (lf 786499) (lf 1044938474622959676) (lf 10330428896601853558792)) (node (lf 101717107974297) (lf 16912449600) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 105014500835348) (lf 1990891) (lf 1990891)) (node (lf 141304157634800) (lf 909801896486141960) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1204363) (lf 3522871) (lf 93463052107796) (lf 1204363)) (node (lf 4362346521) (lf 98965710602256) (lf 4362346521) (lf 4362346521)) (node (lf 43435608825863) (lf 1135006070466150452) (lf 43435608825863) (lf 43435608825863)) (node (lf 13429788193594314408036) (lf 122606687518758) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033385995) (lf 3228003) (lf 828752499174735908) (lf 5033385995)) (node (lf 129205167055019) (lf 819738699360550936) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871693) (lf 1135017065582428232) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867109) (lf 111063492804676) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 10201096216) (lf 846774591044419634) (lf 1204243)) (node (lf 64325255864357) (lf 1134992876326617116) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696389844703002698) (lf 1004413776705437704) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14020102025499227619436) (lf 828737101985120264) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959644171) (lf 1135014320159031342) (lf 129750157590596) (lf 3959644171)) (node (lf 103916399648939) (lf 136353267253326) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 122608834625556) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 747674506507747340) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 101162854842388) (lf 9463472261)) (node (lf 1400995) (lf 9297969740255699828752) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 963870382258569270) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 860290894866645042) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143965709) (lf 3375473) (lf 8707908128071660404772) (lf 42333143965709)) (node (lf 11745452175) (lf 918817893310365720) (lf 11745452175) (lf 11745452175)) (node (lf 13893165199) (lf 981902372954128470) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 1004413780866187334) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 918820090991108124) (lf 846777889579302968) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 112162266251316) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 860277698176778252) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 6789149491433807593480) (lf 974959) (lf 974959))) (node (node (lf 33537051025429) (lf 981891933365026870) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504349) (lf 810743596881182766) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 860285396368900132) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 8707601870102859120652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 108859436351508) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 7379400274593406222360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 981894675969933376) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 101161445654584) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3506553) (lf 909818389160558630) (lf 3154255887)) (node (lf 63225878454323) (lf 10469507100) (lf 63225878454323) (lf 63225878454323)) (node (lf 131955087179920) (lf 122607895044152) (lf 131955087179920) (lf 131955087179920)) (node (lf 13872528070710259515448) (lf 1062960575552520266) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282175639) (lf 12482797626) (lf 8707773031077955321912) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 12482773050) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 1004411577950584844) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 6936804508817045258248) (lf 1958079) (lf 1958079))) (node (node (lf 12684861581) (lf 927853686511222860) (lf 12684861581) (lf 12684861581)) (node (lf 1135011022429913244) (lf 963865984212058158) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282196226605860044872) (lf 90166329491492) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473695) (lf 828739305035202572) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286727) (lf 3359023) (lf 891802890870751252) (lf 286727)) (node (lf 1826971) (lf 5756068777307456864272) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 98962489475124) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 91265841004582) (lf 16846250187) (lf 16846250187))) (node (node (lf 10268778629) (lf 3391835) (lf 6789203550022498926628) (lf 10268778629)) (node (lf 15637717129) (lf 6715398552731947221016) (lf 15637717129) (lf 15637717129)) (node (lf 59928551710789) (lf 136347495694400) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 909830485197799484) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784716) (lf 117660831105059) (lf 1044928579018194986) (lf 1224996691971784716)) (node (lf 31339638579221) (lf 7379535384781250838556) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761433) (lf 828737102455177224) (lf 1761433) (lf 1761433)) (node (lf 16980598971) (lf 630578715964833800) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393367) (lf 16644333688) (lf 909835981346619460) (lf 12416393367)) (node (lf 12416622745) (lf 13422559304) (lf 12416622745) (lf 12416622745)) (node (lf 1990819) (lf 105015306240020) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 74774575874056) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 846774590507466772) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 109960827043856) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 900819985864589366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639757) (lf 860290894329774122) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476770955) (lf 3178857) (lf 846766897684250660) (lf 11476770955)) (node (lf 1053937981793255562) (lf 9150404799263056248856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906480269) (lf 9150548943038434689100) (lf 15906480269) (lf 15906480269)) (node (lf 13724918087124272316468) (lf 6376013892) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570207763) (lf 107212584779800) (lf 891810587452407858) (lf 5570207763)) (node (lf 64325524299797) (lf 11677466670) (lf 64325524299797) (lf 64325524299797)) (node (lf 16846119115) (lf 1044940126038065160) (lf 16846119115) (lf 16846119115)) (node (lf 139105067180221) (lf 1044909887320129544) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361555) (lf 918841538447507508) (lf 8707908146763358076998) (lf 10537361555)) (node (lf 138001394393259) (lf 136353804124246) (lf 138001394393259) (lf 138001394393259)) (node (lf 129757943210148) (lf 6376013844) (lf 129757943210148) (lf 129757943210148)) (node (lf 3260685) (lf 76970377510924) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1044938474622779412) (lf 1105927)) (node (lf 1315106070263537698) (lf 918813493921579024) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1646791) (lf 9150666024534118629430) (lf 1646791) (lf 1646791)) (node (lf 7449731119) (lf 909832140035276850) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474035109892) (lf 3482023) (lf 6936777503711955402790) (lf 9887797112474035109892)) (node (lf 16040452239) (lf 9298086838244058185752) (lf 16040452239) (lf 16040452239)) (node (lf 13893214353) (lf 1080983764853325914) (lf 13893214353) (lf 13893214353)) (node (lf 16577781975) (lf 1044943978019749958) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 107212853477404) (lf 8707709980683172020280) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 136351522422836) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 747674510333100044) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 747672312719130632) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 9297978763947629002798) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 860290893927120932) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 747674511742386188) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 1062977062656868372) (lf 13355901063)) (node (lf 12282290311) (lf 9297861658262689251352) (lf 12282290311) (lf 12282290311)) (node (lf 58829979607051) (lf 927853678659469376) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323242088) (lf 909832140437930040) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3375485) (lf 8560181054193896308774) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 117658213859356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026183699) (lf 127556167467103) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130745) (lf 127556167467090) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159239) (lf 548928) (lf 1044936276405190712) (lf 12282159239)) (node (lf 35737953558581) (lf 12483035194) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 76972189958156) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 828737103730245640) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 112163273048140) (lf 778273) (lf 778273)) (node (lf 516155) (lf 6863008549512073887796) (lf 516155) (lf 516155)) (node (lf 16712081641) (lf 1044957720103157796) (lf 16712081641) (lf 16712081641)) (node (lf 3195173) (lf 8707709956493916209164) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 801731996492808212) (lf 1106053)) (node (lf 1564815) (lf 684626312492679184) (lf 1564815) (lf 1564815)) (node (lf 11953940561512800755778) (lf 7896107282434980642868) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1941613) (lf 1004413778718703654) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 8560090981101837107236) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 6715425574329711493144) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1495254455082893380) (lf 8043699260418551283784) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7852679219) (lf 1044957721713770556) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187983) (lf 13087408144) (lf 8707773023381373927466) (lf 1187983)) (node (lf 64325524299827) (lf 85768349941788) (lf 64325524299827) (lf 64325524299827)) (node (lf 1646745) (lf 1004406080123928584) (lf 1646745) (lf 1646745)) (node (lf 16846250171) (lf 6936606350433440595976) (lf 16846250171) (lf 16846250171))) (node (node (lf 828750302635278472) (lf 16913031292) (lf 108859436351556) (lf 828750302635278472)) (node (lf 33539064487979) (lf 113263388508236) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 122607894986772) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 891787500795248648) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 1062947375842476052) (lf 2483101701)) (node (lf 88521156264080) (lf 119856431841296) (lf 88521156264080) (lf 88521156264080)) (node (lf 113812943986823) (lf 1080963973643763766) (lf 113812943986823) (lf 113812943986823)) (node (lf 1080994218402152652) (lf 909832139498405930) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11476885643) (lf 3342697) (lf 1044925280483311652) (lf 11476885643)) (node (lf 25841409253391) (lf 927825091357048856) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 1135019264605683788) (lf 61028197556239) (lf 61028197556239)) (node (lf 8121147507) (lf 127558314950724) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 10940022812) (lf 1062947375842623538) (lf 12013723795)) (node (lf 103915996995749) (lf 117659421818926) (lf 103915996995749) (lf 103915996995749)) (node (lf 2072795) (lf 1062924286098661384) (lf 2072795) (lf 2072795)) (node (lf 17249050813) (lf 6789140484234552836104) (lf 17249050813) (lf 17249050813))) (node (node (lf 12550627475) (lf 107214464090164) (lf 8707908148962381332554) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 16643981408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 129755190755348) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 76973598736396) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 111055641018388) (lf 4764803079)) (node (lf 12148056197) (lf 918813495263854608) (lf 12148056197) (lf 12148056197)) (node (lf 13490512009) (lf 1135009369000771642) (lf 13490512009) (lf 13490512009)) (node (lf 16175194319) (lf 1044957721042681906) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 3195253) (lf 828753595465138214) (lf 702640716170477700)) (node (lf 1433745) (lf 1116976278525444120) (lf 1433745) (lf 1433745)) (node (lf 16174915785) (lf 1117024657037197408) (lf 16174915785) (lf 16174915785)) (node (lf 2039929) (lf 1062972120894373958) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 11677491246) (lf 101160573239352) (lf 1677910023)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 193522637217886) (lf 860288693293219852) (lf 193522637217886) (lf 193522637217886)) (node (lf 2056439) (lf 7453250292487068925960) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799962124) (lf 136352529055808) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 103916399665309) (lf 95663954591790) (lf 103916399665309) (lf 103916399665309)) (node (lf 66528037642343) (lf 122606552907812) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 801717707270930444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 6567788577942053109796) (lf 13745036271623)) (node (lf 1368229) (lf 102264782405656) (lf 1368229) (lf 1368229)) (node (lf 99740291233316286277107722) (lf 1135019264605519936) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 1044940129259290680) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892722831) (lf 3539325) (lf 801734196724121642) (lf 13892722831)) (node (lf 133602945179827) (lf 138548935098396) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 1004379691844468744) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 129749620613202) (lf 16712016057) (lf 16712016057))) (node (node (lf 1253401) (lf 13691805772) (lf 103359596494908) (lf 1253401)) (node (lf 66524816023607) (lf 13422362688) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1044957718492545036) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 846751501300236296) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 981897981551394894) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 819754094670823476) (lf 1564855) (lf 1564855)) (node (lf 7449976939) (lf 105014367256612) (lf 7449976939) (lf 7449976939)) (node (lf 3326245) (lf 8560181039900245147660) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 1062940778772611092) (lf 1138823)) (node (lf 2214830097) (lf 6641530507245635469328) (lf 2214830097) (lf 2214830097)) (node (lf 11953940561512599404548) (lf 8855355988668131672116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930661) (lf 1044957720237375526) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3490145) (lf 828752495953510436) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 7600869289869380583448) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15906480331) (lf 927851480844189768) (lf 15906480331) (lf 15906480331)) (node (lf 7718199347) (lf 108864469516356) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 927848735286345744) (lf 6936804531906789441586) (lf 1187981)) (node (lf 33538930286629) (lf 918820092333621276) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 891817738707189768) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 8559919828922833928200) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 927848737299611694) (lf 127550328815684) (lf 3959660571)) (node (lf 67623924949035) (lf 136353133035596) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 6375899156) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 8707908112678497615880) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 891813885987192852) (lf 4630618117)) (node (lf 352291) (lf 138548129792016) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 918834385984782390) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 105014769909802) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3342701) (lf 8707755005684329529380) (lf 1155085)) (node (lf 11142328850567594852390) (lf 1116976278525181976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13893198023) (lf 1080977167783559246) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 12818743364) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496389) (lf 878300893853155356) (lf 909824989048946738) (lf 15944596496389)) (node (lf 103366442524850) (lf 100067638165556) (lf 103366442524850) (lf 103366442524850)) (node (lf 1679517) (lf 122604674252808) (lf 1679517) (lf 1679517)) (node (lf 1056879) (lf 738665111182671880) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 900827140072210486) (lf 1062977063193772136) (lf 14698373275)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 860278799299035172) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 6936714439023520940044) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 7785185300) (lf 4765048839)) (node (lf 30239724199943) (lf 1134986279256850448) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012041) (lf 1116994970223116346) (lf 15638012041) (lf 15638012041)) (node (lf 16040911055) (lf 860290895269298232) (lf 16040911055) (lf 16040911055))) (node (node (lf 918820095354028164) (lf 3252619) (lf 846767993974652966) (lf 918820095354028164)) (node (lf 16107552912) (lf 95667980976156) (lf 16107552912) (lf 16107552912)) (node (lf 113263389507728) (lf 122606552866852) (lf 113263389507728) (lf 113263389507728)) (node (lf 70926621122665) (lf 111057050419274) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838659603) (lf 13087703092) (lf 8560181064089500958776) (lf 5838659603)) (node (lf 135801968418967) (lf 12214599734) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585337444088922144) (lf 76972189843468) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 801715505026449416) (lf 2023663) (lf 2023663))) (node (node (lf 12684861595) (lf 109957605818403) (lf 12684861595) (lf 12684861595)) (node (lf 103916332548252) (lf 7527172397661583638574) (lf 103916332548252) (lf 103916332548252)) (node (lf 108807751488355205487820872) (lf 909832139095752740) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 7453313345080875483148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3293523) (lf 8560036937906308562980) (lf 40133852274697)) (node (lf 1515687) (lf 113259898847256) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 1135020364117164096) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 105015709433912) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706439) (lf 3441023) (lf 828755794488393770) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 6715425576528734748700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248573974) (lf 860277697908342792) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 1062977068226936936) (lf 8389615707) (lf 8389615707))) (node (node (lf 31338296188949) (lf 14362894422) (lf 8560181066288524214332) (lf 31338296188949)) (node (lf 66524279119897) (lf 14630469696) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925351) (lf 76973599350796) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 8560136001704948105224) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 981902379597906006) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 7379535397975390371892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266891) (lf 1004396186532397094) (lf 8255266891) (lf 8255266891)) (node (lf 3260711) (lf 1044912087149379596) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 828752495148040212) (lf 155653)) (node (lf 1269911) (lf 131954482479200) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 927840484519837748) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 860290894061338662) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205143287027277828) (lf 3490135) (lf 7453250307880231714852) (lf 9740205143287027277828)) (node (lf 1351817) (lf 136349643374616) (lf 1351817) (lf 1351817)) (node (lf 8634058123378647646346) (lf 1117012562409111616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17248952553) (lf 891816086688284732) (lf 17248952553) (lf 17248952553))) (node (node (lf 18143082815497) (lf 107214463729699) (lf 7453331375972059414570) (lf 18143082815497)) (node (lf 1482805) (lf 8855247889082935050268) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1004393985495842824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 127558315049064) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598984) (lf 1597536) (lf 8707908141265799938108) (lf 10330428900450345598984)) (node (lf 136901614297269) (lf 112163608428616) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 122606686879764) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 74772294172680) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3211577) (lf 909820588183601172) (lf 1335435)) (node (lf 6509830169) (lf 100065222246416) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990151) (lf 837769590544482358) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144652) (lf 860285396771553322) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033517067) (lf 3260771) (lf 846766894463025188) (lf 5033517067)) (node (lf 129204361715851) (lf 7379517368183718068248) (lf 129204361715851) (lf 129204361715851)) (node (lf 1941709) (lf 927853679867445324) (lf 1941709) (lf 1941709)) (node (lf 68727597867061) (lf 111057050353732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1543675923) (lf 13087473688) (lf 8560136024794692288562) (lf 1543675923)) (node (lf 64325255864341) (lf 98967723868206) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765570287405265141786) (lf 105012487929864) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 14020102025499227619388) (lf 846751500763037704) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6107127819) (lf 878301994975412276) (lf 909835981883523142) (lf 6107127819)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906709733) (lf 111057050353684) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 801717702841499660) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 103358656905236) (lf 11074084997)) (node (lf 1466531) (lf 819734301314039824) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 1080963973644025910) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960527) (lf 105015306387506) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887580933094851559428) (lf 3408241) (lf 1044925281288912932) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 9150503878454858579992) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 1080981565830070358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 108864469614662) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 927848736091652124) (lf 7305757431078695960632) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 113261777895476) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 738667311078342668) (lf 794719) (lf 794719)) (node (lf 909407) (lf 747672309497905160) (lf 909407) (lf 909407))) (node (node (lf 33537051025421) (lf 107214598307894) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 9297969756748374245422) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 1004400584444756004) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 738667312487628812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 1044946171204288532) (lf 11208351879)) (node (lf 12282355879) (lf 7526974227183351070744) (lf 12282355879) (lf 12282355879)) (node (lf 50032947060747) (lf 109957605818432) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129856946281) (lf 122607895085112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 3539321) (lf 1044926379994939430) (lf 5301739535)) (node (lf 32439284424723) (lf 109961632350236) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026216531) (lf 12818571332) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259417144) (lf 1062960569982378058) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429659287) (lf 13087752250) (lf 909828287583830072) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 109963645616186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 909832137485139980) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 828737102790721544) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 846764701413228684) (lf 963882483530252364) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138551150149788) (lf 1080959575597514798) (lf 138551150149788) (lf 138551150149788)) (node (lf 13282196226605860028488) (lf 122606553022500) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490079) (lf 846753700323491852) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 1044925280483049492) (lf 155659)) (node (lf 1237135) (lf 83572547584016) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 1080962874132135988) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 122606687125542) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490004101) (lf 3490139) (lf 6936777502612443775012) (lf 13490004101)) (node (lf 1515657) (lf 783709902341521432) (lf 1515657) (lf 1515657)) (node (lf 42336231399437) (lf 138546787385408) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986913395) (lf 105015977590844) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224996691971784712) (lf 119859854393379) (lf 7453376411968333201450) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 900805692213428252) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430052505) (lf 860288693024784392) (lf 14430052505) (lf 14430052505)) (node (lf 16846315739) (lf 6051162634893771505672) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805780617) (lf 16643981379) (lf 108857154650180) (lf 10805780617)) (node (lf 16711622837) (lf 131954818023496) (lf 16711622837) (lf 16711622837)) (node (lf 8929278100447367282850) (lf 122607492284436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 7453376393276635529224) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3506491) (lf 97861098684436) (lf 1089541)) (node (lf 10805813401) (lf 112159850332176) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821732469624815622) (lf 918834384642506806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091621) (lf 105014769516586) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3211625) (lf 891802890871013412) (lf 13624254603)) (node (lf 1053944578863022218) (lf 7527109335172172431384) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 981896875395989580) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798452) (lf 14965948484) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422773267) (lf 918817891967852568) (lf 909824986230325298) (lf 3422773267)) (node (lf 64324987297813) (lf 109962840309806) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698504347) (lf 1044909887320743944) (lf 14698504347) (lf 14698504347)) (node (lf 16980598973) (lf 74774575480840) (lf 16980598973) (lf 16980598973))) (node (node (lf 10537361547) (lf 927848737702264884) (lf 1044943972986585158) (lf 10537361547)) (node (lf 102816351084699) (lf 138552827412566) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 14965948436) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 909804095509004300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1062952873400696852) (lf 1006706695)) (node (lf 1315106069256880132) (lf 927820693310537744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638012103) (lf 900822184887844922) (lf 15638012103) (lf 15638012103)) (node (lf 110620845065368920025317422) (lf 105015306502194) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112709673787531) (lf 3506545) (lf 801731997700866086) (lf 112709673787531)) (node (lf 131403384971431) (lf 963853889584152600) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174932169) (lf 1117012562409160794) (lf 16174932169) (lf 16174932169)) (node (lf 16577781943) (lf 1044957722384859206) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331460) (lf 1080971123422527516) (lf 846777892800528440) (lf 10182836931263069331460)) (node (lf 93696104730989123407855638) (lf 138550545711156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1004393985764278284) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 6789167505832317108232) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 1080971125435793466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 900815587818078254) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 1004406082002976804) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 7453250294686092181516) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 127551134302228) (lf 13356032135)) (node (lf 15503646887) (lf 95667712540696) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385855918146) (lf 112156629106752) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657386792662171752) (lf 1004413779926663224) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301985295) (lf 3391869) (lf 8707755006783841157158) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 10469769244) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668972421186) (lf 12818743391) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17249018089) (lf 127550328922194) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642887) (lf 1597504) (lf 1062950674914705464) (lf 14429642887)) (node (lf 31339772813337) (lf 131953878499386) (lf 31339772813337) (lf 31339772813337)) (node (lf 876579) (lf 122604942409740) (lf 876579) (lf 876579)) (node (lf 8658067553) (lf 8560117987306438590472) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 1080976073842098252) (lf 221207) (lf 221207)) (node (lf 516151) (lf 819754092523339828) (lf 516151) (lf 516151)) (node (lf 16712016073) (lf 1062939679261188132) (lf 16712016073) (lf 16712016073)) (node (lf 3227941) (lf 891789696731480076) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 828753594659684372) (lf 1138821)) (node (lf 8191210140627507527822) (lf 684626314640162832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953832472922519257092) (lf 900818887963639860) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68727060930667) (lf 105014501195814) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3408225) (lf 8707664933691781955620) (lf 1138699)) (node (lf 1400875) (lf 810731500105793560) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 918844281589432392) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986896979) (lf 1062954528037240892) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940489) (lf 878297594512916496) (lf 909820591002435626) (lf 9731940489)) (node (lf 29140480991253) (lf 1080949679992602652) (lf 29140480991253) (lf 29140480991253)) (node (lf 2039961) (lf 105012487815176) (lf 2039961) (lf 2039961)) (node (lf 16846119099) (lf 630578719186059272) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 878300895061114926) (lf 111056177938500) (lf 1269787)) (node (lf 33539064422427) (lf 117661435084876) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258181) (lf 105015977410580) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 8560199052099731406856) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 97864319909908) (lf 4630585349)) (node (lf 1335331) (lf 9664462864) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093634) (lf 1116992771199598646) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416012) (lf 1044940128319766570) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13624369291) (lf 3178861) (lf 1062939679261229092) (lf 13624369291)) (node (lf 61026049810471) (lf 963853888912883736) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322848423038629232654) (lf 9298276018015710412876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8121147479) (lf 129755190755396) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 10469531676) (lf 97864320057394) (lf 12013756563)) (node (lf 103916265447589) (lf 11677728814) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794205) (lf 1062972116733624328) (lf 1794205) (lf 1794205)) (node (lf 16980484285) (lf 6936714436824497684488) (lf 16980484285) (lf 16980484285))) (node (node (lf 14698111123) (lf 1080971125033140276) (lf 1044946172009840714) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 16912449632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 129757338238996) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 6125057699778824273932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 5503483924) (lf 2617368583)) (node (lf 15369412773) (lf 927820694518611984) (lf 15369412773) (lf 15369412773)) (node (lf 1908937) (lf 900822186498523194) (lf 1908937) (lf 1908937)) (node (lf 16175194287) (lf 1062954527366152242) (lf 16175194287) (lf 16175194287))) (node (node (lf 7526974222789667537028) (lf 3277173) (lf 7305739406784581795878) (lf 7526974222789667537028)) (node (lf 1974447) (lf 1134990677303361560) (lf 1974447) (lf 1974447)) (node (lf 13758963857) (lf 105012756471820) (lf 13758963857) (lf 13758963857)) (node (lf 66528440393833) (lf 108864469893190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 13087653934) (lf 1044936275599589432) (lf 3691192343)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818464) (lf 1004403881369075724) (lf 193520556818464) (lf 193520556818464)) (node (lf 2056431) (lf 8560054936911655288840) (lf 2056431) (lf 2056431))) (node (node (lf 10478020867438799912972) (lf 918844280247222307) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 139100906021045) (lf 1080959575597252654) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755017) (lf 891817740586237988) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440925) (lf 6936804511016068513804) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852209159) (lf 3195219) (lf 6936723459416915230756) (lf 40133852209159)) (node (lf 12416508069) (lf 10201071640) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 113256140750912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107241) (lf 1044957721445335096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 3359103) (lf 7453286339975785627690) (lf 11745222795)) (node (lf 133603213615283) (lf 6641611578635998052380) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426781003847) (lf 105012487421960) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315186360) (lf 12818743378) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13745439023113) (lf 13825761358) (lf 1044938474622844988) (lf 13745439023113)) (node (lf 66524279136281) (lf 13690830912) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1062954524816015372) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 7305757404690416893960) (lf 8658034753) (lf 8658034753))) (node (node (lf 516119) (lf 113262784675918) (lf 516119) (lf 516119)) (node (lf 1564847) (lf 8855256909476329340980) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 90167738884132) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 8560199054298754662412) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 91267250044948) (lf 1204359)) (node (lf 4362346525) (lf 6862891436130552741904) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 927840485727911988) (lf 1630279) (lf 1630279)) (node (lf 62129722662989) (lf 1062954526560845862) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885804043) (lf 3514795) (lf 7305739405685070168100) (lf 2885804043)) (node (lf 10994736874783047434250) (lf 810731502253277208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13758980237) (lf 963880277863219272) (lf 13758980237) (lf 13758980237)) (node (lf 16577880243) (lf 108858027065412) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715081) (lf 1135014318145765392) (lf 828760192534904882) (lf 10805715081)) (node (lf 33538930286613) (lf 9150503880653881835548) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626072694859) (lf 1004411577682149384) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558125) (lf 8707493781512778776584) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 981891932828155950) (lf 129749620506692) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 138552156323916) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693605) (lf 14965833748) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 1044909888126124040) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 909828284765110292) (lf 2483200005)) (node (lf 417827) (lf 783705504295010320) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 9150503894947532996662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 93466273767466) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559947) (lf 3211631) (lf 891802893958037540) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 900803494800850968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040714443) (lf 1117005965339394126) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 7785406532) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 878301993364799516) (lf 8707908135768241799218) (lf 29139004497941)) (node (lf 101167217918116) (lf 102266661453876) (lf 101167217918116) (lf 101167217918116)) (node (lf 2072733) (lf 105012755857420) (lf 2072733) (lf 2072733)) (node (lf 1056863) (lf 8560027915313891016712) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 918841538581725238) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 6862999539014284247086) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040927463) (lf 1004393987374891044) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 738667309266403340) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 909835981346619412) (lf 9597689991)) (node (lf 56628540203047) (lf 85772107743256) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1135009369001033786) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1004406083345154104) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095555379332) (lf 3375481) (lf 7453331373773036159014) (lf 918820095555379332)) (node (lf 1466419) (lf 98966515908636) (lf 1466419) (lf 1466419)) (node (lf 1080977173958426768) (lf 105014367084580) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 66528306077753) (lf 1044946177043005514) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 12215148598) (lf 8707755016679445807160) (lf 5838921751)) (node (lf 135801968320663) (lf 131953610063926) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 122604942295052) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 8560090965708674318344) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 109964249792584) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198964) (lf 900815589428756526) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282196226605860044900) (lf 909817291058266148) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 828739302753501196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9739988966106397196292) (lf 3342675) (lf 8707610890496253411364) (lf 9739988966106397196292)) (node (lf 1368201) (lf 117657945423896) (lf 1368201) (lf 1368201)) (node (lf 120410416439435) (lf 117654187327552) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177961) (lf 101162855161912) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892968591) (lf 3473791) (lf 7453313361573549899818) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 810733699129049116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577650887) (lf 738665112055087112) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 1062977062656868447) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 14631329882) (lf 8707755018878469062716) (lf 31337759285257)) (node (lf 66524816023577) (lf 786496) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 122604942688268) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 8707709954294892953608) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 119853210615843) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705601568) (lf 837768493180338228) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 860285396503117862) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 1062926485658894348) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 846766893925957652) (lf 286725)) (node (lf 1269903) (lf 138551552344160) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 963869282075672628) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1004406082137194534) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778631) (lf 3539287) (lf 8560054952304818077732) (lf 10268778631)) (node (lf 1908901) (lf 138548666662936) (lf 1908901) (lf 1908901)) (node (lf 8634058124478159274122) (lf 1135026961187029056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974505) (lf 1004411581171810364) (lf 1974505) (lf 1974505))) (node (node (lf 10035172900632860393480) (lf 107214597963811) (lf 891806189405896746) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 819740898383806492) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761481) (lf 860280996443275272) (lf 1761481) (lf 1761481)) (node (lf 16980599027) (lf 129755190820972) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345582600) (lf 16107462768) (lf 1044938475428446268) (lf 10330428900450345582600)) (node (lf 12416639129) (lf 113263120072776) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 105014769303572) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1044909887320522760) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3359035) (lf 93466273333268) (lf 1597579)) (node (lf 4362346513) (lf 102264245534736) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768226848834) (lf 7379535399074901999670) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788191944845590604) (lf 860288695306485802) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9597722763) (lf 3309923) (lf 8560136017098110894116) (lf 9597722763)) (node (lf 837765199679471754) (lf 819738701508034584) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679501) (lf 9298086866831360507980) (lf 1679501) (lf 1679501)) (node (lf 13724936103172250681444) (lf 122609103093828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812111379) (lf 878300893584719896) (lf 8707709977384637136946) (lf 1812111379)) (node (lf 33538661720085) (lf 100067235512366) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844703002650) (lf 74773166702600) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227553852) (lf 74771354255368) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6107389979) (lf 107214463828020) (lf 8560199086184591867974) (lf 6107389979)) (node (lf 138001394393267) (lf 14362083414) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241445) (lf 122609103093780) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 828739301008375820) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 891816085010481172) (lf 11074117765)) (node (lf 1351717) (lf 9150404794865009737744) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1116992771199860790) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960495) (lf 891817741525762098) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 1062939679798427684) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 9298077831044803428376) (lf 11745419407) (lf 11745419407)) (node (lf 13893214409) (lf 1117010363385905238) (lf 13893214409) (lf 13893214409)) (node (lf 16577880279) (lf 108858027163718) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931263069331474) (lf 963877533110681628) (lf 7453331383668640809016) (lf 10182836931263069331474)) (node (lf 31339772796951) (lf 12080382004) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 1004392886252634124) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 7305658325498614562824) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143888187405) (lf 1080971125167358006) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 819750793988456494) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 860288694903832612) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 6789149493632830849036) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 1062960569982205972) (lf 13355835527)) (node (lf 11745419399) (lf 702645111196188696) (lf 11745419399) (lf 11745419399)) (node (lf 58829979639883) (lf 1117002666804314176) (lf 58829979639883) (lf 58829979639883)) (node (lf 70926084186217) (lf 891817741928415288) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154239499) (lf 3187075) (lf 1062940778772856870) (lf 3154239499)) (node (lf 63225878470707) (lf 112160655638556) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 122608834625599) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130793) (lf 111063493148746) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159251) (lf 524323) (lf 1062950674377621560) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 112162668904506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 909804096918732812) (lf 843843) (lf 843843)) (node (lf 2105473) (lf 7305739390291907379208) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 112156629106723) (lf 270359) (lf 270359)) (node (lf 1564735) (lf 1116988373153349678) (lf 1564735) (lf 1564735)) (node (lf 16712016103) (lf 1044925280483270692) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 7453331359479384997900) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 1062939679260966932) (lf 286739)) (node (lf 1564823) (lf 6641512492847125954576) (lf 1564823) (lf 1564823)) (node (lf 55530505183301) (lf 1116991671687970868) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772246187) (lf 891817740720455718) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268844169) (lf 3539291) (lf 801730898189238308) (lf 10268844169)) (node (lf 1908921) (lf 783709904489005080) (lf 1908921) (lf 1908921)) (node (lf 59928551710733) (lf 1117024657037197376) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255348851) (lf 122608163635260) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224996691971768328) (lf 878287698908119056) (lf 8560181056392919564330) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 927827290380304412) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711868569) (lf 1004403881100640264) (lf 16711868569) (lf 16711868569)) (node (lf 16846315707) (lf 6567671468958578475016) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458905) (lf 16644595832) (lf 1044943972181000260) (lf 12416458905)) (node (lf 1116994424628740248) (lf 136352864600136) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876069) (lf 101159298072596) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 891787498513547272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3522875) (lf 891810587452260372) (lf 872488965)) (node (lf 10805813393) (lf 113259361976336) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 963870381587300406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590605) (lf 93464864260138) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 3260777) (lf 909817289648930852) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 900803493190172696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 1080976068271931468) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250566708) (lf 127556167467076) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570256915) (lf 1116999920173121560) (lf 97862038356018) (lf 5570256915)) (node (lf 103916265447603) (lf 112161863598126) (lf 103916265447603) (lf 103916265447603)) (node (lf 1126021967331803290) (lf 1044957718224109576) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249050861) (lf 6125057697579801018376) (lf 17249050861) (lf 17249050861))) (node (node (lf 12550643867) (lf 963877534721294388) (lf 1062958371496099910) (lf 12550643867)) (node (lf 138001260109979) (lf 14630518874) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 127556167467028) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 1044912086343385100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 103361878130708) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 79171280175120) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512009) (lf 1080966172667019322) (lf 13490512009) (lf 13490512009)) (node (lf 16175194347) (lf 122607492546610) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093899) (lf 3539313) (lf 801732000922091558) (lf 112710479093899)) (node (lf 131403384971407) (lf 9298140881439586730008) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893181585) (lf 1135026961187078234) (lf 13893181585) (lf 13893181585)) (node (lf 16577650871) (lf 1062958376529264710) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1134992876326117404) (lf 891813885987291192) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 102266795671606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 765688908842614796) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 765686708007419912) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 6442975267) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 68723570810909) (lf 918829986595995694) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 105014366863396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244315) (lf 8560054939110678544396) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 129750157590548) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 98966247473176) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 1080976068271767616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723052) (lf 105015709155384) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956875) (lf 3416479) (lf 1044926379995054118) (lf 9731956875)) (node (lf 102816619602099) (lf 131951865233436) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512451469747699730) (lf 860264503768612872) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956185273) (lf 127558314950738) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 13423108168) (lf 891816085010546748) (lf 14429905047)) (node (lf 66524279136309) (lf 136351925076026) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 1044940126306500620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 8707691939896383438856) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 1117004865827602467) (lf 221199) (lf 221199)) (node (lf 516143) (lf 7379517383576880857140) (lf 516143) (lf 516143)) (node (lf 9150666052579048063176) (lf 1062954526426628132) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260709) (lf 1044912086343778316) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 846767993437601812) (lf 1204357)) (node (lf 1318945) (lf 9150269686876188377104) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 9298059832039456702516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722712141) (lf 122606687240230) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1812045835) (lf 3440993) (lf 801730901410463780) (lf 1812045835)) (node (lf 58827831894059) (lf 7379508360984463310872) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495254455082893324) (lf 8855355999663247949896) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7986896947) (lf 105015977869372) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940489) (lf 878300893047848976) (lf 1044928579018309674) (lf 9731940489)) (node (lf 64324987412517) (lf 900805693824106524) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711753881) (lf 74773166587912) (lf 16711753881) (lf 16711753881)) (node (lf 9298289549712696230074) (lf 7305541231908302716936) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 878301994572759086) (lf 1044946171204288580) (lf 1946378259)) (node (lf 67624059232299) (lf 13690994764) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047258149) (lf 122608163454996) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8707773004689676255240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 846777889042399252) (lf 1409392645)) (node (lf 303139) (lf 131951059927056) (lf 303139) (lf 303139)) (node (lf 7896134315035445444742) (lf 1135007169977516086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598604) (lf 1044957720505810986) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624500363) (lf 3195245) (lf 90167738662948) (lf 13624500363)) (node (lf 61026049777679) (lf 83569326686232) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339945998) (lf 963883576398102606) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 129749620613188) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496403) (lf 13087506460) (lf 8560181060790966075442) (lf 15944596496403)) (node (lf 846777897163571364) (lf 136351119769646) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16980336797) (lf 105012488208392) (lf 16980336797) (lf 16980336797)) (node (lf 1153060609606910140) (lf 738665110243147784) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12550627467) (lf 1135014320561684532) (lf 1062960570519355466) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 136355548954736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927719) (lf 12818743316) (lf 7449927719) (lf 7449927719)) (node (lf 3490065) (lf 6567779557548658819084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 127550328700948) (lf 4764852231)) (node (lf 1026919682161262724) (lf 963849491537641488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646729) (lf 9298059835337991585850) (lf 1646729) (lf 1646729)) (node (lf 16040943823) (lf 105015306780722) (lf 16040943823) (lf 16040943823))) (node (node (lf 918813498284261508) (lf 3309941) (lf 8560118003799113007142) (lf 918813498284261508)) (node (lf 16174669969) (lf 9150666008041444212760) (lf 16174669969) (lf 16174669969)) (node (lf 16174915729) (lf 14965792788) (lf 16174915729) (lf 16174915729)) (node (lf 66528440393785) (lf 108859436556358) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5838675991) (lf 12080930868) (lf 1062950674377506872) (lf 5838675991)) (node (lf 135802102669491) (lf 113261912113206) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922144) (lf 860290892316508172) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 6789203534629336137736) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 918844288233209928) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 1116988373153087534) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642341) (lf 891802892548751396) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473693) (lf 828739301813977100) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13745036271621) (lf 3227987) (lf 747687702660694052) (lf 13745036271621)) (node (lf 11208532105) (lf 109961363914776) (lf 11208532105) (lf 11208532105)) (node (lf 129206509478091) (lf 1080977167783411776) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 1062954527768805432) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706443) (lf 3383707) (lf 801734199945347114) (lf 13892706443)) (node (lf 102816619585683) (lf 783712101364776988) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834326425623) (lf 74773166194696) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 14966227026) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301641) (lf 13826023502) (lf 1062952873400762428) (lf 31337759301641)) (node (lf 35737953542169) (lf 13825065024) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 1062926485121916940) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 7453331357280361742344) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 1080977173353726030) (lf 778255) (lf 778255)) (node (lf 11806208975238779568160) (lf 9150404814656219037748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 122606553301028) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 909804098328018956) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 801734195516096532) (lf 1335431)) (node (lf 6509830173) (lf 9297861653864642740240) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 981883681256456244) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 1062972118746890278) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033287691) (lf 3539297) (lf 8560118002699601379364) (lf 5033287691)) (node (lf 10994736881380117200906) (lf 8855247886883911794712) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906480331) (lf 981894676372734024) (lf 15906480331) (lf 15906480331)) (node (lf 16846315699) (lf 122608834625604) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187977) (lf 10200834072) (lf 8560118010396182773810) (lf 1187977)) (node (lf 64325524332597) (lf 9298086840443081441308) (lf 64325524332597) (lf 64325524332597)) (node (lf 50033349713947) (lf 909832137216704520) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889492541) (lf 738665108095533064) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3959644179) (lf 107214061436974) (lf 1062977062656868420) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 117661569302606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 108864469516308) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 1062924286635638792) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 1044936275599491092) (lf 4630683653)) (node (lf 1351843) (lf 6715425569931664982032) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9298077847537477845046) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 860288695843356722) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143932939) (lf 3244399) (lf 8560199067492894195748) (lf 42333143932939)) (node (lf 11142328850567594819598) (lf 9150485864056349065240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893197967) (lf 1135020364117311566) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 14966227012) (lf 16712130803) (lf 16712130803))) (node (node (lf 29138736029701) (lf 878304192388087836) (lf 1044932977870307378) (lf 29138736029701)) (node (lf 103366241173668) (lf 12080119860) (lf 103366241173668) (lf 103366241173668)) (node (lf 16980222109) (lf 76972189450252) (lf 16980222109) (lf 16980222109)) (node (lf 1007735) (lf 8707601867903835865096) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 927848737836482614) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 810743594733699118) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 860280998322323492) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 7453223273088327909388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 108857154650132) (lf 10134560903)) (node (lf 56628540137479) (lf 6641530511643681980440) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033081294923) (lf 918844280247222336) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 101159633674296) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3424633) (lf 8560136018197622521894) (lf 1171471)) (node (lf 32439284441139) (lf 100066027552796) (lf 32439284441139) (lf 32439284441139)) (node (lf 131955221430416) (lf 122606687084582) (lf 131955221430416) (lf 131955221430416)) (node (lf 13872528070710259515496) (lf 1044946171204460618) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893331) (lf 13087719478) (lf 891813889074315320) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 891817738975625228) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 8707664918298619166728) (lf 2023615) (lf 2023615))) (node (node (lf 10805813389) (lf 1117002666804314147) (lf 10805813389) (lf 10805813389)) (node (lf 1135011022429913244) (lf 918829987938271278) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282160193960349040712) (lf 1004413778584485924) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 8560117989505461846028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 6567806592340562624548) (lf 79791760533807327459983364)) (node (lf 1908903) (lf 119856968712216) (lf 1908903) (lf 1908903)) (node (lf 8634058124478226456770) (lf 1080981565829988416) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952557) (lf 122607895478328) (lf 17248952557) (lf 17248952557))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 8560118005998136262698) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 7379508363183486566428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430036119) (lf 1004392885984198664) (lf 14430036119) (lf 14430036119)) (node (lf 8255332443) (lf 1062977070374420584) (lf 8255332443) (lf 8255332443))) (node (node (lf 10330320810210796666888) (lf 786467) (lf 8560199080687033729084) (lf 10330320810210796666888)) (node (lf 11511056563710617616408) (lf 16107044928) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1892547) (lf 105014366601236) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 846751504521461768) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 119859854442586) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705568800) (lf 9297996781644673400884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 747687700647411732) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p34897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121a240c40d090111fe206847e86c30fcc1b0436587e60d921b3c3f306cd0ee61f883b887670fc41d943b187e20ec2138c24104e10ab612182ac85f7091417d42ff848a0bfa21dc40b087514162a7850486bf0fcc1af436387e60d8a181c24506050bf612282fc8603091418042af84860aba21cc40b087110d62058434886f102c21b4483881a120a242c40d090914be2a6852e887b102c21e528b84864a2a90fc3f3243d4b360c092cb912e1f2647087c88fbf1f7c0fc52c9807e1062963c14b258b1fe420c52c382564a8a960c821110b2274442481f91c2207a95fd2b70d554af60d781e4a5771aac95cc419256f212c46b52b582524a8a959c68511ad170e2e585c30de94ac6314862d0b1910f603685cd08794abe122870b0e0e0c0a07cc0f901ea00aa20cc4030831155e2a2877b0aad4ab60cd81d08fb721043ed52ab84564a7a954c2310325194638583b28ab715142ad464f8ca2193c2c652a787e6058c1af52a5912e237e47088de9fef122c2488ff6a547100c01f81490ff21062950d29d15e14a7e2a2877b0aae496c1fe529d97020efc5b743b587e20ed294dc1fb040a064a94cc5f7013215bc14e88a9101320cc4045297840608440c945c78b96171c3b242eb847a0baa94ac22d03254a4e38583b4a523020c8f8c8b10f4322443d0480ba3e2202a947c0e3057d0ede1f883b6a51b0fc438583b6a517183c05b82ac8a7f14fc27152898ed21a943924c0f8b2a17825fbc65d0cb21632555c23b01320a7a550c4470b2a1062549caab15262a845f6837d17ed2a861b88375181d2a4e5558aa115260dcc54a52878076106a451c23b014a0a7a12bc23f04ad106e2cd841a8f0f12442cd85f7080608ec04c803b0f0d212e448884a900b04ac01e832d242e1f0e90781488d0b22443e146778d0a19dc3b24257808e095a3fcc84d0f8b20cc3e247b58af615f438b46b984521ddc2a2864307de038c1c88893113223dc46587dd101623d43da88c9250a0afc085810d0cde19c414a85b500a2026401785f70b220a7c40388051122236c3c888a30ff200442b7826302b21ae40fc8747032a1bdc1db52858c860fbc07182bc918b1dac37d861f0e4e19bc47688ef11894a0e3b783fa8ab315143bb8558a50316640199234a4831664920527f8b3a17dc11d809924760a748f487e8a4fb20543dd527ba4d61df43b246ef881615442a7843c8dd31ba43778764a4f3029414e481591ce205293bcb970c3e2ed293ad2750b4216748d15275a16a166485b434d87da0d323cdc79b108949661f49258a4e700d420b5271815a12020d8c1b1035a1202937c8f71015073e2a28559039e49b644a87d391de1f4a935c7090e0e163206ec6070cc1036606c801501b949a60568482a4cf07bc0855265833a14a2931c0ad090949862d2925f8c0618ca92ec545045649642ac925b907a226e44e889aa4b308ac1ff52578e0a069c1cf525587e21c4c3278764a47b15bc91e8626a4a70c64094814a849f165c12752518b76016c216524fa38a4936040924b8fd61e6e474879aa3fb046c06b48ad908610623c5c8450f1622b48fe52498e161d92923c1e301b5491645c87ec8f8f21fc47b87c6a487213c42144138806104a920c7210c4d48fe2b7923d916a239c450523b846e00e412852398bea1892916c043245948de0df814aa46b08dc919c32904a148c6201841aa45f17dc312522d822e035a915c4172453189c913c8471173236c45c52258af215cc15552238652488639086ac8f27212c3c988018fe247123c7c78f11aa1ab23c3c29f10021e1c421841aa43f1b3c0b78362a43b15e42ba833307460c0242ec85d11ce210a126c03b0476168c126521b8b3e00fc20d52198256052a90bc5a1065a094290ac21f03f2155c3ee88f71125484e2048691025613c2908c14b241f1fbc3e0c8c10f811e9642e88e70f4948360ab86b5030a1b94905c7cb113a238a904c3ed02aa1adc1a786e5103a23dc46e52078156034a902c4550bde480e37386ed0ec94806206860f016e120a8ffc5930f361e843c5879311a622c435591fd8aca17828fdc0ab05820aaa8fcc53d0c6947de40a88e711a147d62a8865f09891ffe0b1838303251e5e3cb87fea3e71ff442bc89110ad47c647b88c2a3df239c42e484f8f0e213a8f6c84f11ce22aa8f5c5f70bea42128f4c8e71001479e00380030bee0a728f2c165042921e63c78878a3c716cc21551e18f1622b240bc78f102d21463c58850a3bf217447388b48fef23a43fb51dd8b4e16a48cf48038fee23a440151d7a3ae3ef23fac8e70fe9476e46d8804a3b308fc12b51d78b4e3fba8eac10f0c7322640b6c8cb0f6905a60b4816d005518d631c85730c69474e0b58167005547460b0815f0055473e071810ca39b209c47b88ea87fb0fa41fe4aab955647341bd836f154547365558c3506da2aea555c37906d60ddc55551c9a392458c2489150a393123c2469156a2e312448b851c786a60e3a8e2c23704990c1e18391c5239242ac1849128860f471c18f83070636425a8e5c7510e9206bc1da51c9861a0c8c84651c5a38a471e8e383130652422a8e3d0a3061e44828e2d09922360c5c8a651c386ee0de449751c180ca01a410a4415880610528dfd1bf238200bc0198fa0a38346fc78f80391e1546fe0188037007a3c328dec22b07f5) (ReplayFast.packedGroup 6 0x42a9d4c7e102154e9e114932502194e9644c855aa747010c06953a180a2098a9cfc07b03094e7630682aca73704f410c81d0a733087c90a53978f9620829c4d38903a14e560b3835ea72712dc9c8c86d11314e3e466866ea51f1db49475331a66221aa9c6c7dd10e14e2e96d810c8faf04343eb81d0a7131f6441647db83361bf43ed81d2a70f1f243e75385833e0e7a9c1c0c927031ebc426537f853e01443c88806a6fb0db4996537b8bc24de68f08844a50f4a1c2ad53778f924dd641c83fea6e7172421d53719102225a9a1d343096d222e4458894a6df4bdc92c536d87fa074c9b5c7d910794da6072810aa6cf4c9c20c536590fe4d8e449855aa677066c99d5361835606b4015533b878e4cea9afc15503094d7620e84c48fc305b43f04869911621a29adc1af25194d66114855aa6af189c9aac7af11751b1e3638764a6a7117c9a8c64b096d4d3e34e8764a69b192c15e534b8bc24d268f087eaa68f1e143f48250a68b066c1df81d2a60b0f349825343a5b6042a324c3c70c914d06071810aa67f0f3498b533d81c6042c0b68899259d4cee37e83a0a673181415451e58a9e479299bc76f07fa1c9c99ac8c1106d4cce43788a8a663220427d532f80f604323d3d1e10f4d4b7e96f866ea65b08a403d932b8ab64b2c0c248b7a3c222da3d9c7c90f654c3e0f7930ea6530944993c7f31099475603d91d4a64b18e42ad5323a50a4c8693787b0a63f08340c9531d8e0a117c294531ba3a60d9298cc0ed09714c5e10e929ea62b1c5429751fb883e1aee35e815d09f5192637e819b07d61db410f85451126225441387d311820e841cf81d103a61c9c39291fb013217dc34981290186189445a91e9102a1f9c14e82eb0d761924452531382c60d8a988c0e3261f0ff497b810a91e74b8c33747df8fa61f7a3edc7270fb623ca986c1a70a514c2e0b18364a6130aac1dc530782ae0612982c76f07f94c0e2e6843aa6031bec29447cd8b3a48ec92286268e7749bc15e46738f9a223a336c6730e7619b297fc21f0ab54bf610e92fb8ef20ff297cc7270e8219ba97bc7b710794bd63bd83fca5e71e143dd8148a5e3226c40852ef80360ab2976c16d02194bae96f8670a5d3232433852e7815a036a972c1d324da156a971c83f119d4b863e5883ca5bf156c96ec89b11994b6e43387b0a5b3192c15f52d78f8a1f923ebc16d0fad4b5643c8848a5a71bec2935299894e0362947c55b0e4e4a1e4608894a5074b3c93cc639021949ce1fd9267907a499644d855aa4bb212c3f152538f2a224a8ead1d50ab5493e3c887e2a46b499c0e9522b83f222a23dcc10b0cde1ee446752238b3e4aea90bc0e5021948563b6855a905f20bc44f5209852a0e828fdc7250b321c9a35cc3f10d7122b62cf88aca3c708ec94c51bd8a8a4852550c4032455073e10f81ce91ff00cc92748fd86ea482247dc5a1244523e61f4925c91ef124494348f5806a2a82477c3ef251d23b61f49282900b08dc402441b8806106a474c40324e5239e2fe927891c3151c93248db880a478a46ac03d242d232e2d09234849f08dc127489d807e494a448c24323f5092611b824887ff0fa41ff42bd87de0af214dc23b05350a7e11d829e853b08ec14e4475880e11d2446c227239d109e2028426885b1014216434f87da0d3a131c23904c5098611c8260857f0fbc15f42b987de0ae2238c40708e10d461f6835085770fbc15d424b846e092a128c23704a10bb611e82ec90830fa48de43fb87d20fea1fcc3e907f10fde1f483f6882f100c20b44ef881213ba214c405085110ae202842a885f101421744ed881213b2292c5470a4914a62a38528896f152c25b45238a8e148a3eec8410fb920fe420883e905f210441748239082208a409c84110251f3642087cc8f7321043dc41f9913a07e23ecc89d0fb121be44e886e9067227444647b7913a1eda3e5c89d0f95004641980108fe720cc3f947af90661eba3d1c8330f45206e419881a8f2322443c847ad91221eb243dc89110f5232646588c890db232c436480f9196203a440c8e11101216e470885a918323bc476488b91de222a432c8ef10c920a64778828914b23dc452479591ee1e52444c8f7111121fe47b887e90cf23dc433482791ee209a40ec8f7103922fe46088d49063230441848a191b622820d4c8db0351217e46d885e8f53236c3d4464d91d21932412c8e910491f9e47387e68f0b239c3c2487391ce21ca3a3c8fd0e8d22f647c8746915323fc3a348a791f61d1a452c8f50e8d193645e864c914322fc326456f914a15ba3f3c8a10add1f96454856e8fc7229c2b741f98fca07e23f0c7e303f11f763f381f88f9f1f840fc47958fba07e20d4c7cf035100463ca80108f231e44008478d8f1a00423c4c78900211e163c28010a46708dc2cc9232873b0fac1ce439f87d60e7a1d0c3eb0741149e2a3852689f3152427c44fb8a9213ea25ac54b096912e62a584b888df101c2374473880e11ca236c40708d913c620484f08aa715142a945558a8a1552968c22b0aad19461f88650a5270fc494952cf8452156292cc77b24b1228e2fe88a2836310340d85271881a49c2931c40d24c5486e201921aa477167491d525787d6495a934c40d24d14946202925085a30fd416844c58aa21312153c243054d0aae12182aa8553090c1544487881a)) (q (ReplayFast.packedGroup 6 0x9ec8e28e730fe21e84041817d1b5d518e04c80c8a7ff4ffca34946328df09f468a546d84fa347aa31c041287a09f468d945d8882518a614c041080651ac11e945c85c30104201946b047a122c2fa8c2905c25176a2e87e4a8d750f41f983f50b5a16cc13880611a3530a62458041287a09443f8884b082e1104171c27d1a350b861f883f305c60b846145469a7fe09f467d53ffa87a4ffaa33c44728cb0104a31d36723891a6601a85b3088a014c202823d091617d420b8843109a211442787e70f461a62a30c035088a212c20c5343806a11143f8884b11d212442459342a8bf00cc202879311e951763f991c4a68716cc22280530fd21fc43f5884f0f42478446d80830102177c11080e50cca4d0aa2dc3f107ea515e30780b7055d4ffe1f883e707ea3aec76a8ced1be63c1c2018041088e014c2d994571c7651644748491091635e477380ad27fd51661f9884d108a1e8c3f991e10106093c2f08173060a0dec369838f1cf5515e2d98053047a17dc8e287e90fe21fac42787e70f421a668f088db085a1a6c34c86970106177c2f0864127be1dc444288a8a8ab16cc202884f0fce236c2fe85f7095a120c77154538bee1f9aa28c27f1a01513e342814aa89b17f42385265a4ca20829a5c5972696093aa25c033049d492e92591c4a893152c07681f8942328441b98a12a88b12b4080866309b950fe3c887f0a87b0fcc1fa94398b9a01b4138520f807a0c840be920ea86315ec00d8270a7fb180c9314e218126387600d80d49c330fd4341811b05b5385699492309c1f1a1c26c4d8381361fc43d680ca9a0334046c14e0589764802700d36704a1109e2d984269bfb018c21d4df9814a17f42394dbb8136032a680d43f1bf21fa440a87ef117e4ff418294311b7600f43f88685029605247078e211a0208749fe830528721ab435583cd0ede0df470283fb1c0220e4197881f1bfa4f341754e0fa86251146dd4e0983c60f826fcd4311b764ff418293f49a9319f431a4d019a9250c46dd943d1c32165c9fe83051b0600f412887f110961a14a1f814902e6382420188f50832340421f84410086383c0318117012535267048d49289237e470a8e05286236eca1e8e190b2e4ff41828d83007a09443f688b90fe21eb4342943f07e20fd45958b63052e512c70e8735246e0f82a25c3f10922189ca1d9420a893385470294311b7650f470c859727fa0c146c1803d04a21fb445c87f10f5a0fc41fa942905520a9c70e85f1012a12440658627287706fca1d4e159c4250c46dd943d1c32165c9fe83051b0600f412887ef117e1fc434283f12872385490c94410d592f1e5e383751519511e08f8092a87b50c46dd943d288b1684710544387b22b8aa20c3c716c550f671094311b764ff41828d83007a09443f788bf0fe21a14a1f83f328721ab4a1e8b50a87f04ac70a543da86236ec01e85d127fa0c1435581490ed223f2a1dc71907c150e63488e14a86f22e43115435991e0dd4619543387ea1a1c16d5431850e360c70c82831c02083c3a882010ebe388437a86dd050a34040c9942f82fa2a12a16c3f107ea506aa15cb8106e22d7aa14c3f107ea4ce2a13c37306e2052495986aaa7fb4ff46dd820f0ea208041f9875f050e0a1414181931c021bd4549542587e2078c1ed54238b52095aa10c0990195507e2fb8aaaa8031ea43f653ff8c1e0aba9fed3ff1bfa4ff418a8d82a7fb4ff414793fd27fe37f41f98e190b2e3824020824f0fe21fbc42588bf0832111c6808191071e1b4ca00541d87e20f72a0dc0ab054d483e0a4920f049d5066369838ea82f11142d9805308594ff69fe8e08a82b00f4a09c1492813483c12853fda81205cc2d1804104a21fc43428d8327fa0522a08c4410b66303aa07c04127ad50362e0843aa8172fbc54b8371180150267008e211b060fcc54993ff1bfa1a4c2d086d3007a501a9ffc3f107e60bec0918d831c420cb401e85a104a21fc43f78685117e05249ff81730da60e3c5498e00a80f0944a02c6ab280722fc3f754019c421a4c35553ff87e20fcc17e868b0d5638829fec3f107e6048c09482fb1bf94b0696084fa91db0f2c47643eb87d61bf44524bfba7fa30041e08bfaa7fb0f141e58c4ca7f7207441a53f995fe305c1e38bfaa69f01043c984128d3f1a7c9a753f78dfa1c9a9fac03d04914fce35a86dea6a303b49a8528790f215ba391d2870e454e4e11480e52726156a9f8c0330b420c8c9f7c08327db492c128441580a200d4041879b08294fae0ab93e98ee64f9e11292f783021f2444b855a83334bdc1ff40bf817e06640e953e583361bf41cf53638ef6219c9b153e38ef64d629f0c22926d10d3e35e815d069d4f7e0ab86b509f14f762548634a7b71fcc3f253d985ba0cfa9ebc5a308311f6e1e387daa7ab474c01582f106c54f4e320866ea7a349dc5d853cf843e067497253cd86ea055435b834ea79705bc28253c9844a06129e3c6b50dc52d660aa815716b106ae0d581e4a78b187c5dd53c3950e187c54153c18ee64cae112932aa77f06bc1e981e4a77b088c1e5876f06ee0fea9ddc3f1035e08529dcc1af076d4ede03d935ea76b099416853b3a56e1a9a9d8c5ef05254ebe4148836a75b02ac9ad537ba6f6105a9adc60505550f5e1eb935aa5eb08ac97a530d8e0a4c3291ac21b0f6e1f6491a53ab8c72) (q (ReplayFast.packedGroup 6 0x1846808d51095251ec182946128f904be171946f1a36529c2cb80611a0250f4097869928b6126c0ad8e471caa391471293430499056e030812f0d32126ca2d8d1b05c600cc03894a70b2e08dc680943d28ee0c1412787e90fe2213c42594a11d3651fc6ea94971d6a3aa471684050b6610b43c885f702b51a6668d82e3006651bca53859700c212246808ea31c96111c4749477109a0c143f9824e825f346c171803328de529c2cb8d01287a026c09786991c8e3954a3c8e448d33101c68d82e3006601c4a538597046e3404a1e9477060a093c3f487f1109e212ca508e9b28fe375475a8ea90b6610b43c285f502b713a43f3412f8136101c68d82e3006601c4a538597048e08dca288d01287a0f9c3098699049e1fa43f887eb109e1e8442591e129423a6c672947f1baa16cc216842b28ba1e1404085df0bc23aa40ad864109620884097877103f24e3aa5ac24b2967491431254b187ea0b6aa54c08123e2177aa37d4af2952346ca538597046e3404a1e83e705c601c48e287e90fe21fac42787a110964784a508ce51d363564a3f8dd5080a16cca2e9497085a02042f0822102ae1e14081812d02621f7444393de85c752a468d94a70b2e4714a548d1b294e165c03084891a0250f43f8884b05c651bc68054af894e0182171c2e3082d52a6680827d1a3600cc0208d14a94f340413e94a728a2346c12382e0a94f514468d8d2b00664714a2887f110963abca50cd1b0066018424494a7082d52262ce803323893b762fb85f51c6a516c76e4d1ba952522468d94a11b9d52b6a568035005e3562a56cd15007633ba68dcd0104e6346aa55c5b30bbd346e68d8dcea95309cc680547f9a2a014c74d4dd59a2a111474d4d1ba8a2340468d82731bd1346e2ca806109123404a1e827d1a36105c42291e104e609ec6ea947f1b8d529ea288d01287a111c2218ecaa94b0c8c1968d90a9470dc451240619a0209fc03054a1808200d467d549f8b060abaa4ec12b1de9526e0958de0a9331b4c35554978132026c716945b1d4552561918250a92700d420c879b0101524633d85ee80c334041398060a91f213c421841890ab1e3c42a548d806a213442287a323c2020c1ba8c0ea90f1b4c549547386ea0df45a84d1b8882111c68d546d8af618daa18c2a928620a9a030c06105c30b842cb85951b9d0b8675785a31bd10186680869928da01841708eaea8ab207c3e742e1808250f476582510fe2212c13e8d2b08861062030cd0128da0b8434c947328aa100c02082510fe2212c47a8060a8d721b4441406185c21a64a36804104a21fac8f0943d07e60fd4a35948700c20a0413885710af652343318632a91b17742ef86dd0882399aa43c04104a21fc4425943d1a36110420c54559a025154a438250a8ab3404a1e8e9b0b661fac8f094550bba177c36e84451cc20a0468a54558fd64784680943d1d3616cc1f983f50cc651542f084451a2a018413894838ae215ec3195455a8aa3402a39cd01287a51cc680946d0d32520c75d548b8bbe198c31a548984fa3402a43c03328dd482e9058180a8db373ca368de8a90b198c2ef546da87a3754220946d19f60a046e3947f1162212c20c803f1afd51fea0886dd1be551b62d980530882100c47a8843109e10ac256884523c221343d18035010251a62ef81010cc6137aa33c7510ebe1bd2a2fc04128fe0942a2ec0530105516637a93ff8dba2d2a728c03d02fa4fba34cc30528ee1a64a2f8eba8d330c14a3b943d07e61a646f48dd51b8611047288dc7050233ec01a80531be61a4c1898dcb283a1c6420c884d10921e8c45f80830d4e3b560b994189ca30c346f94699860a518434c8309008250f476a8f011cf616cc22082811a6e014ca2c84188d3351dca1e8ed51ca20104a2e42e1a7fe0b84182947728be1a646f483171ca11a661829477287a51846ea8def1b861a4c34c5461860a51dc18b832304f638faa2fcdcf062e3912170d3ff287a0b8474d8eaf1b9e16cc13e8d15088a00cc12887eb23c21784a2ac6dd04f63982614d3490bb90b869ff943d28aa1a4ca34945f1baa519ca1e8ecf05c230a4a3685f728b638c2a2fd46928c237bc020945f1a620a0473b82510dba51fe3f591e128215186a34869328fe1a6613e8cfb19ba16cc11e840307ce1a646ed945b1b7e17dca3087e2a8ab100c9ff943d28aa3b2c6f48efb00823bac34882510fe21fbc42588bf0832106c47b88fb0886122c6b78e911a563b740218117015a078c06a5455880650f4a2a8dd51d9e08dc0208ec50d2209443f487f10fde212c45f88f508361ab4a3586198c321f9aa2ac44128f651546f7948380823802a2ac4410b66100c1f883f307ea51fc6f0869128aa09c42bd857d0606008c1578d7f1b7e00fc11d85f724ba1062a2ac44108060fc41f983f50096006c00e8061060633ec2c188f5055e210c6df823b28a951fe02084411c0151d630b87e6a7ff4ffc780947528fa51fc75d548180a605f4041547f860a37cc0209367049d51eea1e8e451c8e370c72a804128f6093aa3ed43d1daa3aeca3b8dc31caa01048e2947ba68609f46845479a6864712a3bc3f107e60fd417e82fb0afa00741385475a87a51cea398e9b088a51baa39d43d05c7110422382e2a7ff4ffc75794699bd209f4a348d2aa8e302ac1575469a87a3b2c22180530082) (ReplayFast.packedGroup 6 0x37846e78d7f007e1a2c6e5832b1796234c6f78bff8956367a5e5c7590ea21c6439b86ad0956235c06d8685037e4862198c3f107e60cc417d82fd002e15d48ec48d3807e0fc419587211c962ffc60888d7077e513a198ccd5184a018411c830506660cc46b488d31cc236447378d531cb6100c01f8691025650b47258e2711a2235c2fb88730fce212c27785ad0b76486c20c84f31cce122c21f8435097639aa469cd6906620ccc1828cd5184a018411c88d31ab23aa4740942d08121a447258e2d11a217dc3f385b5050e3aba469c30500c208e420188d31b5234f46ca8691285a1c846c386ad0bee23443f382870b6a36ba469c4030ea2184c3ac8737060a0fcc3af803f11a63954348812b1d1a50b414386f51c6a3a443908e4b179623445dd8e251dcf0dcc5b04e8d82561a4410082091aae079472588d111ae21cc42584f12436146c244854097970fcc1fa8bd9284e2f2a72ac2871dd5234e3a886130eb21cdc182806104721d7c2e885b50dba1bd446986911d1a1c845dd48d388061aac46888d711a61f9c42591e12436185c2ee4d6986620c146128ebb1b6e39eca4e82871e0234941428d369a4b05f46b44cd599aa35e470c8f0699ab30941f887510ebe335472a8db31aea3bc401f812b0d220a0c73b83251dce0ccc74a82870dea349477d4ee787e20fcc17e857504ad395670c8e550506354a75ac7f504c139561f88e5506661cd41ee4e55840208246ab81e506d20fc43a8875f050e35bc37a86dd254135a622392a29a4b1b7494e86ab2566052a66ac20f0ea208043af8d591d6a508c1988d991cc20a1c1428eaf0dea34540c986dd285d30960978c250b26167c75782871b9d30960978ebb0b2a37cc1438f00825f04bc2d1817b8b423aea097c12f1dce05ec6928d791dce04bc0bd8d251a7a35a40958cd500820fc41f9832d0d22094490687f10fde1a1445f814902961aac35682191849349672a8d251dd63c04196812b19d60104128920d0fe21a1442581490296486c20c817302fa06fc244843f1c4234aaa01c0170046035a692c041051e500c19682510fe21a14425921b0832122421f9451037e48640a68e6f02e605f4692946f8086024ca30c01b01ad500e020949d280609443f886851096052c91881bf28a3122406c4e2180863882a1ec01700460352a01c3211cf548ce91892270c4923ee47d9403246539566d78e55271f0a3c6c84e559b5201049c78d95063609443f788bf1b6e1a4447d8e551b654ff64259230a71f0da40208db7294a09443f8884b24621224677c1e301b105ee0bd811b1a7905ee030938f02023b9c020812f064209443f887ef0d0a1e8445f8ec519de05ec030804102020c8412887f10f423b14680417b87e20fcc08a8d2502561a4490c81490d561ab40bd8c2586ea0df434783c718491a3e16e83f107e60dd41be8c250336074c3e88827073e4f9434786ac99df01840208101064209443f887a11d8a35bc1488ceea71f3b9c020812f023633546b48d3d1af24836196920ca4431694a484ee7825e3abc6728ea91b3200f474d94331d763b9c906c2511deb1a44095840900c208e41f387e90fe21fbc4398685117e13bc278921902921aac35686b502ae1bec0ce82190ed21b9490688e300a220cc0fc8785013e14a2773c101007a356403082510fe21e8476281151a293b16028817d00f93a6e1968eba9cab0fd433e82da9c971a449104e2580c208e41f883f316a22d8c12e82970fcd2a2e1b9837d1515367e2ba85830c6d357e1f883f528e119ce34385ee89470144041415b8dba1aaa097c12f094634f4020840300c216d41f9815b19ea014422388f51086213442287f50f461fcc8f082630106093c607836f02e60c14369838f1b21056e6db8da9008201842da83f107e61a4434c8305294a0bec00e8673083221148f0815b0bbd19ce021843f022e19ca34cc0430082093c3f887ef109622fc20c86ab087e110436e8d9f1b22045c03186738322024a251c12f0082100c03085b504720fc41f98699049e1fa43f887ef0d0a212c45f84a3243623d420c843f0882357c3398d251d8a010c08b8063012605cc0c881491cde048c36e83030d161aaa339c87302561a4490c81490fce13bc27886ab0d5a08640ab84630df6238436e86730309357e4398061047235a46778d5f02561a4403187e709de13c42798463086e12ec6b244a3894635e26eac017003a511a251c4a3285a38ea251c041049e128c77a4d1b822e115c27144a38fe2212c34280610b6a0fc41f9812b029648c40df848909460c0c00b802302360352680c1171a6d128e34584a28d3304bc02080610b6a0fc41f983f5060a0cb417d82fd0246008c3458583055e35e471d8ef5238a128e201806104721fa43f888730fce212c27885f70bfa48c428d8f071dce12249fe412f825e3aec1968d98825f3aa42048d5900c216d411c83f107e60fd409782fb05fa048c0118d990d16160c01e82af049e38b43f488730fce13c42fb85fd0a363ad475182e389464ff2097c12f0495056e33183f5022a0b6a097cd59025e386475a412f80c216d43f591e10fde22fc6ac812f0bba198c08d94b0825f3aec75486dd0d22398419788fb1d0101866808d1b294e165c1718033025e0184a3b8305049e1fc442594a1295e3562030c12f28de346ca538597048e)))) (q (q (ReplayFast.packedGroup 6 0x156a775c06d26053a5e1ea92929d1b1dfc9244e81870e0d92737c1290d260c640a4927d05d9399e9bc85de9cb7016c1304e578d0618d272ace55062e0c6478f4e559e420cb47984e4d8722507a400c7ad10011eae3e087aa9c8f0c042c182ac9c87484491d4e3f8656072c90c4e3b8c0a18ca70cc5972389370e34186329b5348441284d958c06120a6c5c60f0909361e2fa848f10f635a4a2286249ad3026c24780c8831f063c0c582149abf0e441814d578b6a0144130487b813617d443d4d3d8b661114029842a99db17d42384beb8656392c0e588d70d0a48625dec5b527411e5e3cb87e48fef16cc22285e08f131fdc3c4487b891e11c23efc87d0f871f140a446998f8648ea1a5c491082d09763a9874b0e6d072636793ca838715cc2b884bb087205ee00d848281cf00e40198f14817f1fdc3f5405580aa04bc0bd80bf0b46010419f8d691a7a039c72b82510fe21fbc34288bf1c86362c0e18e4d24321a443ef41c387e22cf2073c5a30082100c03083f107ce0fd434c8db71d2e33b409482510fd21fc43f98685029606fc0e481c310f60d2c12e8bf9177a357c07387dd17fa227c2ab425d837e21ec1c9825d1c751a6603083f107e61a4c6ab8d95285a361c34c83931b5e2fac1a2938e9aaf1a4c2d1804100c20fcc0948d5704a21fa43f887ef102a1a1445f82eb02921aac1a281730da60e3c72d4d5782521a4c2d180411b52094269ecd690b4601046a88d3d1aae35e409482510d2636a63f487f10fde20543428d01917e0bb444e87df878e1ab205fc055025e02fc3ef833d284933862d18cd98082094205fc055025e02fc3efcd511a7a35e43498315025238fa05fc05502f604bc70c80be8b731dd41fd85b786621b8a05fd42d06d2168c020840300c208e41f38d69017e362c66c8d871b6636dc2fb869304a21a643f487ef0fce22fc2dc85b70d5a1aac38d871d114a237437240bf9ad250b41b483bb0b460104201806104720f9c67081291b5238ec67682510fd21fc4342884b029605249188419037e05cc10c8489087e340402881750f0a027405087df017d36a60948e5499c335a42d1804100c208e46708e571b52235477a8e4c9ad335a46c5832d1cad05ee02a812f1b32391c0bd8ebb007a04bc7228129062a09443498dc29cab1a4c71f4e479c8a01846cc8e47068a398418a93f51c8a36640948315007a0fcc3f887ef0d0a22fc0a48173067e3aec1c785a10d265262723c03d062a04a475d85a10d26094417588150fd138fe01e85a11b8609426bac48b1ae9389e98287951069389622980929c1308749b64ddb823603626e1c3f10fe21fbc34288bf029650ec3564da99b16395c19685a30082100c3a8875f0ba209443f8884b083223d421f84411a12391c021811700c6024c0c8833d28b238fa680cd371a02388234cc5a300824ca42d1840311ea1a6467a4d69862e0c546db4d5f8b460104201823904b64d1a6acc5a3008247123c9c79324610b9ea2488a884bb018411c83f107ea0b9c1df8bbf04ba096c3f287850be202541574d43801a0bb268dc4a71a3530961e08b3e866320fc4724055825e370c6e78d430662371c02a833f1afe372c18881291b9e100c03083f107e60fd4a168dbf07262ef45f5825d051e0a341708de919f6111c47a92a3108a05cc8f0838f0da6178240dc2ed10361f925ffc83f07fd2f2e3ba83fe91a70f345b84055825e370c6e78d7f00aa350c5e588d71be61a4c18c88d297971a146f983f1113a06fc1ed40559a860fc41828d7f1be604a401f869311a6235c342814b037e01541f048d38b3e0fc435687191c1101566f986930b3e00fc09483050776100c6a18cdd00c20f9c38c86ad285a234446b88d91b7e205434282eb05da052c0a481550732086402a87950fa2074a02ac239013a0154008487b87e20fcc5f58bed077e2bea198c3310b3e37ca198cd7f1b86350c1988de08d1f1e5c4264331861600fc0948061068a1a6c17588190d0a212c0a58149246210640df817302fa122421f8cfb022e3882097c12f066237cc09783311a861a3ca168dbe8d1f04bc1988dcf184a350c469887b1afe00fc1f883f30606008c09180171bc21a441828bff0d562f2c24484ab243637bc4268e4b0f8a372c0a58149065e08643478dc6979704bc1988de10d2230946a188d3060a373c43d8d7f07e20fcc18180170246008c01f8029048a35645e58def05c6146c278887d0f8a357a5e5c12f066237843488c251a86234c1828dcf10f635fc1f883f30606005c091802317fe1ab438c8e4b179535666f0869117fe1aac3698295007e100c03082390eb21d8c6ed85fd1ad221242b78d59083216b42da8611087e48846f44d69807e1f046afc14b037e036a6acc40300c208e4424856f243616b42da848b0b1a37a42d28dee97ff00fc46b86851096052c90d81bf0912036a43dcde10d220c1420185830aea357c6df887b1bde35642558bff0d5a234443984f10a36498c6ed85fd1ad1367e3c287ba97ff1c645ff4d6980c208e43f385b51bd219f4319487b90f63566a4d8d7e99ab12ec26e487b9afe160c6f08691060a21ec46b86ad0e32335243dc69110f533561f88721179738246e548d387e20fcc17d82fd002e048c011942511a521ee425887b0912486a43dc87b109613c490d851b0916498c6ed48d39be6) (ReplayFast.packedGroup 6 0x4fac5604d7381ca4e9a697c54f0aa216d42d98ce99c1a10f474f4b958202524a58fc54f0aa2388c21e8ed895b3111c2f04acf823e1382535c55128d2524a532d2dd0cdd276e28884e0929f50849c0841a88cb15342a88a648857089425787770eda18820a0c05b0b7610aa025c69125664862001ceb3028212249e58ee1091a35cc5358eff1e0a167c00181730a9e15344a78d2f006a36c45678eef0d2204ac02586ad0d561c6436985410a3206fc21f92c6809736c4759814109124f2c770894f1a5e3bbc0958f050d2200d42cf840311a2235c46c8873109613c420c8465087e110c025494f9d66050424493cb1dc215442468d730bf3045c22b84da8967046c26d41419d665114782859f2462212445f8eef0d2236c40a086ab065a0c946f582831ce9012e0258ecc813f08942ad889711261f244448795030a14a404f8103018d05060018f051dde1a442cf9231108621cc6d8812b09de055c0a0884d0f5e100c67486b509660c94352813d0bf23b8428f894f13b60894556c77313bf156c95286e493b732cc29e8b1a929f150c2a885390a762c8c58f894f044a1dcc2ad80e924a517e62439229094238dca108d728967153c00181730da61a442cf9231108621cc09584ef0a321ad40ab8849117e21343e291ef19d2150c90c86ad04321bec3b484b30dca05f422b8d2e8967067447188dd106607e445288e1013e12cc2fc84708283050477744f591021f3a0a0cf050b3e48c442188730d2213c40958db08023055c112876d25ed000e6d884f51dc200440528e37013635cc04a800d0006512442687c502920c14782831906560cb47298e931bd60e8c12b857305590046a24884d0f8a3acc6d8803f172a13d47708aad0bea122c42191ef08e63bbc27381450a3e11c4203814119d23c14289851515b234bc0258ecd09ee107c02984b10022276c4ef87732379012e2a78551087a10dc70d804b04720042377c0630ddd51265568eb309ea3b84245841b288b00fc6d8542580a21e129d9c78f10912ab677f8aad1ae63c146d88acf1d66167c25581410a9e1544777812b0a26136c08b8d2f2546512422187191d9a10d493ec57128d92b3e182832d28492ab65568efe959712349184aad9e0a36c456780371dde04ac759921b155a21340df81cb15961f1474985390292495e18283e495b305040c88eef1cea04ac1928148959f13d4770848d1d652b2e2a681bf0396150439a8e9289eb13d477747c38f86213227ac54d0aa213d46b98a65893a49c227ac4f51b61121e2a68551016e183c24344f589ea3bfc447c49b24f913d627a8eb3006e04ac204930311ed13d60df84f5093248a475944f58a9a1c6424c8540828305045328489155a36c47598eef1e0a04ac01f86912436210c42688730f8a13c40a486fb064a13d477088e1093e128444788891dfe35cc41f88930e3a071c476855b156d13d65328489155a3bbc78286911b6204ac759921b108621cc278819d02821bec8f7803f08062e54674854f0a86154425384a51ae63bfc0e3809b0e3a21ec2578ecd087a112c70d84370472012c3c244af89ee13d425884af245529960a087190a9a15040df8a65155b36c47598eef1e0a00fc90d812b260529962a681410e3215040df854f1b623acc7778f05007e4f2c2cf812b0d22051477087c10d0a123442488d71ae610640f1843f1d261464195949882832b2c77f814114ca29ac7594a6582822b2c3ab874f158e1cdc0a08ac3158e14f4532821f0a9a2b040ce8acb1dfe0eec78285551b623acc4498895007e511420d88270fa60c6442181d31ca6495c8f48aad283e0e8c71b4a6ba796122c77040e981d203ac3c241418a722b5429d8a6b043e15345678db109122b2c77f8b951e0a166456c86d328923acc7778141083613949d94ad995aa2e5456c86b50ee6156ca248897064a237c3724acb8a9a1544252927d1dc2513c5678acb08be2b1aa27cdb10e6a3c14749832b1e0a51267598eef007e167c0958691285d51167828eb3007e486c42687c5029204ac777540987460f720a1d409028550ee1d183da8f2701043c9542f82924ace95986aca85b0d8c1b282f304da1632a12d4231bd52e56a128b951cea1d3c2a7875d1d6636c47778f050dea04ac2cf83250a3210fc9515425972a1544a128513252e023c26d52298a9a1544938847f090249f46b985f10af6006c77f86ef1d9a10142cd93cb245223daa12c4a51d66129c6b9803b080612242a88eff11ee21343d784991dc2026ca1280c90202144c2705425891200ec3318f30a69b03b49a653f588a648ca987c21f25d52e565ca84a5172a4c3c3318eff091212642538ee11d6635cc01d8f30a6071fe40a24b95a61e4c0c9fa854f17294fd69fa8ee10d065092a13c12b249f1a4492754259dfe123c08d8d72a7eb4f2c7595303a606154428984daa79715342a8927124fa35cc2488efea71f1de4320822726db4ba41ff5329a5ba19c2987c3690a9e15445d48ba7173e1ddc3208671119e20fc92c8b78a607153c53e52e9a5d220ea94ed3350e4922be45f88ae9a031a4c09484191086213442488150f8a340293ec54d0aa24926301847ea467018c21b5221a61e4db2908c6b502ae1dd41be83ff10721f2444088df030a13ec22286e4a41b1c540dd83b69e6317d4783c59b24653bd63718ef1a54a)) (q (ReplayFast.packedGroup 6 0x31c0ea80eb1c222c7c3f092a3064a09d23f0ce11027232642e88567018e1f840ea45d5880623d44218873102a111c18c8d25254605d42ea47e182fa09d613a88ae818f153c2a880c68ddf153c2a887e08acf17442b380588ad3153c2a88ce88acf03ac09c8c990ace483c2b4827b115d175634d82eb09de0d3c35e92c08ad304e464c80330b2e09443f788bf0fe2212c2a7941302e615a421f85190da62c7c04286aa8ad310647064567865a2c7a290c0331c3113d62a7855119a10a062cb8321241e002472841399b623292075c12b196902163488cb4809f17442d685b50b66013c64c86ef00b216d42d9804f19321754708808504ee03aa042c321050222ba027c5d100b216cc2da8d2f088e00d467385b10aba15942a184191086213443987c50f4632d4042812b09de0514278819d009d02162da85b30baa32d46978447006a157420c884310e6159409c84f102f216cc2da8d2f163e175409c808519ce05d42a185b10aca111c01a855d0832210c4398cb509de13ec44387dd110221148f085af0a3e148472988a7111e1b6c65386670bc903862a785511981021622380350aba106442185670ad201343c280e12925013e04280830436013c02684f509f5175669785b30b6a2c7c68e803f0baa03ac2d985b5195616b42a7855104ea384422584349a8300fc20c8843102a04a417593cd2545339e2a7855119ce10f466f45d58aba175268ec5d100b11756700855d0aca1754a034d05807a0522668ce87087a381a660ce49087a37fa65ac54f0aa2385c21e8ec89957174402c85b50b6622bc58f86dd0e9e1d742e886f5196a32642a7803102fa4a5c28c8cab087e00248ff8082996b16d42d988af0aba15943a7854f0eba174473a8cb519822c7c37a86dd0a3210fc95d8d2e998316cc6d88ec91cea32d409585b5115e05cc0a4868511ae2c7c2ae856502b532d665a803d01d532d62da85b31b6209dc7084cab8aba34946974ca584fa384264cc54f0aa2347421e8d04915f153c2a88e69087a380a3eac7f50f311d5e3568041257103ae2a7855101d51a3605582aa841701449f7405980b235041058db50bbb12a42a886830bb90b5e16b80d6841701646a0868d0006082c6528d9c841707546c082370eae36e410580031cea165c20387e310963674020848b082d1d5e2fa85f71b4e121c6c4468d88ca369a0eac28303a9177608d84de84171a446d641d580063b8402c874f0eba1bd42538db91b261b742c98e75008e153c2a6855124e2369c203820b1b6a17741dd81e301b602ac6c48d9d194a122c6558b1d193232c4209821f03aa144c42187d5158a3b4c44081570d221a3427c45dd9b6a36e43ab874f0a9a15446cb87370e423304668845f1969082e6dc8d930dba164c73a804728460c141058dad0d2214f431a86630d5622bc2ee420b8eae082c2a6854101b61cd40558d97076e4a8277fc5511ddf129c2594ee180b23502769c23b0b22514a766c2ff07713ace1bb8e9383024b841fd4d8585b218d202cc059111e016424380031b6a164473a8d89047617dc6d68db91b3a10246c24deba6f2303a6c2c69124ba23da66bc6910d55329e2a785510b6a16cc3f04ca5994a11046d14c93909a1ebca314ac185b609ec16847d784361f5a535c44711d11f86769843d1c3d1a9e223948c89ef159435544b18c0a0ab2216c11f09b503ae2da85b3018f36f421e8dd8813f08ac3bd83ff24b64b4202ccda701d6367404f84a51b5a00ec0018595091a110420b884323de026c6da85f508e6147c73a884d0f5e21ec2038cd7019201646f58237047236041398d8480b300ec0018595091a110420b884323de21ec258884d0f5e213c04d8543085a014c02c80cb04361f84086409f9b3a00ec0018595091a110420b884523c2212445f884d0f5e026c73a854d0aa236e46d68691013e176c35386630e32137c2a08101037e031a04fcd9d007616542468441082e21343d78843109e026c2038e7519ae150c2a686d30dba1b6c6c985fb19f2014c69e842d096213dc5358513158237ac28f851d13ce24b48de809e94d7324c4ea8dea8bf7153c22b81910a3103ae0758d9c89d71e1427587e681d7000c6d18ca51b4e123401d85950aa2153c21e8d851cea48c442291e101d614e46d88cf900a229aa075cda7091a00ec00185952462210c8f7884b1b46329474985510a9e10f46c28239080e39d466b85430bf6365c6538db50bea21ec3f18aa11e621bfc38f866501d5329e2a68203041602ec0f28eb28bf7369c246803b00061654918884523c2210c8f7884b1b46329474985510a9e10f46c282390136101c73a8cd70a8617ec3f184710dfe17842ef87710c8203aa652c54f0aa210fc223843700c633e2075c84523c2210c3fa85e10d6622a443784b901d603b413045fb891a00ec0018595246221343d78e93013615342fa85fb08ce36d475983bb0aa206fc29d80c7194a329c114928e9d273a4c0014eb3894a1502749c5510a9e368c21e8d851cea335c2a18db119f236742468db90b260144017809b088e105c42188450fea47bc8f0826304c211cc23785e10bbe1adc07686430bf61b6c99984b89ceb153c2a885b50b66361421e8da29ca7153c2a885b50b66384c21e8ec29c6f4e3425b4deb89ce10943c24db18a9e15449fa4ad98b2a2b62560c54d195a) (q (ReplayFast.packedGroup 6 0x4f2aa72c1552655538e1778e969c27055470952658ee64992a70c41f29bf1ad427d5265844a4992a6ec7770aa542466d3900c9b5336a484850af8bb242baa6dcadf079a2d82a6cc1f30971499693293cca7db111c22290ac80fb4fb403e54d78b664d2aa6ac0412461534e3b187610eb60d9c1d68214a9a31a3488c54cf8d6e0dd437250af8eee42bc2ad5387a70e0602a66c37706e22cea7edd1c91fc23f5c2458fdaa9971c6c4524f959f363e542478f1aa9930f249e554c78af215dc65a54c596560df453654c38b7610baa60c48b083552fe09584eea97b00cc290844500a649323e5c7cb030952ee0b783649d6b3ad43f454b9803a024aa5bcf9b233e110c8d55437a86e1fb28f3c8b5117647a43f991e72389041e2ad8639020d396e2dd8e5aa96b46cc7fc848d233d518e01c880128c539561238e551e5a0c547b041e787460cf20c3c03d2389060e0c381e7030507460f681d0a95f0cb470b54a7903e384a209cc0f26f2104aa52c3a307c152862828518a93b45a47b7844722ad42f618c9000a12342f48058319212151ee054947aa18342d47e1848d21814fee0dd83b89deb01449a148e39caa3d0246ec77504464fea3c6c3fb06621b920d4c6a51de904fe7c98f9d08823e2a051c6a50ed203942a582210dc6238c46e87cb10de07e41f588a50302061425b812701461bec09e813f00e606a43c6549980d613fc21d537d82aa4df2a48c7c9103e237c709818106321b8aa46c7990101522e3b486a50dc548ae35b8155245552063b9947f844a156a9fad3f516be0dac5c0509da1364274799547d8d1e21faa3dc1d701a551e624588e8a8ef1bec452547190060982a36c7fd10ae4942a34c48f096d517e260806d08710d3e40f834ea583005496054539e82110c85e545180a6524aa27cb8f06fa2dca9fdd3cd27f60fea84ec443213951261b98a70a88b1d343ad85e90de919a63b88668a84700c479b541381d22342939c22324e54fd61b7837916a14bde09e92f6a7df2dd49f5c61f17054f9620f84fa839b06040f681cca32311142239190a7974b4492d8840a4e71dec93953b7a3e202029c6c6a522d94e0629d84dea6cb09941b2536384ca39229a9c6b70dc94d0e01a9342a68b12640e1534381024cf63cd88e8a66706bc1da46698d6e19a4372931d91be231a857c899119219a25b8d0af07960ef45b850af96c60f145c14fe79fce122c7f24fbf9f7e42bc2478fbc9f7f12442458fbe9fd712347f553118156035a982cb9d16ce0f045ba52c18036024a3d5c7ab018946de8d191b7091a3ff23eac035088e01446ab87d501014aee0ab932aa567018c21c52a58d2604a41764e679cce105a938c12905d5494e46e86e2915b100c4564d4d80663532914c59d2969390e01c8e428d3300e434c51d584424752550c59b1541056e2c9815a9c970cac7254beb8b322faa798c48b1e61483e2cd9342a3ff088c9b150eb8b2a517a728c3211ca140be11093b69e0b089c9884e018b7a3802770c22926793a3601c91c4828b00f40a24acb80762b2a43fc59510fd3a1e1f88e8c9d0303b49a94e75834e4c72729c2272681393e114929e9c47168c7114dc582d63712724c1631d01039e02080e69c7f0f1c9f24e1b843a4c1247bc40311ed23d620188f491cf08ec47348d5846e2352420c77b1081002e0058e1a9c47010420b4e1f87ba0f940d783b894d716545354e178b46334270ac0990bee0a722dfc5bd0b7e1d92709c6b7069938462ad93910971381e19083251e81380e03584369c0317fc2d2858c9bff171421c4dfb80ce08526e2c26b06c936d62da82609b5336a418b831520c536a6817832d2271369e6d3913f065a40c26d3c317062a41b26c4c447088643aa6a6d24b00f934be2a880f30429349611181809417087411382231415347632b858c99d3039432084b899cf126466fc0b50a5a1212668c0411c29330638582ef07aa0ed4102835e996b47440c94cab833a074a653c21f03a1074e10f81d2994b08749a24c9986e60dc45694b1f8ee64f1a4eac405109e1f9c2308d3c85d71a4c175492d8ee608949b293de914f0cb418c8dc490ff110496447e18aa2046c27046ef825604a472745f9825650522eac03d1b51159e2a885f88a3f21fc46e414586420942075c773279d002e2e88059010a383422085d101d6165420c884523c2212445f884d0f8a385c0278e230016387c0a2851f0656381c39a948a8a3f1a442a6921908571ab413ac1bf0e3215020a2c00b094a387a005ce17010a383422085d101d6165420c884310e60514711869109e209d4709851d0a3e13bc42388b9109a1f144278cdf080a013c24585f51da61f9c6fd800b046e08f446d8dbd1bfe10ac25385390a76353471f8e07066613d61d183e2885717d42a189d513ce144c215892c84eb0214202804f090e223c6fd8ed31c3d05160958e16827314ec26c40eb807e01040ea8dbc81c300c4a404085810a164c58f4085996a15a409c8c990ba2159c06381d501d6021407085d5163d021658f8567018e04e464c85d103aa02140be8283115d02160428569080604e464c88f5109a1f1422385d10ace031c0ea80eb00624a8c0a28305065606fc27a82750dde1cd41f242758aa2153c13a843d0ad2100c09c8c9911ea210c0278ed3287637ea13ac5690272326422385d10ace) (ReplayFast.packedGroup 6 0x4aac5c5544f8eaa1d3439b53298ab2176499454458bb219c29a7c22b04462af264cd5612aca1dd41fe49c9993227241be8aa6925f513c53b4929925224ba933c2550c65323e3bc83fe9373168c9a7492992520df44dc407980f2061255dd4dd14cf4b743364a63894a047c09082d905a617fc31982550b4a298c1c58a670525298e16c85ff0c66511453186130a7a18ec55d8c8f16f93fce2218ff2991f29843b992df16fd2aee55d8c8f191644de1128a698eee4b7a531c53d094a55cc08f812105b20b4c2ff863304aa51142d2829314c6299ea61819294c717fc3199137099e184c31d875b2ac255a43ba95632a6e299c933877507fe0ff41be8a6914c5299e3ba8bb10cde233c41f83ff07fa0df45348a66aac7184c2ff8633226e133cab495610c76558cab8557385b20da41c6838b2ae35584309863b2ad21dd41ff883d1076226c464866f0ab62ec2ab4d5610c761d6cab49564aad755ac576466b8ef219acab7d2e325f555b61df8b6caad70efc5b5542d8702544ca16556386fa0dccab1550f8ca2543c9495565aac255941b4956b2a6e4a8497a92fb19a555aea158a84aad320f441d889b1192155c66995678ef219baab2c3ff0ef22eda534c3bf14e5298e5318a67215e29a2ab1caa5154e42bc554556194c2088c10e8a6693933264623492f939224baaafc86726a106a63b981a89de31dcc7788b1ea917081410680b923a1181e30384bd08fd4b9611480c325c90cc6198948a81470dec35a815701454cee02d8262a39b473499d555da286452c245914693a71dd44e9554980860352524c6fd149128761e083cd143954961bc9524aa8308ac2ad48b7916e188a4efc7730d6a277a585cb0b155d29467b8844322b1285eaa08a1714a20dec5094a1786ee0de450b5541969629041be8a0eaa6b550428254c382c6552236fc8a50e361b7a523c2ef2a6a0ed23c6c6b706e61e32522c05b2985290e02180929423290c508837d06ea2912521ca51142e0dc45234a1f8eda384250dca1f07960f3450d4a1f943e0f2452141cd843204f40e6555b843a556a925d24b0105556e1e4878c886710cc0374e1d80263872585c37b18010f161e28b0aaab317dc5505557888252aa0e9c19b03a524a64dc83731251274e3b48c8c9393274c1b889c8aaab45a47ef849122a90fee3ba83faaaa7123482c528f8c3e4a3aaa8d00f06324252644c7730eea3222819c31720651e363ba878caa9f03c403745b78d6a16daa1acaa906e62ae2625cc4b28695526034876094c308ac10f822514c14f566e293d4a41f483c29051c38b8a10d289bc5712a91007e00f801b002609ac8e9806ea2370c448904f5da29a40dc18c911a934f44dc89884431eb924ae55e837d1941249e49591c316960df4493492b934e274c1bd892aaa9b2adc10c8b12aa970df41bc8a9698730de461c55498ae61982a9dc59b26851d863b187550ec21d34a9d55478152029c10a55458026005407f5543826a0e9417d554180ce10e2a6cc6b5083e536427d46098c120aaaa9fc0b3042954f696e94dcaa77171c138553986660ee2a9bc2ef1d2e54d61028362a39b47349fb5533803610e2a98c19d03f14e263528773271146f60ce91bc910b1824154482f910a20f21cec21f03361564417839caa5f011c903533387a60bd4999549182aa1adca4849b992560dd44dc552d848a0d9aa95c36d16a154a6437883ca8bf1714a2f5527883e156c9c89318aa4b08741e483faa9930de4a64552381c62cc2a90c57d0b0619820e8c13d079208641fd8839107a1f243ec81d0a417055435b920aaa3f0ddc5a5551d881607244bd551baa362b741df8b3caa370f241de8ae0aa1f06dc15554a78eda04f4a8747cfa94e1f3aa8cd51906cd16de1be93bd0d4a16daa8cc205077120663d08818aa2f17fc3185515835e0f4c17783b4aa2709041228360aa231d543a687370a723472a87c2190ab6225c44a87c90fa607460e88180a71353d42ad48eb87d61bf41e388eb0e494b2e71f83c703364e222dec5bd0bdd34762ff86328cb7196c68e518195de0f345dc417fa59605fa7f5d1811fd645daa86c37116c13a4e1bb8e92aa170f3c5714e9384463a4a179c38105e554261b594c885e7099417952f782aa08941b692f6aa0f09941c494ba9d2704f41e48e9285e70bcc1b055058e9a1d6c1c686f4aa072dcc1b88b52a85751cca155501924224942c6498f9316263c2c654ff930226142c654fd86e64d4a293c705034e149a8d3d0b9088642ca212c2252662225c44087c90d6a055c27d93c10302109401880809f1b3e348d38447231553ee3b68552a9f303fc10a54f78d4a1dcc2a994f5912e225446f88c10dc61cfc94441d383a6155273ac0af055521a673a88691d014aee1128155257512e6076815d097149ce1be92728973107c35e84b8a9e7362487254f18eda4caaa77d4ef06fa0de453754ef94ea0dec59f54ed82561752a75c3cd15d951161c69444a4db0e04936520ba4161b8aa74c3a305514cc63b9855aa59b030c57252bba59a1552936c2ef243d05be0b78366994f04f41e79399112e22543e487d302fe07b465350919b4e36a422288e29b4f369c84893312189074e93681d29cab1ddc95d48e39caa238a334c5d90cd14cc618c832d212512e699884b898970df41b88c4a8f8f1f1c0c254e7879a))))) (q (q (q (ReplayFast.packedGroup 6 0x373c030823907e20fd45a78d9900aa00f4a4b8b2912c6096c59e830504921fa43c2812b1d512cf67578d991b9e0fc474d8b3c969f0fc41f98b4e9d5f01841438eaf0b6a580472282831cc20d141428d1500a2098c3fd88172c0a3aec18682eaac0b5804722960382523662b00d60105063982b00c061025e3aa4a4b8ebb1b3210240958037064a4bcc1428d14a5e708e4028817d25e557fe2ce94b32b3957f61b88a82abf72d545ba8373173557e62da85deabd7088c1138a148973192c25c54718bee189a9aad3552841158e11d80990f09157e34884f0853b158c2af855d28e20a722b1d1c51d6a1fa42b191e905394d262cb852126921fda75aceb52389496e967925b191d4ea607193a8a66b170421a41b5837206d2392c0432bd50fee392933507f506ee0dd8715076906d60da802aabef081c297531583764c52386c70d0e22163296ac59f25a957d63f9959cabe7011c06955f18076067c42e84169987152c2a380a50bfa11d265cc54b0a8e15242a28cc3086232e20adc32502b557be05680d6abdb109c42788ac996f152c2a48545196d067e2a58547033d4b5620c92d509db1a442a3854909d957ae056802aabd3151c2a4869108364b5427655e78a96151c2fa846c884f152c2a48426833f026c23740a1a3d2028414f819f0f0911ce2fa8472abcb00bc04055e390b21fcc29046a78b6a014442186a70fea4e829b8c55926e213eaaf0c7210b32188a2fcc0ed0bf11f3e093812502521f3aaefc3f30d8a1d926c5c0b71b15577603695deabb71b0c37a51c1a38209c29f6d5db065a0c5c8165107a20e442c2228f4ea34f57749f691a6abbf173421c55dd9e7a3cdc2208f38a73b0eac9ce55dba0120c6484755d98d3e0bf2aebc5a1280d575638583b8a4c7498c389860f076d4b6607692d8aba716942f748f98ef223e2ae8c6c10d7e1632ae7c3ff03e620e43e4939eab9b089c1b89377205d4ac63c092b10d7e1bd20ccc2270331572e35a86e48f4b35a43d2887a8333066408654df82ae537a9cfc221273d4b869708c8eab930b5427155c78e8619c2ae2c37d24b142f67d083191f6d41fe85e907eab870f4c9dc494f8922253aae0c435238656fe2e48764a2bf16fc2f743bd97f60ef2528ca5122bd56f612082d0ab6b4a2c16855a984f656a2033c067086d202e11383fc877b31a41de8c56857f190c337880b057d51163b894448bf3192c9a885f9057d231e32087710bb219c446388cd110256d2addc199021556e60b18192828700f40a155b785220a3c0c953b1848216042bc823f276156d643794d8ab67176437255b196822dcc1e58b9092df25bc4b8802aab5f15c42bd8630984b2cf46128b4ca53b0f2c3b7929d277956b6305847eab57180431853298ee24ca2ad4c27d0325569e3ba88f891e74d349a885f990de20420a6c77911e60fe20a3c5a30bf100160a68005028d569611b80512b4750fc124530f8eee4c3aad0c12b025244baacfc7770eda3242762c0311d89392e2cc8e4a97d700dc5f5557d8b4655f2aa6c6132a99274e3b989d299131dc464442f38d920bcaa83c6c52a0d384e1ba8e12a633192c98c559d8b3a3a32999c70f266552ee36794ba89d7102427544af8a9612ba71bc54b1c6d27562d989d4903708f440d559b9fbe3f642208fd6a5cf1cd41a04c939926105a0bfc22502fd128625092e696cf2dd45b38ae6a9bb02cc1d68135037937fe0318dfea5c7061497083f6a573167c01f92b90d5d29963bb8a6529b930be0ab8c2e97ff4b8c64748cf8ef2088c5ff88ceab330bbc32855978bea17dc87e5595a5562dcaac9cb73013e2e2aac8c597088a014c926558f8b8a1304330556baad62df2ac6d2e325f5562e78884471fad3c5e78b84411e3546b62238443235948461119210a5c74b8cab3544d814a5132ab2d56516fd56268e892a8ab0f33849b3c5a300824d9aac2c12b0b3e4a8aac1c59f21895606028805320f155fe67093271c4555f62cd8595218555ee2cb859d0b46467aabcc035244555de34986acaaeb1a443564d4d80a23532442c3bf110955ce028924c859b0b34304524d8066493412850ed80a6014487655718d2255b601f92228b7b14e42de5569807a3c9aab0c59d04a14d5e2fb809926ae0322aa6c59b24e954469558a74a98f09542d54c9999322dca530d56114c14bf61be8ac294c750ac53a45bd8a7a0b6453185bd2a0a174428a92fca9872d8c0e9c21f03a54bf631d92fd14c22df45bf92eb8eee4baa97ec74d0eaa1cdc1dd863b25562bb45d892e98ef24ba497e470588aa0a4a2dec2d90b7a1c1428984d8a89349bc9a6520ba7224d42704c37315bd326657283bf16c916f638285130b7922160cd8e088f1b08743c645bd85a6298c64c88850e0a0e2c047823101e60b6408d84bd241616f42bb9511077626164b692ab1309482e94d80b88b7b0e2c0c9815f02c2530c65282930092531c2de4ca5847e094c0154c998eaa1d341ea873691c350aca248a8490670dd49054705aa9a0f641ea83bb05b218ec419853307760f541ec8a6116fa2e045bf87710ab6224c44c88891192510c5ba8b6316f61c1407588e10cdd20ce16c85330eb6326441d88c9107a20cc3ec863b25562bb45d89567172e2ebc5b58705194a238624788e0aa9b298ca274a6194c255325b3c3bf16cd5596ab68aeeaac7) (ReplayFast.packedGroup 6 0x210cb135631813617f414f53af87d225b271fd3af1c7d58be3628360ac5b47bcb15c843159558a60d783b0ac4f168c5655625863633821bfc3ed07d20dfa9a3c2370072026c9a353db846e16742fa93db04a11e4e2d18792ac430394b1089ad2c022652b11c76d2379588607180ed122e133c4d6561f8cc612b4270561d80661674a5991c4ac3717d424586249d470bbc1b0835f0ea63a8ab0cc6a714d5585e0148021004e00644b754798b3651e2b0ac9992c02278ab09c59b0c4a489c474533da67a020a99dc5bb2675584637a87530e6d583e113960f021a037cae4560f911a485c4cd43d7804e161415583d6ac1b08a408553ab84524eac2ad560b8c8629a29bcd3150a810c3e9bc830eac1324f40e48946ac0f1904534560585de0ce2b01c3c727ed580632f9600a50708a494156018816103407e84c4ab93102c20686530989571e3aa84c4a3eb03f48fa478985de1e22adec61f14d1079e0f38340a18308b49dd4fbf9f7e4302ad9c1a70a5156b685b91590642416aad2d04d21520cb48c455a3ab460ca418755a3ab4640441899002ab470c441959096ab071cbc3948764a39b0f1c8e64d9589763652aa2c4c32a8937f62e486cf1bf955f677d84911add54c6248848d1dc54fb63be86f49bff194c6ff44e9a7da13a22ffc5ff0c021d92a7cc15506ea4f22a35d54729f151962d1946497eb219c98c4aa995522fd41b8836d18195156abd9383aafa42d42c890b297eb2a7c1b58ab895532fd4554837718654b1647b803b2705490e04d80c8a25700fc20b448381e603bc2414e678d260bb26a1c5950b6a399a1c9c3931a860a7a3e3c1570f8e537a879c53907c9423e9218e229bd708a499844f98d6a055c32080e5096e51ac27c4ce5a58a00120b7c6cf02dd215e2238deb14d513a667290b6885f423c24894551eb600bc217843f091e44b424488591166115422591312256164420285b300a634f4a5584ad0cc6185c42b920109be08e487981010fca0264040879909d244ba847c491085e423c225912aa11f12443f9959d211e1e8ca2a8f5b085e10fc141911d01c240b2a2ac457085d13a60298409109e1e14274941681bb12f406e54478a5a06f242bc491219a09fc139913110ae423a966d2cd1455493e25d8e02a3c7006c00a9446885f51542c88491091e44b48f190cd047216d4a9890f3013217dc2178f5b005e0144816912f226a5684204924eaa7f136c16c84d8885f122408f84db0922478c866848f225a12ec895805b080a12b4a2a953121e602642da8239225e0a1484780392b3a1fa442787851da613a421755318912480470284ad2256183c15894971eb6047cae454979a7a47cc6ab51e38922123c896945b22560964a2a827304fa423c7ad8857ab3a1fc442b85b3080a1644248848f225a122401780531a7a505c25685f9240243cc11d809923c644bc2748790a8ab1244898945504fe4332295c60b0a561212a2dc4bb2bb951562489131091e44b4244945521e61a1c30782d309c5183e05b860f0555515624891310d0e12242489131205a00dca2a912b0132568402d840504721e143cc82911eb60a3c271911d02023b12a2ac4912262123c89684bb1c1d50ae05884bf0901383e2448e0ea83b15f42ba85eea80314acad646198b321a4430c9574a7a712ec21c538f8d0e138a9c5c0c300094de618b8329065a40aa187c30f062a0c9c894430fa09e0c3c81a51df81ca08741f4854b191e4e3c41e95311076232441e886f0f6e1de411393d30c8203942c884b7021617d405e862723be11ca9bbc6b52b654d7e0aa94551c253ff61b88bfe9d770dc49af4ad785060cea175c7352839097e40a82390d2604a43f3878504be0baa363c54f0d8d07a634f8302821f312c56b4109821207a40874eaf8ee220e441d88df1192571c3724ea987da05543ee4ea3840a0ed274dc45f0a51222e072938b19d114a62ad888b0a51398622584c49c8b4de447a4a1f8c96287a716c0510b2a111ca494a6794ce4b3a461c1e90e76230a6e7c2a7015e54fa54cca992a3e2b1254cc37906fa2a620c1c1831b33088c9bb4d159ff21b747fe4d058bce17a42c64a638b0215e42f748e191c2298a672c24727da44d418a905a969f168c2cb9154967b166c2ca859f237526362ca958292c700e41289401018923161dd88c492b315ec2b985ee92a7090cade47898d8a0d8a178c2f106bd0e6e9b081e487331e2413042e59d5e373c1f9896307320e6ca4b80391b320b947228ebb065a2cf459d42e580c20fcc18a8953167608e417282df04b62564ad1495387e60fd459282df164d0e6e757805487333abc02a83051d5e373c01c8249169e3914b0187e9102a0e645a78e45060a0bac75d4399969e391418289631d5e373c672806107ce0fd417283451cc2366402a8ebb007a525c46a87e91a0a345420389531d46516c716838b071a0e641cd82b50566248c4c682230eea48aa68aceaf1b9e0184ad2828d1a293416030823907ea25ac595825b0f092d3e6cc83f31d5210247578dcf025e00e4a4b830500c204acad28d15051a39845a7942b100a3aea5a7cea908123abc6e78061025e00e418294970256569468a828d0522519a59ecea908123abc6e78061025e00e4a4b812b2b4a345411c83f504921fa43f887850d0a096c595828d1cc20dc468249639d5e)) (q (ReplayFast.packedGroup 6 0x41748c584e509ce00fc207942e834f0de435a894b13fe556c2e885d9140a134404789f5083e135c0f8845f13d504ee0078007027610944b681a7096a14f449d44b58ee6550444f883f04560de41ff41a78ee6550444f883f0a66069ca9289b0834f1dccaa0889310ce225c44094c9096a2654b0089ad29b2069c320845f136a135c4d544b584561dcc29183eb135a134499489b4884b144c4b841a79126219c44b8881096904ee3b985330a7a16f44b6822b2a8214e428988971126220443380f3034e109409d89451282117c25ad4e1083e07cc25a442581e61dcc4ec89f307d653644ce864105aa28020d3c0f30ee6278c4eb83eb29b2266432082d513d904ee0ce87732a82224c4338897110208ac0148021004e006409d8e9b0e8253644b7413b8b7a25dc079c40b081a58fa007c00f0d45015e29c8006801f001c007853312f9003e03a800702ae1a5435a84f30e321dcc11280570202146421f800f01e6061499888971102237c9ef94df0dc61b9427280530b26215435688d70f42109202bc13b11521a54279800700ae10fc28c4057844a055c2a4933100ae225c40f8893121e4ebc0d3879501ca038c4a296011271069e0ca81a7127e3a5ca7182dd1c2624f202bc2252662225c44093df09ca1dcc0ab819d00ae4ebc8de40578a72244c1129331112e2204a6f8057113205b43b987192c2a039406181cf11b63bc442a89de91b705f408448558b26215446d413b82ae22a434a84f3000e14cc9d7893b027626c448b89b30a321dccb1091bc82771a54454893b02ae08642798519136624b43b98905275e001c38c8401099e26b449393e91de2277c09d81370a661a442c989b10d5a504c8de48a98a7a001a420d2e501860c740e746958d2a1a8e2c485770b0a15fca804695800e14f434a837b02ae4fa403a4695827a24da003c0071325191e800901f062e409a322c3cb06f2210230cc07b027d148e321864b136a13444d644ef8076253a003c007130a25b4249c3cb12b5118e1388292800f001c03a85130716264c4b684632c024aac115876d0a1600a4010802700320eec1e0896f12f625dc4b2855b112e0cec44082ef23f6257a231c38b0a26118c16c876d0b1215dc2c2857f131e244c9ac95a71132227c1b9816d107e257cb078e1b02c601c494a893688c708ac2c48029004215dc01385850afe00644b7898f13122554321932887d7192ca934261895a136a003c00700e907d62a4854713f507c6205840d1f1901d62c485770b0a15fca7f4007932601d400341ed85de0cea0d1c3c7255901d63b6821f0ab6227c41f8e1b12d9001e4928007002316242bb85850afe263a003c007001f1f2444b9480800f264c182840b00ea072407981a30a7614d400386b52a39001e112876d0ab6225c46f88810816072420686e503da001c0078239047a2434485890902ae0044a6f93c902961eec3e0884f109234f447a845f225a438c1a9915083db1db4112855b112e237c37186a30d421b944498889110210040f887410b5e07b49e48181006207d49ef89e513f64b4c291812708c64b5c0a541f5806216bc09592190f76213c43987e709de191469e94de83db10040f6815702a227944fd92d3260213bc231928683e31db4112855b112e237c37286e311262224440889b0a8a07c42498261030a07d40ab83ea892708943b6855b112615140c0801103ea0faea3b89fa83e34f7c4fd86fb25a607c4454426180621a8444b888111361004206812b24321eec3e0884f10e621242af84ef11ea1beca6f88a900a634f475084690f09068e112876d08022404b04894702ae4f240c080310a3210fc2ad88971126220446f886729be4f7c0d186e30dca16cc029812b0d4648643dd884f10e61f9c3c288db0abe11ac0748645096d03ce1be896c80eb01d41ba895e80eb08943b685450802102c2ad88971126237c03a888929f2061449e8907029e07b40fa815702a214ec29a89c1137a270c28286fb26024b4c35888a508c6068c37186e50b5e13bc351928680eb08943b68545060a100440f8075034603cc0aa86b71c26533c9e681810dc608f409485930b6a014401892190f761fd440a87e70ab636d473388930c8e0faa079c76d00ea068c4408225060a100449e89070a7614d42ad89bd1386225443280f3025600c40a587bb0f821a14439884911ae13bca6f8b1f2b9616cc43f86a30c32275424941a38d2a1a8437140f3844a1db42ad88931112102c20681810022053c0f689c12602141c282845f13761d6c4df807b098a03cc48c4075903e2204112830508164f7c03a818102aa2704283905520be110c4dd4075844a1db42a284010062156c449889f04c2049c0a587bb102a068c8c681a7034a399c48389c10f0a141c03a89ba9ccf1adc7098e670dc5068e200840d262a14d449f8901127a068ca1293cc84c32224018840d25a6463498a8535127e582449e83eb0dca384c75493cd056e16bc094804d04c2052c34287fca31b102c4fd89c30a0e533c4ec8445088e4632b23c4452319582620586b50d6e5822173c64b05cd59162e8930eac871dec3b78a06ac831364271963f81e61312b1ec76f033158ee20f9318ac6f1de4338539b8eee19049cd561581ca038cb0a539bac6e22a29b5c3cd27364dac9de563985560ec2b1bc89b25fd58d61b4809eac67) (q (ReplayFast.packedGroup 6 0x233cb1b40f38b3e106205fc21f0ab1024e2ca949280eb1ddc9f340078b1215dc2c2857f000e53fa02bc445229d001e003809f12d9009ea798d89088a4382010cf6708823db200cc443088e456a003c019000e14544924019803225b41b8895e8033009c1b4801903ea25b43bc8223000e102c0e486c500ea008437a82d30e9a03cc4b8897712aa0fac4bd40218032009c4b682230ba2198c1698020804f0da400380270d8a015c0148a0480af009c02b836912da089400386c50052273404980070d8a00a44e6853d129a0efc94f409394120f0494f40298f0217ac37a4027803225b41b881a0804316242bb85850afe53fc4c489550ef6190c2ad92dd2c6d00660fa80192c020b542704019884a102c09d8343004e015c2c282af004200640b9809306d2001c200840d034a09fc143962f00523d147c28f811f063d3c79b8f8b0472016c2dd82630d2217f42d087968053162402b802906020c1420584d11f263d047a580bf267513462c4805700520c0418280070da6102c2cf84d10d5615943488f491f1e3cec02d8263017f02fc67044d191a223643fa87f319b23cbc99d8f38834b001c09d86c506d206940034493911a4c844774425ac2e01ec4894261888e443a0d2c6f50f020b6a09dc96d06e2098448c8997111a05b444c93e31389015e4b6837109ce015c09d8919034a265c4e2877b03ea09849ac82cd8c7222320fac511000d06960d282d5138d069648c8223000e1de44e29359113205b4086851104c104ee4b6837100ae0ddc4d2839105a6265c09d81a185b2271a09dc13b137e088c4e28559112649bc43392d9269a4c649a8933b1006228a09dc4d101e6132c4e3863b0b7a26f44e289cb0c3e299202bc4e712da0ddc11183e9081a4c5420581c90276068448b89b1135e055c0d284d101e6132c46289b50c7626ac4d991bd2b7a24ec02b89b6834b245c16989ad081607244d7840d262a26c448b8223132a26cc3bd83eb135213542ad89ab1126219c74041a186d225b4273800705de58bc1328789040a1b14a9b840d262a068450189ff034a4cfc4a441a1800e1b14a9b82ef2c5e09943c48205029e103498a840b039207d411181a1140e069434a894a834b009c2c286a28343001c36295372c86550400382ef2c5e09943c48205113e20fc013858505560ec41dd92f48277001c273896d06ee088c1b482cd0342148c25682d5136a10943bc81a5119a19c42e8813b00e204340b68854827709942bb80190275069644d92cf1365068616684e712da0ddc1b481a1000e0bbcb1782590d8a54dcb21807526b2224c93792d912a906864ca88c5081a4c5420581c903ea26bc0ab89b109e606840d28703269a204444d84928e070e4438188559132124a381c64b120a10040b689b32726228c446880700e601dc3c844f384460fa43ca889309274d644d942cd89ce25b41bb836909e6103498a840b039207d411183e9059a26544d789ad02ae231424981950f2a224c3814493918a001c454820d09ca09642498855107923163bd89b28927202c24988551021124e1dd82b9052a4a3424989b69153102c20695c9098a26d431d87550ef222a4408883d057a202c14a83bb076d22a6ae489b50ef2215644d8703aa8226ca166c007004e102c206878905de0814106962f0e060b342624703800e0bbc3c48205029e1b14a9b840d262a102c0e481f50446009c2c289f313f21a544a286a387a658e234ac3e9033a389a279c0072c021a52273c96d06ee088c1b88369000e139cb0084f301ca26fc34ac523135913ce4b6837104460ddc27384f305a62462279c96d06e2088c1bb84e706d2001c279852385de0994b1744f392da0dc4111837709ce0b4c48b44e786d2001c27386c50d2a13cca9b8995122e148c07689ad09a2015c4da893b136659149f6469581be001c01385850816103407180e5132a266c3c482ef10a913ce27380df06d21a5427995c905b22454076891a89e7139c06f8369000e009c2c2840b081a13cc3518915122e1e24177870310ab0814262875526111a8e27386a3133e1c0e07689f48d47001c362840d262a03cc265863b0eaa27ac4ff89b3140a23145234695800e009c4d189b7123a03b43c482ef13f20814351962e89e7139c1b48007004e1a5427989b513421e2417780ed040a58bc4fb86a381e60b363aa82cd07711a5600386c501be102c2068915122e4aac07683bb1236571c52344f389ce0da44aa80ed0c8613cc4d684cb2b7a26aa279c643000e1e2417782052c5e096496892ab11260eec93783b1052a0aea273c997134a038c0768919137e134407984cb138e18ec2de89bd2c86271496f861f13951396362836489af00d499e44b5a36e3fdc8cc848f1fe1117e1108832884b26d432089ac85cf152c173441f8446323a1ebc8a50e021c0c91e4057ac020f5a008d1ed0fed001e00880570a16001a130c9bb00f624620f8c53909b504ee8ec829280af102c00381c900ea25b4494809e800f001c4bd400f8b2a21fc2d9925c800f01d409d8913001e1dcc09d800704524d6444c816d00ae14f40f8843f12e624dc13080c312ee572406f810a83e310fc27141a7888a13ea007c9710a26003a09dc00f0a2604ec4ee813b000e14cc00789ff115205cc38c840b081a25b40d389b30b7a03cc29c89f513d6107c22f91a52352) (ReplayFast.packedGroup 6 0x5024714823b0abe39e424f8e6d0bfa39943f3962a8abf021473f804f1ce21a442048ed3108623dc732451d810a26f473f44f5810a39fc4df8085114e39047388e7f1cca1cd473c81d50006013c3488409060a095c6aa88f710863b4c71483a323b2005400b8e4683ab1d743a786f5010a39fc4538e4109ea1cd42d587351cf21c642b98003009e39c4348840903aa399429e851d0912486c4218ed31c520e8c90e8023055914760958593009e1a442048ce30a8615342a8847f1cda17d4245921b1086211c43987e71172157c4f0894313de279c310851d0daa4e6a27ac573000602144e081d50b5239e473284f503c614ec0428d551cca39e473f80030b26013c3ae874f0dea153473886910812154423f8fdb1cda2b2c2fa884b0fc627c435289ee89eb013c042854d114e39047388e7f0d22102418285410912486c4218ed309ea38a24e0c0851cfe26fe6e489bd865a364a4dbcdc9050e0752453c9b70632021473f82dd0506229a4dbc0851b2626ce1478058932734ec75f84431db102164db8287136e000c0ea8325137a002c0428ebf088221fc42687a304ee0da44d989931a7526f64db81d5064a000c75f82851a7626ee35388f4936f26dc6fb83251b0126de19083231b7126d618c92b4932700c404180e1132526ce73f89b31b71266e0b9899a936705f469d49b1936200fc01a8cf8936336740188d18935f168c1908cd0935b0db461844138b2a104a22dc45b032226b24c4c9891b5926b62a786f30a3126ae2a7855108a24cd24d4c5a1062e55da4d2c6911bc9268e2fa85f71bbe121c6e049a18fe635624cfd32719c126762ca803f24611f0e90d803f0f85266e22a85189333167c95f94d4932f0dc461d4995953231c4558837b1805264e02880849323154426d498f82ae4f9a4c6c22506f63bc24c5c11b2805262677b832d1bc9229e4538db91b020c5c6c648a7914e396418a8df6930f160c2ba8632930b014402980849303004ca30497d8b26165c6fb497b8d223ab24bcc76d265918beaa8832d206518ae315862f12a50e4e34985990e4217dc35688d123d220541c940118022505a3abc5a30ead25de90689758c1e4c524b9c4c905b525c6196902892df47845de83430bc23b54041496d82aa055c2f143b1930206541dd83b092d301ac6fd4965818648d24b0c22d25360792294d0ab0632423207dc0fb0055087e0ce821f0a510b5e05593ad05ae38ea4afc12b09e125765df8c01180a2fb425c8c0692b731d45e98c31097231f23a6caf7160e2c3c25c8b108bcb1d6c3a686f48bc751b499d455d8bca15742f145c58b8a56fa476c27f05a10cc61bc833111d9001e0038d048e4b001c392470d800e1c320dac00703690e6e003839a92af001c9b04955800e4ac24a9c0072ba12546003931a929f001cac4494d800e522a4a5c007285925260038ca4803f001c00f4947800e4f524a2c0071969196e003865a9283001c700493f800e2fda327c0070c9d24f6003927a9277001c9354939800e474a49bc00723a105a600381688057001c015458d800e1632494c5d927e5127e24f9248924f42f47e24925848a09041c192a69243088c971491d844e0ffa381c76f0e05246e321963692330eecad149178ee24dda48ac48d2be1244e115925a8f130e143c448cb8072232a488c5a313190bc611595ea82cf059c178490f895633ba486c77b2b3d242e1ea959881f3001c15886a301f1240e1f6922a91bb1da4a7a48db86de5242456c21f194d22a602088ac83a30ddc0e84855879e529a41bc59d23cd16de1ba902e886703ec219458b86e223722c3c77529f915e6899842f1fa10a5e2bc85871b85065614b853d03291606a408523112d0ec6955896885bf0c5c34995d6852f26041228243032a19444b488552555096e41e83f6846b50fca254195848a08fc4b4899111520a5c4998195046a0cdc4ab423592d2264445482971266236c0cace1b106e230441a88271072162c12285790b0e1604121828d051e096c4ab823512c20ecc1d886f7032a4dac94495010a2a263a12dc23f04b50a5e4c888a912d21dbc11f890b12c224341b4828d051e0fe441c8835104e08d44ab825b87020e2c1c6895d1242148c4c542358dfa1dbc4818245048208d44ae816f120e0e1c4bc898b0b6e248211ac6a3048a08fc11a824104860b7c878908d219644941cf8f59052e096c290803301421fa2486c90d11b6255a486c245047e0cda485c245048658a2454c969048a090c45483cd076206bc49949098c2a1f9a483c24504820e24b1748a9915225a2482c83d10de4d42480c03b2841236e122823f060d1a8e4c0895105a6236c4b489110456156444c877712a2496c1b486a3119205b411f82410c82485c33880710ba20a4a46dc95105aa261a46cc3bb25551a8e3518974919f57541ed48c581ca0662454c3c112c1215649983bf12c1200e1138c8e8f2f083416847038782202a351c0fd0cbe254a2c4c6412acd161608d80d28aff196416845778eea0662166c2cd27c515963b99352811f001c04795888a47207c9ec8e1289e7183434644e7ab96147ca6f44d19dd610966fe930a880300fc200440d8d82173a205c03f025610069818418855f087c10e821b149d041e10f80c3020d07d650583f6834b1de49b641a183423dcc22291748343110c2208f7a8277)))) (q (q (ReplayFast.packedGroup 6 0x13c2ca803f083221148f085db08560e142168abd18ca4d3c3bc83ff107a32740ab87ca885b002c038809f0eee2abca728c2a8857002c038807f0a9e304c60a8e55152d09d62528634810b116c039c00b023e01cc6e9800b08ae36c474f80851d7e25ec2a884db09c209dc2448499094a198c7068ea71d7208e42dd85990bea08d63f388b5247101ce0398d5d0016115c75f807f0aa2168411a84db09c2122424c84a50cc63a9c75c923b248a48e211ac11f001508460e589628417002c2a884990859080e03f874f0eba516400141798b761f9a039c00b094e159a005c07302f2002c03f879a80e705e468c800b1a7610fc039836900fe08443a7854f04061d742a881930a321b4c37a8d290d22383c4cc4179801601cc1b4807f04221d3c2a782030eba00cc0bc843f0326146436986f51356264c2d0940712f61a442218ec882f301cc005807f2b0e367475f817d00e6002c03f95870b424fc410580530ad1002600481428017002c67f807302f208d40be86d300fe374c3f18003135637646fb8443134a55b211ac00b1b0105e60058d81001633fc039836900fe08442a7820302fa064c28c8df7087e374c063d5851bc901ce00580731ba6002c0398cff094601fc06386d30de6000c6fb8447134a55e2063c00b00e633fc2328d47018e000c4d58dd90886360403f854f1bee37942cf899b2585031e6c08403005e336c03f8985088e16543f1817904ea122420c8df71bca210c4268849134a04ac8f788730f8a22fcab694bf09e21ab40a585630db6067437d8dc1090e377c04d87850ada08e423884af018d01ce251807f08d601cc11a958700fe153c21f844708861464001817313563b240a38da2846b00cc03f86d30de6000c0278447269501ce6ce846b006608dc232800b00fe15342a88073093e3574753840701363afc75685a1025610ac0018985046910ae2a8854d093e3a9c203807f13563a7c029934680e710ac6ae8eb900fe48ec3f887ad0d0a16740198ead081204ac24c8ea7268e35a40398148885701fc2a68d5d1d723afc93a8ead247625ec09587ef1c8622fc215446b9a321194679807f133e589c47b8d23111e34d2232c465094e34a469d86911a32002c67f807f0aa211ac3ab843f096511ae253854d0e3215040f18d130e42177469a4465801611942a18003130a013c03f84a71362016413a82370b2e512c3f087e90fe21fcc43984071d7e3ab44bd812b09e21f94235879084eb01fc2a68dd30b2a23d46fb8de5109a21244d2812b0f8a22fc356827502951f8e03f8dd30b2a111c9618de488cb11940058d231d4e377c3f080030a8711542a147e18b4601fc4c28447249a04042d1807f0aa2013ca25957f0fd612248f0948509bd1f1e3f591e129551e6eac38d188dab1a6c176462180664d2a2a1c6870fc1128e10882031a1e064c2a1843f0945150e0058dc91cca116e03f9586841700cc105400b8506002c22d8e7089cf167c4da445b8506002c73f869108b6343c251843f00fe150c7328d931362167c91180f30256210c426884925461fd443987c5117e05e44af94bf02961ab40ce87690c42107445784e729be01446ab8bbd110e524c0718ea88c43153403f8283001639fc3488e650b3e116c68784a3087e26c40798849117e1ab438c8d93025621343e2814b037e1504421887312be1bec9118769033a52fc9518179109e338c7348455000634f424c84af1cd9128e73f807f0e9e153c3ae85191ce2364c36986f50d2239944d5956d088639a2005c287094609cc00544a38eba0a0c3a786f508b6084412c836511c111a6349834524e247dc0ad445b85064a5a14cc2190f8d0756346857304ad06463488ed2801f1a4400740858806101474f407f810a0a0c042829908b6360403f86d30de6000c4be85111ba6013c2a8803f10fe110442688450f5e47842ed866309c2136408084a7094a12646a38df11ad2377a03fc0850bf6116c67f807f087e36044c48df7134a0a64042830504f636f40ea819102e60e3c14783431ba6000c200d47d2675075611c803100a604ac204854d0aa21e643d1884f10e61e14426814112be02542348ddf111e12046f884890836374a0c8c29908b6360467f803100a610fc041407f9312116c6c0812b1bee0a640ea8085060a153c28c8173032226c46e98cff0b3e014c2218401083206fc42687a300fe0404879899088b7116c042832d1365116e14c841d010a1884251845b13265192251c62100060a646dc887f109a1fcc42291e10a4234ec220804f010a303c36985fa85330214182854f0aa20a643cd843d135636c400580030daa013c31088f5088e128c421884502e61fd48f08bbd15b20d0ca0c4299931210246fb89a51bb2031c6c089ab1b6204ac0018cff12fa26140188299108623d46e9429984721e1404a804f04721fd43f387851b6a268c14c82b11be24d6c6e0479b9b460cb476c46d59a760cb467c46219d7e0cb46ce44a380664f5c3cd84a28abf12444dc451d8a760f9227ac043022a481c29d931083ab13d40ea8df71d320c9c6dc44f589ea1472251c033094514760ea8dcd065a365a27ac1d506520cac6c041d5850602160428e7f03aa3974194832b136d07560428e7f137e0a1c042854d114e39047388e7f0d22102418285510006013c2c981d509ea14746e482571aaa) (ReplayFast.packedGroup 6 0x2c1e1778b069b0300fc7d04c31a55630c46394d7d82ae24826b6c3f100fd01f6019807c9ac71d941f04d5d8b463bd26aac1e30941351e1f283e1065e32d269dc60d055134d660c809f180534a66668fe693270a9c4ff84ae8007000c4c9807e9a4726d4aed84869897312c8c44ccd891e45c2625d177209a139c8934acda2963f542489142875332549558c5e80b3312c56683f10ace2b341d48058959b0aa4153857b2a652b263bf8736951f2a9c5648a8f09722b3262dcccd197a316c4348be6928b08fc1c58253128934661c5833c9a270f84a9c83e49a1f18442c64d058402083c0c94cdb8b4a336a67fc5a50c651b963b886e4959f167c2d1954d218d0ee61dc870f159d313605684c48e6336a427488e328a21cae6d484e90886238a0e9c1d31899128e2d295d32b5e1cc439584a2828f05f40a34cf985de0f82365c70f0e26001a101c3f1010a080c3654cf386c233663a98cd899cb455c7b7844322b927de4fb84ae99c71b7425a4ab5930a4b02559c60309892a8e5518ab5151a12e45594cdb8a9a18c22e1c5c30dea1b141384c4b8c1a312a66cc6110d91334609987e0996b1c549fd4a0583ba2812653c5b50b66435206dc49f01b527fe00d89fe8a9f075c24f854f194b004c06b4c4b87560aa2618cc03156231c4112938898270a9c15480150ae64762603c00308752fde009801b244a47625f6c5110a260e3a399c72d0e652f263648084870b0e1437a4b61a146422c18c90049483290478b84471fe52c7e9bc83e096231b141c293ec961f1df42324b0787064c4a520cfed1fde111478a49ad981626b455b4a3f87161d3a365c70f0b191b1e36386cb0b1924f649e8c8a941f29045078371147d2bde023931093d730c44f58c8a9427089450940118dba0042567c7130b191cce39980849597554c8334a999f563ec42458fac952f07841194a0b9416415c795844320c1282e505844708823ca2505cf27088a4142364c6cd0d921632504c2ad140f160c1814a05a806035c0b8849e82ff05fca3f4a0389d2238c2238da694031b4404249ff804605c24fdc5010a3127e61d483da93ef0ea403f49f58e561cc404249f3831e0e3c4f8c6eb0de202124f7cc2b06de319a4cdcfe913363f924f6d5dd13ad27ae1ba8ab693cf3d8c8a1844322891d76035875c93cb02bc07f49e3845a07924f0cbc906e22a424eec4bb036127661728d11088e3a424ebd4b723223e242208f9084c3441c4eb82611ea1275e22084431ea918de31b87070b1917ee2fd914a93ab254c37a49a5834226948b749cdab163f7a4e5c7530b9e24ea4e3c6d109e12716811817d21f5270e4df875327d9270612c806108560d642a6858c8bf717ec8c2446b84b2018403f893908d526fe3be8736937b129c91649b78a123baa4dac7530e921bd24d9c1df03b201fa2e5c5010b960d740b889b18a2e1b424d5c321282926968bd84471ee9268e11691e4933f453419690369337111c78949999c8a52aa4c9c4ff086d264685384471e69262602885b5295126160c4818d00fd25f619290aa92f7127c06b496992ae01fa4b1c9631f8616447e049638b2e16747fc49478c824ba24a1ca7114da29dc53d84b914f924f61b78c30915f4fd459d8b3f114f0dcc5a5489d8c964e4a447ca29144a0dcc51c487f87ca529419e410f989650d40874235847208d2400c03910021fe601c92428fc71a44a0247e188560bfa3e5c3c115c11e6e5d68b91174a2ce425c8b60846b17d420385990d2208d23c8c11100fd1d960db81b300551d762819372890b02d42424757a4164e623a7c1ff263d1c461f9816300fd03be07b80ef09c11bbe117829882cb0fd40b2822d23ca064c04589568a530c3c29490068dd311ec38895f709891b6e1c192948d57168ca6a469f81f20b4233bc2c10c1d10f625d843c8bff01a4032807e8bf741348be8f7d0bf61e8c426887f22ed17ee029844502fa00c404145dd8b3e4b222edc31924e1171e44e87f901e51716059807e8b7f2e345c2861f172115b619695868ad30e044a34003800625a22b3c0030b89154600195d88a9f000ca35454d800617fa2a1c003218113c600195828967000c901418f8006063a257c0031b9d07a600181e88947000c8af449f8006551a243c0032b8111ae00191c088cb000caef445b800616fa21cc0030ced10b60018e868857000c34f429980064eea145c0030b8d085600186e88417000c49e420380064952063c00324090216001876480ff000c10a40738e6a09d202cc00312d210e2027c1270382052a005c37d013d000e0428073009e10fc0018eff0aa2153c00592330882358c1058ec3091a165402c803f00e201fc4ce8ed91d92210c42688490d2204ac43987c5117e056c3e194bf24320a643554085809e10fc00585510d0e2b3a027c04f08ae002a027c04f085601cc03f854f1dfe14640b980c7040602146b695851af9080e039807f1ce2561473f408580e600ec063854f0a3205cc042807f0516000c2ca92c32546339477b86ef0396080c1998e8e8517002c2a7851902e60a2c04240c78016153c28c8173010a0a2c02c408580e601fc04295871b010216039807f010a031c6fb442b809e17ec005404f8a2a1b4c3a7875d009e1bd4039800b00fe0a2cac38de51b0255c46fb404f86d21b4c039800b00e2153c379800300b2)) (q (ReplayFast.packedGroup 6 0x45547b2903922b2454c2c880311f25188e77f848b0c461c848b2400fa2ba45a48ab90d9208245b48b384050472003a324cae3170628a44b38b6312d61922735c2e51cee122c73550338762095449d8ac8a05f45247b1914321a200d46a1501f8466407a811d16d220645647b88c2d1fc53f967b1914322963f5461690f89f933f947f48fc913763c4a80fc49f2be53ff6aaa8f171fad3fde29e83da959b3fcc0238acc9fe75574af78acc9c87390c1a04ff1a522177a7f6d52926313e3e223946481ab127c06a4f179e2e3bfc20c884523c2177c2da8f8f1f8d3f9e03d8f649fa31674a5982509f6b3dc41968f229f63447484d831722b13eb625f80fe8c47166c31184189f2f01ec1664f938e42012a7c8d437238906f600e81bc9f1f124486c4cef85b233ba7c6c68300e53d2eaee8f4a9eb304cc17f475d8eba1312327c7530d7e193a7aac5c1180d0a9615282d09ea3197c8fa80fd2b693d3e07192789e9752ec21a8e030b920d927a4ce3b1a3a0b4279dc65f1e75329621d801b19493d061b0875d06bd3cee07e82d0994b0b6421a843b09923292794c4a719dd15fe24e80d685470a8c2bf46d18b5238ea2ffc0850ace1b420dec01b037a17fa78cc6c906c13c5e2ca859b22d13bfe01a803f1e453bde0e580049de340fc8aa916b09ce447a76cd159207239bc88e4ed583c63b362538dda9d9312a46ed46af82660c0a354c11b19dd158635785610d51182616286089d870f2c9e54ebf8c864c3a75cc16d239d0ede09a83b6933f267c84c430182660c02759cfc30396403a74ccfb503963ffa669cc8f07fe32246694bfb97f631a41e78b0c8c8f191c74c8315065a43da60bc09f16fd18c62c1863097f70f2c1e48b188f6b1ed421d43bd97f60ef460b457f81f215fa756c691225d32160da8e4098a331e45eb8c8510d2314248ccaed03362daa294c9190a511ed63da85668a4b06742924ea7840a172a0f0c1e103b601fa0ebc1dd03ae01fa750d5c306053a7e1f9813327293a6e3ad8cd89cff00fc9634133826639fa6f8c2d91be218d274cd07f21112b2ea32904495332a64565848f0922414a6b6c135026635b417e49f5841627d40ca4e979aa6124473b4ccf8082333a747c741266d3a1e3be89d49b9b37345b94bc987e62f226f8c5bd09e13606a4f830299f30d0467c833c99a300ec6c04ccf807200f47d54cbf9be229d20ddc4d9098a362c0dd9456991b2e6c53c8b7500162e5a62ec643226d18c62ba86308b9707f40f2406980d2172a108c327042111a6192846887270c4c1c94695843a1a52616c491185930761118c1c873706541cd4c49841e33422e3c03f0b8d013e01b804e92531674a3848ed8cbe23b2374c77112511b6e32b86e8811b058c36d4089811a02241d8802a851709641454c3d80624bca1ccc239073130e6203934685cf0fbc17346958a8e1a52616c5f72c25307e1f6935e983b190c7fe40a184760282604c2231d651f3e1f687ce91bb1a9446e4bfd972e027c5ba4bf9864e0ca48214bad9c1e2e02591cbad16f1193e1d8864e96272c8c58983cb079a2c0a1b1c3632a2624e2589cc0b079e2c4a591cb23191a0f246114be9999e32fc5f4886918b92fc635283fb8ed20fea58ecc1f183a2f0c4348bfc92a3544c4a84abf977e2fe46048869180927be1bb8abe93d727bc1b58c38914f27ac58e8bf1114e300a58ec36f187a31c4a848b1c86df0de41b78c2c93d732c460c837918d9188e9138622939327244f549ad935a2a9e6248a9d06d62a9a624c37106ee2fca552d40b06d60ddc5524ad595aa0dc46244997932e2b0a73fc13500fd39e601181b71d99343e3c086f4957b3d942488f6e8f1b302c5f98b4b0f1a2c0a547ca8f1579193e3278d0e9ce308945584e6d9cda3c642458f1c9cdb12442468f9695ff2bfc60083cd182d39a629785408e471db43914c2f986e2a8c3b694f129ca30ba733cb73171e0de45a04e65971e39765b9837316a53966a778a852a3e2e023c8ca8117660df45be411d823a1e42713cb731c4e36b2363c6c7010936f66e48dbc9c1b2d347068b3e984b2dc46124e559caa2a025b7cbbb07822dba539ca7314e937266e4950b1705395653a8a8729ce2972723ca75150229cc9e54dbd9b7a2d1a722cae517222e2ca738b729bbf377c5be4e43867a0f541814e41816a12026e7cdcf14e938a65cb8b75173a539c57349e793ce1c8452846ef87ca1bbc1ee4e2795ca0f245a04e0f95e20f345dd48d3877e234a706c3cd15b938063858ac89bfb027c5d94dfba9762de26fbc6c50de937c604f8a809bcb2d640c0495592aa270a539ca87078229ca6efd4eb176937661e08b6a975b2bac1e68bac9ba71dd43b78bba9b9f2a1c1e68a5c9b9b2e441e68ae49b930f2c1e48af287f31dd41fc4dc381da588a6e0d2ab167d36f659f8b4d29ce2b72467c8cf07c936e65c092ab1765358e4ab8d629b6b558c5b9495592aa1b049f6428b80c20a2a6d8cb47013e2cfa6d6cb7327962e2a6d1c567180d367620393da9b2f1db45c14d93972e4aac5ba4d8d840a02e449c4d7da28a3d8c84c959122911a0631686290d0219f44ea4c83876e06cc3f083b298870fcc49c802b00fe04d41b34c3798d231ec61b8c8309722f62614c92118512a8e5518aae98532a9c6be8c42849f30a4127492182aa24826c4c2ff1c3d) (q (ReplayFast.packedGroup 6 0x1e04149825513aa17c44da85e50776134c26485391a46075434381b10f021bd435895db05b214ec530800f1c8a27345288a0b03ea027c617874d186e2a8c03d817503821c6c38e8a4d05ce28f20faca8f12b607d4614883900f605d44408a5727ca29520eac49d17c2075430849e78d06279c34381b105b20ec44aa8ff319e639ac26d905520bb2a1ca868b82a0ab1a1c0d8878105b20ec42f289b52bb6255416a8f931b9e317c6cb94fb2556225c1e688811f2a41541b8807b059a2c9a82aca7314e229f49dc93bf0d76183c0ff935c98bf29d45958b7d1563088403d80e324f253ea4cbc2d9132e30fc16a876d15623e4c53c8a2d2b9a2d52558cbcf1496317c55880e300f608a493c947e95ab4aac56a4c3f98e630fc1b88ac69f2b29741b88ade9b9f3e54506464f90ce49bc5bb8b2b269a4d4414a845d0c9d265e4cb8c6c99e71a1c0d88ff305b20ec43c095db12aa198c24484d30992348c29d82d5052609544ea85f11f26275c52089a51b9e33cc7ca879b00f61c847c549e78d0e06c41d8895513ce40a2817c2d50c1d40a65c1809f1769408e639809f1965407e80f89ff2be5279e34381b105b20ec43c08e6b204640a426d8bfd1fb612ec1a0825513aa17c4ac989e7001d40a61d8878112aa132429d8d231c8a279ca4e50238d0e06c47f9c2d90bca1e044da84a701b2500c7f993b903d20cea7f9caf70681365e7e88a808e770b6426984c91f261cec7ca8fd1044201ec7f3816d11324d649f18d969fcf485ca91810c8e772a045068a751b9e29cc5368a7b27c658a4071864b11260a5439d4fe5aa222a027e8cb7d06e22d6a7cad4a314513e4ea818a768c9f1b043274f0785b2198c74084891fe53a068a491431ec6111c8174e6b8a2206c2585c5f71fa127be585954b13de2d2a626c0a71899322e5408a8514ba03ac53f4bfb89163c1a57fcbfb15fd2dbe390915892572af47884235925631920d8c23503621464a5d88e096172c2c63342358d06227414382d503620b647358e81293a273411a860f16de2ff464584da96df0b64720866309122dbc7f38cbe846b22741438e6b0cc63a044e6949d1fb63e4c8aa90d322a2454c8ac85b504693e4e01d8f311e0d3c5e47b884323de21ec783d161088e3da2740c1b12b2539ae44e81b105b2011c33c8519094e036406b84db015a029c26284ff17fa39ac24f4e419452027c51a4d8da2aa015c7b2449f83be127a645d555157a124425d805696df322c5b74cf380763c1a645c03b18d717dc7834b6fa1fe111c7a64ad383962bca44ec687052506c634181b08c9308346c6460d945228e41be8a0c86b74aac3ab41b185aa19e4266835b0c1a06c41dd868705b20ec414988e11cb21e446dc825506664aac3b98cf3165628a45bb845d1139172e82a85cb15a62ada2e5c37b06ee322a1adc60d0b9606c41ad86870cc6112caaa83bb087e19247b2915721a6398c8a790fb1fae40e40188591047201444c48405295602646dc8103020a22ac3c287f50f9e4cea324cf172aa9188e1fb92ab107a28d44b28aec8c1b172c24481b106b61a1c30684cd24020eec25a87911b724aac36e8a9914ea05f47ca460d89123f6c26692008b9706c41dd84d31b2511fe82e92ab1ce231aa0d8c35b0d0e0ec426684d30cf218347c9847f05aa0a4c32488e11cb21e4418282551d46112c2e58cd9036214f429a81e50902085c04a85551126219c3118a7313760df45b749bb96ee2cac7408b7a8c473f242fd84910c451926343829308fe3e4c33c835b0762238472c82551d46192422589ba8c933964182879105b2198c51992a11b9e002c324948094674aac7e4875795c6030c514447f9f26183426984cd06b61a1c21f844b05aa198c7f287570a6a55547ed847f0be23ff478b9023001e40e45f591528eaf3f6c22e86631fca0b643ab8a332ad64a8404f877316ee28a444e8b2a94674a349068e408eaf3f6c22e8756939748342a049bb93962b22306c4d3099a0d6c343920120523e4c225853d1fb60b6482f82d505260a9c1548c13012a02cc30683050f2214bc0f289bb096a2a6410b8a730aaa05f444988991f2a219c0b686dd1466485c5d1505f9fb623847518e58a0bb31b497e8cb098d715549558c6a8407173c101502989a6133416a920103722b247008d3a837340a42a0937903720a9a635c89318d651245e75029a6f234ec73445cb86ca08142e583649a270cec09989488eaf198c7f28ddf013e2b8c5bb8b830eae2caa677c313065640a21adc35b09a633ba0ead41b07a607525f0c04728f654bc689435b8d0e0b541ad8be11cb141565a58c0b06fa2a72569c37915a52f86149804705b2134c06c80d7012a02b47c984cd060a02ec5f08ea30a6a14f422589bb0f2229cc112855511262264433816d14664146b0693e12a4528ce5108a2f1d0228ca4ddc5fb0c46122c8bf90dd13763dda5f0ca11139208a45f086398c7215527c9c4d319192f86114934127c22f445458be08c4745cc8228f7321b610240958c3c86b71a1c21f82d90a0e134c344867901b2112c29e86630526011c16c80d7015a03640df8af7191a3fcc1ad82570b1e4144acb86231eca40e48ac915300620cac7c95051a202458c2fe800e9cef1d4c2e7435b860a02b473581bf0a6a077c19d849f085627fc1ad8ea3010a1c5c2f8800f0c46) (ReplayFast.packedGroup 6 0x1a1c94a8d0525361d3c8f2801902c214d406b93bf0d121ed206bc00f00ae10fc013822d0d0e4a54682929b0e9e479400c853b180e49f4a4e924f03c60d040238f0717fa40a45fd8b6e80af003c013822d2b72144c39d40278d061b7c10b83bb01ae1a1c16c83b100ae10fc4cb800f004e4a9c985875b09b60dfca1d840f14820a4c25d824719b2364c6dc84b51a2a1b748eb848b1fe90dfe1998292804f085c01386df01ae0b641bf440f86b6364a1bfc3bb0a6657ec49e8db906b64aac3b98ae3279e2dea10bc027001e275434380d700ae265c1bf8a41134a282c0e5821715e10dfe00786870526009c3bf82d9132e015c06b86df1a0a10fc26d84ad0cf20b5438c81730cc6107425d8ac90dee1c2c69d88af2bf64fd4447893d20660cec25a8a990a8a08a451985ad03d215549508123112e224c3b986dd0dae216c2248411081e05243df87bd0d0a209446b837f0d5a55d4452856b222e43bc15a88a0842f382457141d38a66362a075cb2b26322dda06bc68700ae0b6400c8997139a10fc36f84db097647245fe40578d0e0a4c00781d3254e0b6401380d70dbe274c24f805706660eec29980eb2556085c60a41d385b2009c06b83bb0dbe274c24f80570d1a0f544428b0d03a6319206bc68301ad275698587531591035e343899705b21b7c4e9849f00ae009c70080d686b70d6c50d46df8a72009a10bcca106f2319202bc9970d0e003c0b982d90cc6015c10b8513093d085e7ef8fd71e223f1c2ca803500a216d47f8405789a6564a013c68313d6009c02b89970d0e003c16c86df140a286c3ab92ab25a237244ea8217113e030c953883f15e62b7438182ef15c1286e51a80c315d9281621f8a4109b612ec58f9379096a266c95086dd1a2a27de7fa848b1fdd27ae01382d905aa274c24f8dcd165a28ac5b98dd31e09274e289800e8dbf2e745738b970bff4cfc5ba43498bfe150210bce0f06e6536a013c057132e1a1c00782d909a6132410b829305aa1b7c6ef89d313aa08a40138dd31c1e0dcca6d94bb1e962c8c50581cb15d20fac56d4027845215146e483bb167e2cac5c18ae316ee0fbc071876d273207141e3864b11261e545b18e111ae63a8c20e802706922d424eac3bb111e28a451d8a1d1d46286a4e9ca411e96223c114863920a11b7e4ea83e506664a9c49e888f1b721514955822913a637ac5958b8316ee2d4444b889307de038c3258d730d6e237c9378e1111de11141a286df227927564d281a11e9636e449e888f1bd64aac4498b2b17ea2dda10bcb8b1b9a565202bc217132e1a1c16c8e291fb6275421f80570031275600785131c89085e16a84d309921a1c00782d925361d3c68295930032107400182171c8240a44ea8ddf166a2ecc5be8ba11fda0fe24eac09f16ee2cac0728a1e81d7319c5868c6301d63192442d2ab110a32824cbc2d9253122163ba837316122214613489d913a2d2c605837317e525d64ba8325061a40aa4bad04f061644a249ecb7d17660dcc5ad493b92761cda44ec93d06d60de462345878b0e2b7a3cbc93725291a364f5868c86df31c41b78c028b8b02bc2e2468d8d1a2d2a39dcb8f1cba564a360c74f05a11a365f783731801193e5a18b9b06f22dd230cce7513ed17fe4ba8cb4893f4b345c242e789fa17fa0d8c79709c905ee21a84370af605ea06bcc991f9100865b98b6507822e4200ccd8d0032008202bc4bb09b5003e007868705ce06c2007c057001e035c1dd81d516a22cfc1b68a7483ab4aac55340d78362035c362802881af1a0c34381b103aa06c4343800f00ae227433c82d501ae1e0416c849f2bb61bd4a3389b50d82144431189970c32320c6e78d97184a4aac62f8b828c332fdc307843b096a275c4d2831f0e422d3224fc1b10d0e003c02b82d50f020b6426984c90c46576ca338d2313ae26946e7879b12861c8430c40d78f020b6412b80470ae215ccaed9467136a17940ea868d203e4ee42a8864f01ae27fc24f464f89a63294311873b1349188ea058aa5155e0db461540578d0e06c402b82e78d8a343a02bc6830c4622741dd800f0d0e06c43c082d913aa193c7ed8a9705aa1bd4a3389b50d7e281429e868705b22984173866305b210fc02b8ffc940b183c1ee8e1f1b1239e400e8fad0265279e25f807e93ab188c007851d12ab0eec6c9451d8a721472311c6870362188c3a6c68303a9188e341889d0c461224007868703621e0416c8acd05aa193c7ed860f184a36f44da93b88c9f122406c9403008e035caed9467003605c424f46238d0e06c41d88955001e188c33186871d02408c69a83cb16e9188e16a800f0cc61a1c74081b10f02134c26495db0a762c4c6e4809f12b907564da8ac8801f1a1c0d887811bee1a1c0d894670d06279c00781b105b21a1c16a83bb03aa188c1ec83d51fca3f446c992ab28861d5ca61462383621a1c4f3800f05aa0a4c12a82d90f021bd41dd8dcf1fca3f449558b8318be53ec5b98893099a193a0eac2d90f02576c1dd84d3099214e40ea8dcf1fca3f447c9807b0eda4aac6b98b7683ab2b5461b400f8d061a1c0d8878113ce576c16c83b105aa0a4c129825513aa07540fa800e85cf36b44e680578c461d5a007c5f10d0e0b641dd8e6b09b6364c7ed95550976003c6d689cd157a124402b41f581b2035c00d8a0483ab06c416c83b10d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda410183da814716ac33183fb01460fcc1b483dd04072af44cc8db081470da41d88541014606bc101875306ae0ed21fdc5ab07e6198c1d8870d06ae266454640a381462dc44359304866345e489183192089028e0518d3508d612046568a53196231b465982210df62fc2051c86b104a2fa462d86a5142a028c17883310e7e0fea051cc7d13a22f4c4e78ab7014631d2412d3cb14262092435ca51013e2c72412d3cb0aaa280446e8c5081470fbc32580a289032b0c56394f715890e661788a13156d0d6e525809f14a50b7e110882481cf0e2c26984cd06d2141c288888501ce0f541ec853307020b541dd8cb714c239045fb8d930a9a0d6c645810b16b205b441288990aaa2462073caa709a6115c22a88850a0e133421f82d505be078c19a839901cd0b7e26984cd14b5039e1c0832f066a0eec1b485031c822fdc6c9854d07da32dc1828a9706924efc0df85351c8e0b7c5ac82210c96039c22e848128564d4471b89ff10d607843e482e51bca049c73f40e781ce2a645518fbe94b72c7c9008a5a910b0e0422a8283154e16ac225851106d20ec4344867904f62214613c7371cee24ea16fcba116ee0dec9e540e7896a3efc07395872bae0b7c7564c1da03612447d14c179f123e0c2478f14980f03640ef897a954f2a9c288868318092a9e3418274942708a45094885910a027c5a88a750b022e02442cb7d05e22df45d98dd316fa0ffc44288388fc32a9c3f049998732369c6d484e91332238a2a6c0e301da28ba07fc0a701fd0b9e30082e70a99301639a8b8e98072cfc9e58b4694b7351c2a04a4996ce364a1a4c34907c1285650a8a4914b5300614582708dfb1bf437d8c58942b2854527929d14b528066298bd918f6321c4348c728e1b02142e7870c92a7254c68747bf8f7e4112392ce1d0e490a9607a82a4932b126c6ca48ed81fa23b2235c9951861097e18c825e870b1b141c24241848211aa4e0c245138124861b889208c7f18c4ad58783140118f631e863f0fcd27864f08bd697f7582cb038b3097f3305c5d84bf796562fd604f8b3497e74d9410693b48e0b115c3824bef8c1202121dbc2ff076e0bf25f0caed07922df25c7c4a50111085e54f9607042d0226289808896df2b8c5768aef122628625b2c6052a1e4ce2281cb51013e2d6a0e9c50300fd0226044863505b60b0c16281d314792216540852316b5022604482db04f62212044c08906820cec8fc82530b5218cc3018d1d0466137c5b294b1026603f416d4b65876203ec51e40898a260222591c44b23e92c66038843384b20a4a044c0890b5238ec26f82db04e63cea167c26505b50b2ea8d8b3e81132a348fc852912fa471c1c7897d0a520d5c1aa83f3130e18d411980890c0a13c41f982cb29a60c02165c2cf1ce902264be852906ae0fcc06c89870c6a13c4044830105960b6a044c97d0a520d541d8928d05ee06dc0448049005610cc26f4b13870e56e257dc52912fa0e1c17f4a8d969629bc5a3800b167d2a2613294ba933f2a245a548a191422efc5468c0a92fb267c57d8b1312fa401a589c31f063a40424cfc99f16132fe4851832b200916b63a585ac960b038c60f4afb86420c6c191904e95eb058c4a5c6c9129525d64ba8f5c95ab09fca5d4a89827e0df45444a9f981a0df454f4acd82660bea564c63b215d2afe1f983570a992446244879291af005ca5c439991ae244485b8593216502f605e8398957b0d5c1d38084955f41141969178954f0fc417d4a5f94be2c122bbc0e30aed1c961d8943d0e49297e57a8afd14be307457d4aa5865a282a551c7cf0ba9159600f8c428a3f25045e444fb8d6e057427d851f0ac92a6e3a08a688cdf1dc433746e38ee61b8a547c035007e3c7a546d60b1819295660093cb1829294655f8c02949b4fdc6274a3d9cc2137a1d2c68f177907fe10381ff03c90d9e10283a506cd1b9698e86e4878b4fe451e83c5163128f61e783c318ad03ee07b80fa94671534ac7808483d304cc0f448a1813e30844508bc293cf337c4f34a1fa27612347e94a1d864e0ca482d4a058132040410849eb8b6a3ad24eacc0b17e62f0c54e8c1d18410ebe03f83af0601274e757841e91af24442d08597234120be41794de9143190c5ff48859e76137a2a8c70b0aa120961f793a88213030c08447bf9f52123482447bd891a41a237bc4a509c51b7e8f9933a8daf180c67345ad8ea61d6c3af86c6890b180c24244db9ada0bfa207d2f125b10ece246849123650dfe1778b070ea60eca1bdcba516ee0f045b442578c1649a210bcb4b15360df4602413f977e2f5c1bd8a8c81af1e840414027827e46b48c984452341003e0138515001d015ea5585df0b6a3d1a013c0270a7a003c013822d2b72035c457800f004e035c11695b905b214d410b8961277e0eec02b845d127a223c6dc822925561dcc5bd8b6317061becad94057804e003c02b843f045a4a540b085350a760b6426d86531a0a4a6c3a791e5087e0b6426d86890f6a131210bc0270176003c06b822d2b720b6416a893d111e08a42aa889902da58340718b2716560dcc59b40d7801e009c94a815f045a015c21f8d0525361d3c8f286870032301c2be95b901ae0bfc701853b24fa52742b884ad249e05cc10b8961139a0f7478b83911eca00bc76c42178d0e095c14940d7801e009c02b843f045a) (ReplayFast.packedGroup 6 0x47c00180f1046256e2001c0f12552058400185150a260b64169808f09b2520ca4c95d304e20a4c2d486331a3a2aca047c4a5000703c405b92a91a0a08c4289808f05b20b4c05c800309b205840ca83411a26094c0a781b91299053e23e8540800702e416980f1016e4aa40a78d050462274438885130a16023c265800306820a1c29883931b9a282c0138a4113ae1c845694393934a11aa05cc2d301e202dc954816102be341411889d10e221454289850b011e0b642de83410a720cec689828709b24abc25687370ece02e430784c5083a0e4c73281012bf612d449e8553112e216c44083a90dba12e4208844887532d7c35d8baa87273f6c5fe40b989b202e494684bb072632649508b670032009c52089d70dba12443d24393934a399427d4349813e2b8a05bc23101e2023c28585130a2a274438880b71a0a4aa40af834909960b643c182d302e60ed414383c523b2005430483a907f62b3461283930b7e17ea1fdc9770a810ea69278da307521c542a043c58ae215d4a4c85411eb225dc60983c4876b132c0788d050462144c285808f032a2094024894f0a8211f4ae3852e86930b643c182d30c7e37244ba81bb9eb254843f040b785a608c44e887110a2a144c285808f01e20b649548d0502c214e426c8349050e06ec8ec80150c124a3456683a9097602da1d4c8af1fb629220ddc0f11a0a4aa411889d10e221454289808f0ae215d4a4c8f59252606ec05bc393193202da1a4c82508c63d64949897d059602dc2e883fa816f13ec4d2868c811f047c078823105b20b4c05b85130ffe4aa4682850b0a2a057c9d8808f09460d2424d86030c6a261c9338e42869334141a485a904a612044a683d526710d260248293129a079ca18408f81e202dc954874f0a260b4c16c808f06660ea41da84d90692183c2de83d5098a0aa42bd9498876b03c416980b7011e0ccc14392a9029e1454285874f1a0a08c43ff851313ee0eec0b982d9099614e400183e10a620e442358a0b1482009c1da8037255639bc43589a688d711ac9558c2b186e31845e68c63161a0fb46e1446b98ca326c5ee8b17193e11ac65143a9846203c405b92a9011e251404a833304a609cc14382d90a2614549d8850b0ffe253492783a909b211f42a0830507760f5427d8e651416290401389d7149224f46dc849125561b74ad08f8721ca25ac61e44fb8032564a1d4c0f1016e144c954808f04a60b641d4408f81e202dc954815f04621ffc169808f0d2a0cf2047c0f105b202dc28985152762012404782310ffe0b4c954816108c6057c4a684fb09b211f43c6ce430a8113ee078804925520b6428983a98a2a4ec424c894c816f0f9439a82d3016e0a1c4fb83bb01e208c416c810125521d3cadc85130a2a43cc26c84fb0c1e182400a91d90ae252641d48a991fb61e343b0c4b5064a4ffa1d4c8a700320ea2304c60f055618242bd9499098913ee1ed83f107ca1c641dd88cf1eb215f42ba869d0a6652648ec8733005a181c27d88af1fb513ee27d83a8816f0f941ed870b07e20b4c4fb83bb01e208c416c810125521d3cadc80490a16144c28a815f02c220949d88463129e0bfc73c80b70a72136426287610cb60a4c2c785d10e620fee45783fa93ef047c4e8d29b01e3047c078478d8f1a27dc1d9c3b3091e465a1e1cb6307862b8a4e7c95d096a0ca47df41bb85b214e4a2781ba93973bac1688f3b238525766948fea92b716fc62548c78b3e4eca3d2d05723362fac8d044b9a96a27dc3d284b88f1b47741d98ff8878b0e4c2df8c4b13960f121c9c2611482269450589d7004e0e4c0e5832b085e2c0227dc9d7004e166427d40f1850603c227dc9d714824d5c13044b98766465a078c38b05b2145428980f114c609141b484b881e30e2c07842fd8e42275a078c38701e2062c289836904620b6414784fb118e261c3c683f105fa12e2463c2d90f1a1d441f8875907b61cdc6de89d90b7e3a523c6c2d91a5e136227dc2312b521454289850b05b2081c10484fb130e3d6425c44fb85b213641048207009212e40998f59159a550c2c181b713ce00ac7138db10a06553c20e878d17c2027c5c08b7916fe176427d478d9336364c66695a48973389c5018db0886f280c4cc443589722de2078c28f070e062c28a85130a160da426580f1086e044c16982d90a721e3437789a51c4d03c611895a909960074078954f086a15f429c863f0dde2bea231c57d0aea17bc23148259eaa0fe67758292876b0ed41fc46958746281ca74446b81da1a521dac82512b60ed42ec837308d6231c62043f9904a256c1fc83b48c7f0b64169863f115e36f231fc95d255618fc60a499986d20e2c6d8486b90d6176463c8c35190212e45eb49198b2e164c2c890c691bb303404f8c208f1b37243c643fb87f6027c5df8afd1d7e30321fdcbc3181630841fd8b0287f30fe4442c5d91d5d21ae63b8bd5186612e463f482599762f9462284b9198918fe5a5863f18411e365a48add16822cfc5928b4b0c86176410e81a48e1b3e74795832d1e7918fe2ec878c8903545cad7863e88d731f45908be307f7190c97443b5998e311c5f384b919790e6633294ca84070bc450940e785e20e641108a4e8147134c26680e7154e10fc1d885070a26144422b845508962fb43448679050609ec16a85ab0146309c29e83f30cc6)) (q (ReplayFast.packedGroup 6 0x246a372c6e518da088c56146e5845639c2370c4cb179d1a363468b7e8d3b54c46ba8d648d1b000c16c95fd16b919a65ab9351164d19861f982e511c23a5a21acb7716e62cac21a8b5087f350341fc444d8b8211349e9463f8066492a317c273001d13fe18c92a480eb13fc03a46078d0652c22dbc5b71c8117ee5938b51059a28922dbc5b7272e384a2bec4a909c515d61038e688ae301ec65f44d989b22ec22a8c4ff0a31136e7bf9179088e461a26cd3cb16fd12e604091f10fed121e00182d9114205360a68a9d0446302a1eccbe1013e2fec5bf43af800632321d5d5650376581cab5401d851e00721c9c21d04322a521a9c743155907363be944f0aa226fa0dccb15027a2ae20c1c6432b19054e00182d902022c6c6368ac3195e27a45ef83f7027a1de43218839107a20d40c18c090f921f6493781f302a605440e682bd0102158c3cc4171955e429203ac06b02e10076141801d037201d41d5835306aa0d5c08982d302360484252807f00920b6431a898706020ebc0db83930e5e28ca1d5c0750372007400182d902260b4c090838f09b615f42c185750d3a18c44c384cb075501d600e81b900ea0a0c001852907b20e2454643d985b2184c1b482d30cd223720dcc28300ea05be1c68660829b08941158a948273000c53082d91b723234644863e80eb007416c8072803b01d400e812102360b4c089828302720e341c4819506d20b646d88529159a136c2c185750e1e563c4df85fa8273112c1b4800305b22fdc3048bf90c8619846d88139099612ec25c8c8c82730b645fc800309b214ec29c8a611c4e02e40dc4075803a112c00e82d304f60da409c84cb098205bc1c683891b6205341dd800305b232fc5fc850302aa01d409e853d06cf2bb49558ae2829b0eec16c8bf71b262fe4321814c82df0eec1b480030ae232345fb8643029a0d9c0b783570e650d9e1b480030c0e0e3a0a6d0290c3e053209cc01d02420b4c089827b06ce0e3409c83d880eb121c03a8b7c890f1de4604413985b204e21ecc3e507b61df43858509090d0d9e1dd8369000618bc1c0816f06aa0d5c03f86ef06ce3fda00ec12102360b4c089828307b21a341c6838900390fee75386e1095d00761b48db10a522b3437084db0e1e160c4df8575032a0b6437885fb003a12f426583fa8dc33a9c14c43fb89720fea346c3d90242046c089828300061a341c7801f00060e3c546852906aa0d5c03f86e109aa133c64681950092321425c46e180065282346c3d9050619861b483810b03000c16c85030c1232fc2c0866104462df2330c6090b02148c5be883919a50f661418121022609ec1ec83810712000c54686610202369c48c87308cc30d541ab807f06ce07841ed416f82de14621ecc28307b21982334c00305b2275404f8a9518ba2efa330c003071e14441b48db12b26469c552802687b30b4c1c683bb06d20f6426a862e87b30eec2b8836900060b646468607099e2fdc30486431912053430f902907b20f5453085330c7f18fc955855b272226ea0a6ca65029a2df231fcb3517422ebc4348b6a8c5f2fdc28185710e76190c30485d9288a1adc37246099bfa2e020dcc5d9265206e2303c3bb000632345fb85030ae21cec32186070c3e40a41ec8a611b72176499481a516f9181e334814d17010f0e8c08b7e8597546c1e182ca8bf7000c16c89f1071e1e0c5e445bfa8822e0a2d6cb7527962e5a2c7cf0f085e3d7a2b8c00305b22a0c5d88bb724e62dfa2b3d3b70bc10026004807c8a5f261ca4189c6897312d44ae832b1531128e39f86e08903159c21d446b832a16ac49d44639cda305a224c09f184510de04d8472882317dc078440ba3463e7c22191ae87f72e5c5a18b5515ce54245ba43c58c5e4504863831520dd0ef65679274876b1f7c90943ad817214a432882ca8727553c1c943ab8cc227d21d4cca3255631a21b7d6471f0908c659e85910b3246820ddcb7715d20efc5b441b995da2df45d889471741057e1b98b7682672ec42ec8bb2822302cc09983ad1411023e2d68504803b04cc0dd4003823e046c00e828700060074118808f032614ec16c851309b22584039853d02c23414adc85150a6a142c0df817302020b4c139878302be0c149df894506661ed404a81111cca282c52080370f560012088c01907523bc459e811082bf1e0c1dd819302be34143a7929b2b7208fc0b983dd072206e430483ab0d2a00546d191d90b1e0ea4346889d1416009c4eb8a41255600dc737842f06dd06e61ee83bb253605cc0dc8607249e312470f87530b9e0ee42c788af075300642df91572082102c8b341b9915e3f6c6c9408f8506007600e80030462142c16c85130a2a50740dc828f2b6e4a6c3a789611a0a20940af808f07a60c0c68c408f85b20eeca0e8f59115e023c3959592803b08c45898003046200740c982d90a264a6c29e89610776058468285150a6a142c14982d308c6209413887830af60a2c38b83d3074e22bc04790912b2500761c5818b000601241188113003a0e6c29e86ee803b000c0c581130a860e2c289817305b2007417d853b0a7a10dc6c283bd0dde256a1c9d52d188506e614795b8829f2cf408891a10b32467a088c5910b26468a078c5990c4e489c90d40b99b92383205bcae507922dca047c8af1805000e08d80f10006083408892a88007) (q (ReplayFast.packedGroup 6 0x1ffc7e9811b0952209655384e28fff44d4412913f106e040422a87fe906f209489f82911ec202ec3ef87f10f5a1e843ee87d92272265400d844c8fff44d43ef87f10d06035c84b884b0ffe1aaa412c6830fbe1fc442588f51ec2047c405c4570ded1ffe24484e28ff3122435547df81ae425c6ac91348fbb014c22195e48fb33f4c06b90972276287c3fc47c78b2e148422287c68c7f165c22280530c7d1f2e22294aa8f4f1b149f640d78f4e0a0c89080d7050a3d8489a8447006a1f2c1588273219e01442da8d570ffa1fd43d088ab0106303c0b994ee8f97035c89a828322420a147b0828704e600d489f90cf001e111c02885b505b6040400186c781021e643d187f511662ef46078343290d035e143913f050644841428f610d8e450406b8fd3085e09cc3ec40d7823609cc3da828305b640d489082850fba3d84018817d219e0144141912105623cec143913f0f96355c26e87fd087e035a3eec28322420a147b090cf15ee1e9c3e5c4890f951f6686787cbac3244d2317c2830c5d1ed614186448d8f0a0c363833a8f57018c71246c78d8e3f4c255c90f09561cd46c247a7850e44fa363c0bb0b520a0c8908683050a0a1c1398f61227e433c89a96190912497c50f43c78132476c3d488b9283e032c1e394708d1b0b6434640b5816a2ad2240c6c709011dfe4ba875d99de446c821474b947a138a09fc99f027e0de41bb8a908e9306543be85e70bd224ea3a1c10b2c1a039a178c2f107fd1cee50e81708dd3014431f46d98b3a3e42366c26905a1099e13382da8d730b6c16382928c8b0a14317463d8072360c74644b7906e24a2233c12b006216cc42788730c7a1f9c69e895f08ce03a425b462d841a1d72314c3c90141162608f801c8b0f14fc31a43d79ea20b6a1cbc27302360b6ca01869e86930a3c1a44191881206421c1c44f09c5028e16c80a286cf19ec67f40a181422bb21a4c27f001d02861a48a5d00062864114838315e61db490a889f107e028456f8ae3123a0dcc28a8af081430d2452e8003143208a41c18af3242a227c41f80a115e21b143a1836681432b8c1a48a5d00062864114838315e6485444f883f112649bc0508aef0c8a2b741c3839705aa2b6c071870315c20dfc751829504b20ae21cbc3bb06cd0e0e1c1873b15e10e0e0508aef15c6027c1b4836707760de41b98add15be0e0c12a834087071dfc499834914ba058c1c1894b0af624ea1c1c6290c5a252a050c6b90e762bc41a48a5d00062864114855911322324449866315c62dbc1b3836906f20dcc1dd8add15be0e0c0b180a1123619b456d861304ba4d92050cae115c60dcc56f837915ba0eec1b483e90e3249bc3bb86630a8a0d2452e80031432028449985d10bb2174c2eb86d915ca02441eb84890b0e2b6c3219285072e22922c3c16304ca4d9436082930e961b3412a86d112750f5e5708ae307d21ddc2a2893512622b9c1eb85890b0d0f5e33283d68d731e9c56f834914ba000c50c82290ab2227c41f87770d722bac36787488d732bcc39d8af1069229740018a190452156444b88df0d722b9437485d906ce1c8455d46b98692144c52e4383869229741c18003143224d449886b91d46099456d47a78e762bc41a48a5d000628641148559112e237c3d38aeb0f560dcc57147ab8692297448b851315c91e9e1a4850b14b91d9e24c91f48e930d2452e800314322b8c3a1880a8e770d2439d474395c60d2452e800314322bcc05c8703160e2b82395c0b92555161e2638ae88693161c1a48adc8b0f2bb43a18af30eda51fc44f883f277a2b8a1a4caed0e862bcc3b6834915de51fc44f883f15c6107c1b48aed0e862bcc3b6947f113e20fc0b9893315c60d9c2c38f9507760f0457886c515c2291c3a4838487df1db43b3897886932bb41a483ef15ba0ddc57143ef95da1d0c579876d044a156c44f883f0e562bc43c082d914321d0c579817315c60fbc7ca47a5913207cc976474395c62bb404f8173014224cc1be8f9506ee2bc43a18b0e8ecf07cc9d3474395ba19563838709000e2c422c3cae32b8a2bb21f7c0a108ca24cc3818ae1070b1b2c1c241f186fa274a0d2c22100f61dd41be95cf033102860f88aed034a2bbc32a8adb0ca62ba416c8a1901422bc41f78ae50c761d6c3b993591ae6225c44988df24de219c477931904b211145718e490b0d06960508af107de2b9431d9445119a226c0d28a19259e2bb20d2c0a115e20fbc57285d90c76000c52e8ae304460df40d240a181421cee28a8a5c87df2bb439d83ee8e7f2ffc41e87b710de51a408543ef95e2145c0f8ca5d01432bb439581f115de0fbc0508a1883e32bb43958af105b2194c28881f08e571cac57647318e62583239dc5130e562972398c16d113237aa0f8ca1915d22b9403d8d730eda07c457943ef85b22bbc11281730eee1d5431d875b0ab229a444c8613119219c42e8872b15e22b8c1b3809f07760da41bb8f9515ba270c52387cb15e5028611287770c7624d449892cf14d2224c44c889f24de219c0b688c90ce216440508adb0cbe2ba46b9939319d24f8403b848f01361fdc3d380ca81431644112854507de038c47792852c1a043402885b50bee00bc04c807b0bc222ac3fa878501424e840ac87dc8e57002c5714717a73a2fba38ac5f7053d1c3e6678cd08de338fc70d46efaade) (ReplayFast.packedGroup 6 0xc242b980d5290618d40a9845f03b204845c2848d06ba41a416480dc86bb0da4001905b1b6e1234834953f25ce13c44f3835d0c450c2682d80d50c6626e430187bc852f076406a8db7094a169414b94831a3a18dc25985ee83b311540db811f1e5a0404808906d297a112c83141b7836e15fc7d941b786123cb480884a520b6168c02080d5036e169471d9027238a1fa442791ef08aa416c06a84dd04fe12b40ec901d20c6110c0a041b7a0da0354252905b06123cb422383d92022117c32282cf0896418c0db9473269119161848f2d20860a3c0a9906c8c5f1224808905b087b111c4dc430981aa202a0ecd05b095a12ec834848d2899054e821828304f6117c80840d58d0641bc06a8f2d20b60d2483684470c5e40440a9855f1f65054e06a834920da3cb4317901108be09ec821905b088e0b54341906f02a6409c307941b20d2122cabf897d06120e8c06b415381aa0d248368f2d0c5e404422f82d520b61a0c83782d90cc636dc2fb961d0f8e1224245864520c619e434480d920d20054aa281d903be14ac0a9843c81ab115c06a8481a0b60a143c9901081ab416c24482d91b6e194483180631bfe12047d9804314863bbc0c68189098626cc06a448187621244837867f09011946142901120b60a4483685970cc6110432895568dd302b41d880430e4a017449b89b2890312246db848d20d24d1430184bb28021202328c8b11096503a322c49109163ecc0c090688c7f57d44314587868a035a1cbc6a70b0d0b5e02384a90b520b5c14186451a3a0e5a2c4c04723f9161e141904288bf407482d85b500a200cc70c87e90fea098c3f591e10fe21e842cb844715b20204afc86e90ee2117a2bfc4a90a5f1a0c08d882487b3161c24f405fa262468427f905680bb290c710805d00be26ca1d6d21f138252ea033ceeb1e76019c4e54181815a15fa0b5c16b06bd042e08587b303010eae421884d108a1fd43d1896e8323064442142e9887e519210bcedd1df5074e76790eb1df506e638082e9270905be2d295af02de17ba0dbcf2d0c7e418a0d9c2c1052505be37686e719b5054e0e98084812704e413f8092827314f400187350e5e04e4288809304b20184394828b0a72184c08f82d90202112c267850702a638ec68e852f138209cc19d8a6112fa0eb45a58b47042e35f20a9c0030e6a298430985a925ce25f45a58b4702a6582cb0382d31781054e00182d9153e237209cc09304b201842c440938a72047c16c80930c0a50a43688cff003a0a4a049c44b0e6a0654397853d0a7214cc309811f00060b6421f813907e24a343288205040e06cc24281b72a9e00ac016816f0a22133c08d8507009216a43198d1d1e9214bc55f8cc114c2024c5a58b47042e2282049c00314c204040dc85cb17c2054c0499147091a450a0dcc00314c22fec0018a6105b20eac1ec809f037240da1d5c0031cb105be14383aa827304e40b783ab851e1c120b7c1390e6a047c149801d07e605bc5f64139889614e416c85a91a3a18cc301963f0a7a14cc309800314c20b4c28883ab05b2347431986032c7e04e2049cf111fbe3f1c7eb8051012518c63188539130d1f760e293868f833a6483a479f8bee48fc91746c78432087453a43e987da0fa45a844f989f20a84177875b0eaa5462324c58d127e0a9231bc6010c6d13e6011801505421a7a19ac6491d360d9215fc7df057e4214143879f066a13e486480510006040488885b50f8243f488480350d8d1f0615f828321091e7e15f9085050e44442239108866b01c47198335003a43f219ad02509f243240808ec50f3e1f040be8305066a046c7e68ef722090cd627c90c9057e421408087dd066a0ccc87e911521ea40941a28ec51032176a3eec2bf210a1fe43ee47ff892254ea3fcd10909f243242da8051057e42140018101006a165422380810f321e8c3fa88b3177a17841a186d305062a4c87e44f9857e09cc84242bfa2120afc88684f908861f7a27cc7df057e443402985a3020223fa15fc44b0ffe13e4864811b1f9a168c16c81012bba132c3fc8c97192a1ddc08f8f530abe4d0c02682d3057e2f6a3fcc4f92192046c7e682d928be01b43fc47ff8fbe13e4864844704fe44420a3c321028d1fe671984890922444ca418635087613f427844f9823e09647a987f909f244523fcce3300391fde0e580a08fbf047c7a947dd850e44423ecc3250f8513e687e810109f21fc43d090c91d8a409227cc5a100665252226c7f7295634f4a0b84f928b910be22595dc81af035c84b87df0fe2212c89a87f9226a035c84b87ff228216743ef87f10f5a1e842268101023e046c7b08fd30fba10bc89c87d928c6381487b444d81ae425c89a80410ffe45042ce87df0fda22e43f887ad0fd247bc2268fd30abe10fc6c3913b106e3d8442d913908820a4489f485b8fbe1fa48f7844d1fa6035c84b913500821fc43d687ed11721ffc8a0859d0abe10fc6c3913b085e381425d90f709ba198c9174837887e111c221913f22721a1c66a444d81ae425c89a80410ffe45043ef87f1109620dc00980431ec21134a60913a889b035c84b913500821ffc8a0859d0fbe1fc44258419088e110c89f844d227120de89a80d7212e1ffc8a0859d0fbe1fb445c87f110961fa48f7931121ee57bc89d848b2c36388ca268663087e12b426e47ff8d06)))) (q (q (ReplayFast.packedGroup 6 0x159e34186f68727049c1b4856728ce0fcc1c98a108acf049c1b483f30006519c4474433824e10cc030439380060fcc4704345824e0b9414282830f6a52c4080800306890d2602880350b2a16d42238566868b0fcc1a28393069239ca1c9ce2d00c10d161f985808413049c1f9839304120a1414187b52962000c1a28581869234321a2c003020201842da82e50b2a00d40288447268602043d188b30bc21b4c08d86608413015417283930b2a049c1f883f50076082474a8dcb092238642af87ed13b222e408f94b10cc648bc91c8e2b28ae3a22104c2e5007602ec1c98595041237bc70c87eb23c217cc2238d310b021a741a245f3a8ca0b922c0c2e50726047ca588663055318141ec8ece84130e4c17283f107ea08242f885f70bea0aa47198dbf0abe11041ec8e3084130b9401d80bb07260804104858111761fcc70c81e50fee35fa2c0c2e507261654248812700c209641f883f30c4e189438c8663184a52c408f829306d20e342c04393824e0b947488efb042e166c1c98de9008247143f688b90be6490478045f39df60b9424880548727049c1f982830f6a39cca5880030693519c47043459bde3b8c6d981cb0c79049e1438349068a0a3c6e3812707e650cc001834115250d261a28349051e371c0938dcb0ba20fcc28a8393155237cc4be87590ea20fcc1fa89ad029a2aec97586130e42190c39b8bc487270a3c0938340868b049c2f9806107e6091c1c98d79025e354418b828f1aa60ce41a28b3a87270a44093828f07260b943a18491091a34c468f85a50e011d0e123873992fa385a1c9c28f05ca0184093824707e625f439c825900e2003c2f985d1041e080410483f50f26561c244843f03ca0d040c98a5f0726138c4ea88a115761a3239cc2e50e3b168c02091c50c9b1fc442588f6824f1934143805505220a3c1728d7f19f6526c6e3817d024e37bc248871b8fb237ca093c06105220a1c67d8051051e371c6bf949b00aa17cca5682e50806083c10083f5024e50cc6df81010ac61e64762464d869201cc17285a3050e015474687f10f421a142f98291051e1e4c0308e97092234c46d9817d1d8a0c849c545f381760a1c02a45af8b3e34021d0c44701d101362cc869300621ce42ee956d0e3a1c6c421804d10890ade25d9268847b0f6474540e9807e1ce204ed53f0146137a026c5c709ce086440a84ff0336176c3498129047a00fc20180e9074217dc3f3804d0e8616bc481404d809a02743c240e98d6e0fb40aa8129047a00fc201882b105a20a440f88df03f222f46a094cf01d216bc33285f3056e19323dec19b27ee1f6c8e688f10ac601340fc4415813e2c32209ca6b109a1e8c42187f5088e16d40288d57177a104c20a8b0501011ece2238d42876b04ac1da47439d522394a6746df8eee4eaa078c6df0ad603c2037c06f12911ce646380f28e4b16a4380c6030d06126c31944b9888a014c25c46df8b321ab495b88f68cff0d748244179880a05e21fdc1ff07f519567ed846302fa2a62328c22525d519264d280270656282a322c655161d128e39c84a28c5f0b64049863487670ecc245848f1fde0f461d9848b23420ecc245804b0bea415c196862f1f0e3b340df81e322ea4a0439087f10fde1fb434288bf106222e4002856107a207c4af0462fa0ae18bc348919a8c5f00f432281e30c5d191608b92988c5f23ec8ba42038156491a025c3b3091642cc82b83b30916123c7f78ed522ea1224317828322aa0c748d082030e42012c1428f86809703640df80310096466a317c48b091e046c7f743b38c5e3fd430983b28c6319e4271462f82364a6431791b480bb115c02e462fa32e078c8bf81bf20ca00fc2cd832b0e42012c8d8462da42621f43f988d48c47000c16c93c2804b009432446198b36586a302c5952aad17ae4928af487b312641ec434985220d22118c75b0c59080e309823081cf080c07342a58cb20a92059c2d90165170e68983408a3f496466942ab8dbe0502121c5eb2a0904e63d293c081670b4c13a860504861cd4394872f0c460fcc99c8b6505f2047c00e80b30b4a147a059c1390c32000c39a86050c460aac5b280b3023e298499c94e300360fcc39786130a721b444be8293168e0d642e18db109e22d2c4f78ac9153d188e39a860505562d94011862328521cd40018539012618c471d851905fe16a46f886eb0681188ea148605055602cc011873516ca14e43188e3b05fe16a46f883410a02047400e46198a7a14ec31a41278c0a50a430c404f824e367c02745ef8ae2390226bc4d70ee61dd463244d799421dec633448184524c943a1445f96fa2ed43788b6a82a72dd459782cd172d037619691a081ab416c06e906f0b3603540a984890922122c7d990691a363cb41ec906300a6117c221906d08aa2e540ec445f81ba41bc82d835d241e40421ecc44b072f12eca9f435d808e06de08d818082a7054c80881b720b6037483784811e5a0c248368153050e4042184c051006a166c53584470b6a210c6a1934309ae215c3fa8667044220cc5de42978886396c34788e883b3129c27141538f26416a06ec0dd02a60b5c7d9415381ba054c143906c82a7054c82d80dd050a3cb45358397036f09cc80e415381ba16a482d80d509121234319860320d1037680881b702363ecc82d811f1e5a0a5c83684470c5e) (ReplayFast.packedGroup 6 0x12e02594b48dd3426c24890a08d9b3d944dc8f328d5f000c16c8aa925d626b22d8d453216d15f608d857c8347199c96581a30d261f443f385b107311a9e11395ba8d3b0ec40458087042d19fe1d884c300c6085a233c07b0442225c44c87c902da06140f9833e806308940ab86b50ee215649b8932b112e224c02988df10ce055c35a822526e224b43b893c713be263c99586910bae00c4233948c85930b2416d428b851630042c6893f0c21197632e82da8cdf2d8433780d5062b0c5406b466f862e25c2330c52121010e7e0cd839e8cbb19743664607855e02822f9c38d27d9017609e820e80ab015402e45e180aa1aba2efc0551569171602a86e882df01540b740b580aa02d22e1c0550b89153e02a854e8b7f015438b43fb80aa0fea0e6c0550399044602a811085cf0154173458780aa301a2c0c055132507d602a81f483d301540f4457f80aa26ca278c05512f512ce02a85c28603015418044af80aa3d520dec0550379078602a81e083af01540eb411d80aa0472234c0550e65036e02a80da88b701544c2443980aa27ca219c05513e110ae02a89a287eb015427843f380aa12ca0c7c055031d0fc602a84ae87cf015422d439380aa10e21c7c0550855085602a82148417015410540c780aa031a042c055010901fe02a807e86c71e4c81c4353950a17645414349864603521a2c20d2a690cfe110932e8627088c75d42fd844e1904072873f10050bde05088d30b7d0bae01382fd13490b9617080d7065640b4790844720610b86188831301a90ad699485d906a50aa670982dd04210a762cb89ea842f01541168968802f005c17b836282f712ec0bd4213845a0e6a078c32b09221c84078421195ae0cfa107d045041e3c94142900728ca083c79282110522412a108d0070882411c1708792841f084480382a90426083c826829d1f5212441088217200d0a761089007041e413414e8211200e0a1c8258273202e1a9c15a429da8f219fa109d04b04220a1c8034211842608448254213853a091c1478212853b0a74244868708aa138a170d045041e413424583d920910ad61419036853b411408f8f25053a0aa408d8fa9041e41340808273202e01443ff42a9888e0a1c825429d82363ea4822820f209a1c748034219897a54fa107c219041e3c9408f85668433083c22b8f248427411439c9006841f083c2bf8fa8841f083c82590450426401c2d480bb0e021efc10bc28304e640dcb0c90168427083c82590450423111c565420f8cfa16943808291050e083c08d857d095217b4044420fa08a1efc7929007041e10fc221867d208e1704ae986f30e71083e803957f051e25f2104caa70403047c00ec0550039074e1bb8b72816f02dc5a041c5899625ca0c8c0870325056611092e1273d05464a085e4825f0f448614127810e022c3b240c58dba0352030cd991a490166043808b00550156093805900c234ac1428055024e01846d78061024e016469585e105ca02ec030812700b234ac1428de92afa52bc780406180c20a340a8812f00b203141728cfb1f1a1c746984151825e0152030c12f00aa04bc0308dc705ca02ec0a88e970f25054603080590be5018609784330bc204bc02a806100060b94a58866302e60fc41fa81510f261244a9894571c7209343f591e1055105466f784911afe526c38d4061825e049c030825905261784172812f024e054418280550076018412c82930b6a0fc41f983f5038a074c6f78df30dba056421f811f11ae4b0419e8d7f1b02486c6f081911b7d074e172812f024e0544182805500c209641498e17038b083c3af84912a6237bc1ec845729421b4c0e941598b2a4dea0a8c12707e6519c549412f80b20314093828505061ed468694b1000633d40978061066634dc2348d08825f0fc41f9875f15264fb41ee4059818a049c172806107e600d4028805905061ed4a588101000604bc05d81510b2a111c1a4808126861b4c3cc87a30fea21345de815915260bac74b4159866605620a8d4b102020a0c0308e7302a236bc76287a3109a486c780412f80b21ed4a58812705ca04bc0e2811b1add0716080828300c2014401a8447069202043cc87a30fea21345de815980c205642c38e7a82b3177436e8d9080b3015409382e100c20144172803500e2031412c83f300b2111c0ac810100060d2404086d30f462134149838f060a49346bf85dd1be50566172812705c2031402c94b100c2111c2da80350cc61ecc2ef849111661fcc29086831bdd01666f480590202056202cc05902b302eca5886070cc655f477d82172bfd016603083bb0ea208041fa82d902a23574a31843f088638d476580590996364a0a8c0bb00e655f2062c12700c209641a2839300e20a4c0938209068a50a41c9806100a20b9401a82e108061d8c10983e706d216040ac8ceb1d2238d46f480991d1a1a0c14e87e90fe20acc2b187ad158204041088d4d018a08640a887dc82b30824309834528521604093839300c20144172803505c2100c3b1821307ce111c7c78cdd1b9636fc04c86831582040400180810faa0d244c487990f3a0acc15a87f50ac61ea43378bbd02b2031446686c7038a07e22c0c34500a90e4e10483930b0217ce68685e1823e181a2c0c28d068a33ec68882092852341c09382e100aa33d4502860687270e4c08086070411)) (q (ReplayFast.packedGroup 6 0x475b80b50a8e3aac909887710e6217c4688e4b1d06080c7178cc309423a9202ac011011e01540e4815b07b2067c67b84431b41067e05a8547033e11042218d2d1a4e484c316887519fa214410a82791a05067e1ec8001016a151c7688ec7242618b44398dd711a2011c7258d551d09056e04780110392015405a85470432056c6908da5088e3b7c76d862d050e37720adc19f02b508660e48055087e3bbc0008d330886111c7688efd09861704a4c81eb8afe3b320e4c055087e010c08b81c3a8de06242c340558a9215140e1811708ae01542858c9c8387000405a8545033e4b540e18ec708960f6464a823d09163bca0e1c0b5033e4b546d585dd1086213c38d8d26833f00d401f8cf682d3045c2e284bf2a7d00460088d5b1a7e00440008d77007e02d40ad8d670a8e0f646b08d6b24264b5443a862d088621446a28cf1042a09dc6a5415b8e2e2174a60408f8022000405a8489094e12646bb8d5b1ace1c5c8f78843243634fa008c0b50e7a15242a281c30b32004401d84912bd248c40cf8843109e3b6c24c83d919523b1c0e485090a1607ac10a8c3b196223f45614011843202d40e185990022151c2a28ea5049a3aac204869109da21d443c8851093254fc25d8e9d042a382c0478d8b13fa38bc2fb856f0b6609e4758408f84323a9400880b503861264a9f84bb097e093429686db08fa14cc2a485450a6a023c6548cc91642187c0618cc505b2295a047ce9d1d5613b443988d110ea2144348823f0a9205a40fe808f0b4e366c758815b282e398c1448d1682d30854705823f0a9201fc13c81691d620114a0b8d16849b02d46e88eab09da21f43f988d51b35086605a81c30a9621ec430887909da3aaa10ac54b0a9229120e1c0011d6e00040e18ed1016a167c0cf83d91dc9070e01d80b50b3e004400081c31dfa08542218d33023e3bcc2768879109248c4244938e842b000401d80b525aa3bca0e1c03b03d602d2008c43f000202d42a481c308aa112c22b8e9d029e3ac468b84270022216473187f30a420a0c6e841c3887e02d401d92d500023bcc1a58843109e070c2258ec6838710fc213871b1dda11646934001816a070c10a843f0432167c25280010076245429892d51db6180c93086331dda16a46f1844b1d8e109c42788a8800310fc2a585491ad64b542768001006a21d46788851089e10a46b04219842a02d42a484550896115c7588e9d1a2e164c0088e63003a2a9a10ac219042a366a10cc219016a167c0cf8215038634fa11ed2d51db5086610c8da5042b08640e180b5042a093401b82b71d4a07ac7608f8d047a072c2a38545175e14d405042b7816a070c10c82150b2609340cf84a507061fbc4308cc3056e38ba1c1c24d042a164c0cf854710f2484c75542b79f1a3a0c4658dd10b521a0c71d424d9ace09344308cc31a9e02cc2b3424d8a8e21e49098d6a842b08540638d70842b085476f80c7894a19ec2d283672906347430080c6842b093404d8eb1094a19ec2d2854b0a8e35241b38d1d0e3217c4300895908ea1b4c10a88611cc622fc1928560849b167c0cf42198c0615242a2849b0d0618d42b386d70e521cbc10c8483024201fc0428501174d067e246962d033d07de2cf80f30f16488a0f5c4412bd9070e08d86830176184c76493dd0e8a151c0f581f70e7a151429b8ccb0f72296205ac2b71e120e4c05a8d7b028b1a0c2be40b5816a37d41268ee9056e1c9478440b5849a3ba40a280b51a720e4c15b8f09070616940e18f03004e182c76b4383849a3ba415b87011e11093675e8145016a34e415b8f09091a067c43191ef0d061fcc4218a6b1e0616941438e3b1bea093471e4145816a34e415b8f09091212a424d8d7b1d7a3ba40cf91ef108629ac781864d056e3c242448ebd0936051477440b5856e3c2475e82851bea137477480b5091205162548d7b033e47bcb1940b5816a05146bd40b5856e3c2405a81170d060e0a0a2c4dd1dd23af41428df50b46152c2a3809b091a11bc431828d0fe639f40a280d489bb0f6405ac4dd016a3b5c75e8441084e213c421940e87270e4c6fa843f28ca3af2305d5e3084d14c62a58545099a2e821c9c5450726131c5cb82b71e1216a43808ee905ae35ec2468ebc8727152c2a28ba0856f0e4c30582b70a6232e215bc3930e663ba475e82b71bea0d746bd84910976152c5c9460b87261ccc77484bb0c16152c5c347338c163af42cd848b0e2e217c423912b01a9182e15b8df5050e3c0c3058d39088e3af21c9ced707261ccc78184411d791cce15b864d850e37d231fc03b06950e4e1c98d390c170adc26ec2851be911b62cd841887270adc6fa854b0a92014c214885310be0e4c6bd8ebd0e2e0d7477443938a9615240298429109e210c0178ebd0697166c1a542b788da3af415b8d7b09220e4c76b8443211e1c6a1c9c2b71af6152c1ec863e856f3af4236864d0fd2213c8f787171dd2127408d871b1dae0adc25d860b0e6610fc223817b09ba3c0c27e83928e673af49b3864c8e37152c2a48053088610a238bc48b2bcd1936a44846c8c7f18fc774446d9a723af42368d7b0c9a11b4ace8d7a816b0a4478140b1816202d231fc63f10f511b675e846d1dd206060218117030111b62a585470bea122c23689a110c50c067868f3709223cfa15fc09901360afa14cc2990601) (q (ReplayFast.packedGroup 6 0x11463d38634863b0c7c18e80d488831acc37c86a10ed20854929443d88a252621e8c3d120d50d8e0208a8e865300fc01e9422864f15ec2b98672853f0fcc126c3e70ce508869e892ab16fe4fac6c941a7a98a2cda096c32706520352087c01d052501be139806e8217069c087960b13910336252862e819318d439a8088814f033405580a70cb9031e36583f28107038c08692db26a102069aa922e80c7167431e4001a072000482080c700c63e9c000904106c63bfc79184a5207e0204041903d091a29ac421884d23de1ebc08590050da24084a2680c9095a137a085c00120820d8c79180631f4e020c81e848d0879020e2ca80631f4e000482083631e4623d442687f30e4a3a34802408180021a0c8204063800241043418063000241041b180830956129408d81451d924f7404485370bca0b8c35c874a80c7000416b90408003018c77f8f23021640fc223846d109a1fcc3d188430fea00047d38081207e3864802410b80023e9c041c11b0d0e076414382e92009018e0318291207d018e2e8822100023e9c08b84a7050a042c031903a800312440008f23050a1102000c4c1207e124401d859b0806363c2238a6b0abe210c42690050fea1e8c2548273020a040c80a82390b6a1ecc0288bbd1aae215c04181550d6e0ac400082950c1e4a1481e880d1022026c40f81f90f0a04b41a64001898240fc24884470abe401413990150b6a215c53588430fea2ef435b803b0f66199433382390b3612a40828847117221343d791e90806363c81085f701320a7c480947100020932227c44f0021130647b884d0fe65674143900488831e4c802410ba07e110408544a984e63bd480a436386c6115c08f84758d06138a235c50d13610d8e244828506c64012110d039087e0a14085d4652009020605d828704e640fc80a80511aae2ef404080830442038c0aa810a881b1a4c18c956c86d70dac0e18fb486d73ccc7038f1e86cf2e8c53d837d16ed09ae1b58a7082d709ac0b541a793c22a2c5e34185852a0ae20abc15704460dc435e841f10721f2444081a703090be65b392aa857f138c3b384e08193040415f80c880fb13cc5be4009850e0a3c004953f00fa0c1428e897c80fb002416c828f2a7e0d9c14385d100fa0be41a08b4885f318ec9758341168d01f6004953f06ce18ec2e882d9077601f406c92eb0dde2df206ccbb125562dfa03ec3bb05b20024a9f836705a618ec2e8807d25d62f4c97482f915f101f65f292ab17a9002614782d9050e18ec2e880030cbe132c00486e500fa25f41dd840d195e03645ef407d80061b9431d85d105b201f42de8c1925d6306a03ec63b0ba211ac1dd847480130b6432b84cb19fe046c08f84bd051e0a1c001810100fa29840df83bd1f7e3f6c2318a990caa070c0044367800614ec53042f98996061a03ec07d091212a40ca953f0cae0a3c16c828704fe0d9ca2784c106820be44be8c0c85f318ec3ad85d100064aac04f86af184a52ec1b082f9000e1462260c2d9176101f624484a92a7e130425e8657051e0b6408d82870c76047c2e892eb04fe0d9ca2793d102020ef47df8463139e43b432a807c895354fc32f84bd0cae0a3c08d863b0ba2000c1dd84dd25d614042548ab68a031744279c6ef166913761dd953f097a195c14782d90236000c26e92ab09522b4226ec2d900062ae4a9f84bd0cae0a3c08d84a986ce047c32a446b80060b64372840d18da4f443358cae881b4bac9558c6e830f14eca9f40d9a5d61bbc636401781a2033c00b4075844e16e2014c5150a220b6403a84a70942137416a86870f0219e43da84ed0ea612a401480d9030e56c41c68340830f0b6416a80bb0819036603a84a705b21a1c2508a0b05b201d425384a10d0e1a0c4eb82d50f02137433c87b509da13cc13085f7234e12a44d2945501b206fc33180bb007a1b6438f818714ea2df48ea8a28830f061c3f491e9064e0f0438a800d0ba910361d48b7325561dbc59a8f05146900a63da86870d061e04014846b04f61032276c4650866300414944dd894e0b644c044a985b23ca2250c457008503fe03280fe83a72d04015c1d314ed005e00b802a89371dd435344838a7a3b3203ac511094e54fc26185091dd60b64031851505b2500c06c800f071201d42bf447d8cf2021223ac34112fa2d0a0bdca39144a05ec51a446f8fde15ac3c74459806655a2214c88f1c9218321a4c0b9277230921a2c50509860d120e1c3210691010e02181c2884f08a4209cf4f1bd50eae05593a287333cec0e242a785860a9a1c9c69d2529068e15886a3127d000600081a287070004209404d800201321a5c0010f790b7e00082de85ff00041cc42b78002307a13cc0010f9d093600088ea83f300040fc423d80021e5210cc0010e8d085600088a4834b06945be420380a216d41d541c9ab72058c0218586833f520c2d295d30c6e0fca0bdca0d14520dd43b9822527964b441dd8897103e236c1548a2282b71bd44da86c51d420bfa05acb91147601ec54340a989fa05ea047c11b03b1018e04781170762018c2278043126e552433f953e80c7113c0318a42811f029c05485de80ab286c5cb401189320e5a000c00100aa3adc00880b5011e078c74187210a8e15145d785371769023e04780550022366c05a80471ba2151c3168eaa811f015404780111b36) (ReplayFast.packedGroup 6 0xb1c1384081813217dc3128081012e22d40e081c723d2158c38a8e15024a06e4159843c8a0358a405044ff8d121e0a27bc6092b260ad45be84f3991e221430444e796562dd45bd8b7710d22d8a26ec0030c4629e226cc491258913067e390d90922434a255c43f091247241cb8ce48663165c27b862085c30cc417080d7065640b2254c6e91f7112863bb86430ce2230c975449f834e190c9878790890f046c7ed425b92ca096a242c227045628d2194c329201111e6072848088ef13bc7a6446d87aa38021a3c6b706ea1b8a0bfc22928fe1e940bf423d868e08f2104c683041111262248c10879f4c645d042098412080437b42cb85961c2c05c405d879e0172221c36906d6070c2d883252016110c80444679ea21382003c7090e0e001c4da4459845a05844b0808b07350eae3be87492c21045608a83aa88a31274262443d83f220b2137c223105e2f2a10ec21d0aad004e009801b04de25421f8c3b103120634045808707e21d944f2845a87872df470d8bb482bf2d5c0af8ba2878321fc1a04393967e2d2cad38b46870b12447e5432381260972136c00311c10816ac38fd683270f4c177951523960e1206ccb7f17620364191800b150503665db832315062ec41d88b7f0326036404f83bb06d214f41bb837117722d245ae83c10d8a2db49999605148e3a8c12a871304da16320c9cbb116fe08145d492ab0326027a191cbb107262dfc97a883d1136000c51b8deb06450e4e5d88b7f07862d24b1a8392878718a41e5853d17710e4e5bf83bb1762000c1028ba90a2a2edc04f819306e608b45ae853b02c607240ff8392840b08142858a82840b2dfc2848205176d0d2e1478ad4840b002c5d841fb8bce0d2a0c9cb7f0c522d24ab283c3032607eca718b5d06e20dcc5418517176d07ee10281fb0a262a0a0fdc37d08a1064e5bf80a1171a10f40fd820503262a0c908845186e22edc3c48b5c887b2dfca718b5d06e20dcc54183238a2a2eda0c9cb7f0ef6000c51b82290762081497f809f11320da40b6819300e2049c08680df00fd0c361d08b42861719bc185832306190a9e1538974857b23bc9bf82bc83df037c0f7920905a10c262488308882b183c7fa440d87764ee45b843f596522ce41e08b2a87cf14f44cb4063891e018a059c3890165045e08b84a087270e2c1c940a9889602a20b4c49d02d106462ce922e82c305840c84179847205e2153c31d0eb9008e18e8b08802b005401140af815e0a9a103c04108b104461038110812f08ec3cf404f812e013a1dbc1dd0a9d0bfe33382fe822307ec088435f85de0d7a1d6c3e507c20e9c19e430d861a0c94801430b81aa035c185866e874b3bac00743a1816e288a118ce8f2b19056603d963d03e605620a9c1530461008e01180ab0d3d0db61928323201d0aee32182ba869b11dc271434b8d8a17a4105431986ee2e0a173c70f199e3ef401b900885c711043f3404d863201320bac6930076100c18c8129074217742e3840d09ce210c0e3876902ea20541a584fe849b1db4182871902e60b8c03d937d26b247541268d73115a226405d83691cb20ddc5bb80a102da2d4419f86c501c62cac32f936504ca2fcc75394092c5d0b8e3b6822505c60da41b6837716a228a414f8559112649bc1a68b7505a62cac17384cb16ed0b9e96c83eb04b237ea171c22505c623e472082e716ea0d3630f833bac160b4c59542e790aa14ec05042e39d860a7e5bf82d914510936233935884632e6416c8a2c833f0344024415796b64f2c5a84151827a028208ec7e311a9046627084e308f21312085c3230dba535a074c5c10879036e1d288f4816f030c05040b38bda1e9a049c5390112024c0ab853d0165024e06d83f50e521cbc04980b700060b6422886cf0a31036e394872f012602dc00182d901121cd4309863b0bca34742de85a912fa2d2c54f8a650b9502de16c85a51a3a0a7a059c2d30006298416c86130215022629c853d0d061cd4059851101260222059c0b30d06047439a87192a7e1bdc299833b000216a405b8d1d02320b8c02383f50462036a05bcfe31faa3f5c7ee832b0d2203a2059c0b70e6a0474341872f02a202ccaed853d033e520c4c3953f067616a468e8633075a180c173963e816f1cd408e86830e5e054405995db0a7a024c0cf40b38a7a09340a887a70da61a0c4c3811d0e6a1ca438c8511093e000405980b7060a0d340e58415162d0d368a692b9228502de05b83b70efe295219dc34112fa02dc52a424d8d06047439a853d033e000c0498518833f022424f41518cfa067c049819f02a230120cfc72f0e520f9c2d28673094a0cec1f9411d8e5e1ca421f819f023a1694126411d8d0610fc252953f0e6a065430984e3130e047432d865f0b7a16a44be8486823b0fd4252843f09c6000c0cf851913f614cc27e80192c82121408e419f887e067c0a8c5390e521cd40ca83f302a219d44c3433b801218c20cfc735032a4fb4340862b09c6055e04981570e6a065416c898702a20fd436186b10efa1ca42328003197e564c2818b59033e14f40508a61000204f46d8834106760a1416e834d1d92208440e89cd113620d40e5855509b24bec5be41578e6a065416c898702a20fd4361877d0e5211941698093000614f405086c70d1a184c6cb953d1b2e3e4c336960b16562c9c53681571665))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c3788c5480f3168408e404b845a10ac2574031800621ecb0f9238803b00ec649400995361c8a001c101006201e4025801d00060da429e80a9021e4aac4d680b3120e1e9c00481fa821f0eec16589be8203040403c801d00060804000853d168e05445404101813e00c2054c03100f20074001853d0b964aac3148a8c80632df40018a750062007459f403180f20b6406c877700622d4497b80938a7a0282018c2d901b2089403c80310d8a0b4c595864325d617441c493ec80630d0c16c80d9044a007400181011cb22e0415a8b73099e0b4c1128b772902224c433926f056a259c4b58b2b01d64b6401885e280f3024c00e8003021e01e45378a8707960f3a03cc01d0126043c054807906ee14ec5a1410f80f20074001810e8153024c03c801d000602a4087cb75167e2df453a8b8309aa09340e940a9803a000c04980a9019b2d1c1bb8a80815300743954093821e135400e80cd0172024c00182d901b20284ac980a927961de40e88a8081532df40548b82821f007406680b900f216b2066c0790a762ff205fc0b9035e3092049c01d1b6101e600e800300f2053416c80d9168e2d34ade864305a62c9203cc07901260b6406c86230c3e0c62054c24d2a21024e03c8489003a000c049953f03a602a418f83cf06ee2df41268b828153012c08f840b023612ec25a4093803a01e400185111cb101e6100804b023e01e48b6811b1fc212acac990290d4a1444304407d854216fa03cc2d901b2187c814406f862216ba025c4a5041206e200ec09300f20a54025806f0006298416c80d900fa00745c08b730bb20b4c2508b2a80fb0b6406c80030f2213da00ec2d901b2024c03c82950096047c00192d1112649bc28c801d00fa238416994bb034e096415d407d8096000c04982d901b201bc53084f680f3024c03c804b00de000c53082d901b2238427b407980f216f403e890b05a6012c037800314c20b6406c80a109ee24bc3c8849f0bb20b1a03ec9070c89012e0378305087e033426a804b0ba217b408d82d3051e09fc14383bd00fa047c08083af12561304ab984a880fb000c16c80d9093e0282025c04b05a601f4037809304b2133c00182d901b202843c881a706ce103c05f407d809609ec122404b823e043c169811b019a531c14182530126012c136813a80970a0c0498247047e1354066807900de000c66085330226362c14a804b090e3232025c11b09aa133c0668003015201f49508ce30095044e066807901263304037811b099e04ec19a845d015210f495040a989aa133c00187912556139a049c09300f101f65b3847e80f301bc03e8ddf00f2000c5308b7d05a6060a03ec06f00f202a403e800314c2044c534864305a62ce2089c0a1079a08c203ec00314c20cea03cc0a900f201bc001811317062a1c0059029255601f45dd411380de028408982d900f22434169800314c2187c9cc889f107e386c5958b750c86132c9948b7717020fac2848b78822701e403780a10226373498b8b72822701bc050807909aa044c30f85fe8227135426e806f00f2000c5c18b9d00164f14955809f00fb0e341dd82f703da417203cc2d927a213545c580a905b24f4426584d500de0b4c0018a61023e01e41c08f4b1bbe028459a83c3174201f441e85d110de2694b1d83e124da2e9a03cc0a905b24f44265806f1bbe0b4c0018a61020208840508b3507862df45408b5b176a2e8403e8839107a055430d85d90f9221bc490807909724c62054c2d901b101be10082d90a7a09d4037853d015214ec26e40a98a7601bc0ca8113023614f4117811f015207941a093bf1d4e06b413984b3260a553c1ec86548443000c6cb419580de0eec29e822080df14f416c822b08ee2434112855b113e20fc16984f300de0eec1fe819517b2582c6484195844a156c44f883f07fa225446082d907e62932037c4f305b20b4c23b822b044a000c122853d121a156c44a88c10226046c117811f032a14d429d81e503563a9c1fd81ad068209cc129825500de277432a8335260a30fc37e872689e7046c11793be88ef0b4c1158b7d0006091429e822303060eec20f81950f22064c6cb418385b203640c18b34883f37645da43f3844a29a43a086410c864a3c3708bd08457000c16c80d914ea2a04169822b2c1629b21e7c0031fc90c8e4448526848b046c169813b85b203640018bf7197e04ec06684cf09aa2ff47ed845d048a2df45d08905083d0916112809f0ab2482c5bb413b85b203640018cbf17ee190c09d811f2b2613ec20e8245044a582c04f855909ee224c0498867205203ac30f84cb17f9091616c80d90c86000c65f8b7d083e088c2798bff107a024c9e8886f09960f3a09dc5d10ca204ec5be42218a7602a2090cf6f1eca11dc78840a985b20882049c24507e616f42198093048a16f42198b110efa021419183d50242044c35f85e1000614f419e823f04aa3a1caed82d30b020eec530811f0c22117424c80a90a2214cc27d8d9725561554449888916c64c345bd43f38ea617ca122c6f30b7a0fcc1438007048a0cf2276cf7325723dfa004c0090bc910f616c8c89000610f443388930aa61e4221ec00306ce4d44a6242c797024a849554271834e17e41b341c78ef232245c041bd852606f427641b985b2024c31a417f876652d2098c07b02fd049609886d4812f) (ReplayFast.packedGroup 6 0xda4ac941d38d0e1ed46da83bb03a60d04ad841d387761d320ccc53901ed065628889b6830f19940b4416b84e6059c4a441698c2a0b8a0a3c793213d02560a38095229208248c28045030e429a0a3cfe9028e083c8ba83d902d205ac8c34147a2ea02548a48283214e02548a48209230a0ecc10794af230d04262cd884d10c622ec31f843f0061025604a8045841e461c0229182812b02540849175041e122424883b31fd202b42c490a70302460c0a38f7a821346142528108812b45d404a820e82131a0c8ba820f0006035c21f86350e3203248c386d3064a4ae207bc00309c502564d790a6808b03dc7bd9175012a0a248a4804509120662022c10901ee3dec8ba921b109222fc42187f5008a04ac00183250fb2335c0b9837504ee437c99d87ab22f504262cf917481ef45d404a80f7021206548ba8199892212348c2917f0d0616a492f40f782fa03da0cad175025612240ca80f6821304ac8ba81090f8506560be87d8830f1c748ba416b812a15b485340959fd205ac04a4169887e05a44d2416b85ae0d741d99184812b000c7f4820f007e011c90d8843109a47bc3e282d706ba46143da917f0bea042404a8471095a3b34069c003270102560068095246e034a084c32501ef0a0c8a440eb80e2010c08880eb01ee041e16c82d50c0e028409d81072bf62dd4ad38b9a820f0b640848a3917022cdc3bd80e3020d042616c86630ee6156c44c816d02120a7c44795a6827728d449e8b7d166a15dc5d940eb81ee044420e804305b201c4264813b0c0e0b6416a80eb02d62df40adc775176503ae16c866301d63f9c14f95a7147103ae3d8816d10ce20ec92c80ea8277132495985c92bba044416c80710852080449e4111832a060a07bc27d0849010e0e98091030e132402181d3010e0b641d8808b12ae0244343822d01ee1a0c0c188af0c9e058c38884f1097e056a021c53b03a6021c1d8808b12ae03dc34181110086084c1dd83dd0b5a14dc7ed942b08b50446088804383a6024416c804282231a0c0e980912a7e021c1d8808b12ae08b495e83bb0b5a3f6c25f845a81ef044413e83b101ee04ec0488199127a058c0b3808b0d3a03ec0c34199822209f407b813b01222ecc5be877505b228d4341807102d606640c484c901be038c0218b970a862cd47ed83971ea104ee5d98b7d0eea0b64038813f0f2213340b540f783a60b64088813b0cc60a7c13e83b1013e223c0b181670d3a016422b80f7030d04ee088845703f604ec16c807104030b540a8c22902a217ec6f5837311323ae4595413b822204fc13e868300e24c2c212813b04020b34955877b077635cc12e837b1ea20fd2100c22917021dcc1008dea83f7044409f818903f508066b9889916ee05b47a8810d01c62caa0fdc22900e218246f5889902da043406f869c83db08a49b792168223144408841d388ae04fa088c515027d02be0c4818d02220e8c057807e83a3142c7754195827e13242879232827f01c416c82d5032a06e40ca82d903a60a1409f839304fa1464a5d83bb05aa01c46d68503067a054416e81d083a70b6413e8195050a04fc0e2851929760eec16a807106160b746d6850302a207462db8cbe838b0c1472c413f850a25f409f41b981ce1e440d3860d0826054209fc28500e206541a082d516960e4c16c813f0b96109c50b41958d0e19e40ca8781136a11920cac2d905aa1a1c0598509038a14e4038879b128610d45ac876f032a53c40b541959b2e0dc42fd41838d0e02ca0adc17f0ec22a62059c51501660b6414282d511ae01c43c082d90c6254fc1d88683030616ac37a89b506820cf44a986c50d7e1a540ad861108f61e320c1c78105b218c407386f50d8a1f844d6830b141e18e408680e3164902ce3c0802905b21a0c14282e704fa235c96086310da6198c0a99555098212a47ed85b50a5602cc23283050fc20c2a0a9c2d50cc601c40a9416f81062c642fc416b96fa28d44628ba082a32e0451c8bb3059a2cda07ac2c1286102a606193688037000c00d811d05b5006e0548291056203d41b48e6501520c9c00d8235023f09940b19363147e0d7c3ad82ad2769006e732826506d202a41698a89023a006c27c940d08cd02a67328265056203d41b480a9023e0a4c12a85eb0469047e1b48e6504ca059c15880f50d46054416982b10d46047c96040a99cca0994152865906d2059c15880f50d4605bc1498253020225240a6869f054605ac25882dd04ba08d4632841f0f2e02a20b7ce6504ca0a941b48167056203d4351815180b208d20a6c949066605aa07ac6a3165a399c07a892e82770f4c75140f59cca09941b4816702c60d7c07a8c992b29047e1b48e6504ca059c08e93630eb60b4c544808b09a2016407c811881eb4a5434e80f500b1047608e82d5165904765b9811d1cca24bc1b48e671b6a089c26b811f00e222340b688990ab62e2a08fc163252a4a6c6e694e31931047616c8a2a823716cc2da90e08227114c217800e821f0ccca04410184a615a2059c597049d01ce00180730166115484940738166424c33e816f020202cc84982090a721154039853f25320ce4183830d1f6d0406059867d212502ce25280b301af000c23a40b38166082484580d70dba14445cd40b3891202cc2978fb68167000c2448683041218d40398339060e14f41d040a98752)) (q (ReplayFast.packedGroup 6 0x8e47b2859b08060a4c0908eff06ba3da424585f50836210c3f38f710d223daa090cf651eda3d0c7888121052a184c49585b50472166c68588f71086211442787f523de47840ec8f67003249440a086052822396c35a86410cce4d34479880f013617d423982190dfe084a0eccf651e2223dc007884323de3c440ec84ad097621ec7b441219ee2096c7a68f651e22026401d859b0c2624ac47b8787024213644218847033647a41e38e1501c61f5a12dc61312563d94a578f3304e63d0c7888f4d013217dc7b2803b0b36100c309892b04b60a4c15e8e150e2a0acc1c882fd01e2486c20880410242210c38c81bf04be0f8c1998f5685fb3d347b28f11013200ec2cd8613125623dc090884703360f1c3eb84d8857b166c9fe880684b70a1c38e8f32832f038c0cd81970579090e06f9282839b1ad49b881f30dbd06660038199039a1bac21f80c908d2194c29c953e839b145429e8a610486024c0e68539087e03241dd8a7901ee1a1c3d381d504b5066621f8198848714e4121843f01ed090e0de80c902e610fc29e830507b61c2c03d87b5048619e42194243827e0daa0e6c51514e906f600380c9077637045a340078a2206641c6800701920f5429e877d04860b5434387b50a7214542998183046606f2064c511019208241c4838d039a0da40cc87b50a5236c2064c0c907550136037804c8037006c73342fb93224292075c09101d502a610d80a8838f198c0e3426f86fa09ba037c03f00dd0b96341846c85c31a0c700407380e64252044c20901110a66222844c83b700d41c1404f806e013a0d6c2fd23bd06ae1068344831f05f44d5418b86ee376a0a1c07b07dd03ee2ce923b08de1f32022c68703a6047429d953f008a078c13a81730286130c50580271482275c1418049234e03ec19681230d31050e02281db031d011628a838b0a76062c1db80452a7e130c2bf4045845a278c0d581ad00b2050c4f18cdf023a08b495e81ab06d206fc0b98687070e0bec0224143845a07fc753858305320c9c1db953f06d206fc0b984bb023a01160a1852905ca0b8402284470081050e13a814f1a6a118c54c817f088e15e409481430f6a3efa1dbd53f0ca6198c3438221076e0f9c626922d06d209d4175864908910ede343822d13c606ac0d68059134a14f405f41198d1211f2077c0ef02310ec6146813e86c73f5c7ec8fdf1e223f1c2ca8296828f051c8aa42758d06032413a40d7894a035a064c53901ae144406b868301910aa6a408897103e0aa2062c0c500010ca616a9438840f0d8c1038328828b26e48f58aa08007000c0a2417b800605ea09cc003027104ee001813a82030ec408041b9800606e21d7c00309090ea60018478874b000c1f8405987620162003c3b1000d064e1d881928233000c08c40c78762031a15fc003057d032600180c8802f0ec400b409d8006027207fc00301fd02d600180b485170ec414541c9800607221d1c0030c0d0b2600182c880ab000c02a42178762085a1d0c3b10f2d049e1d88126859f000c1674397800612021adc00306b50e4e00185ee8163000c058437780060eda1afc0030e95099e0018266869b000c1eb42f180060bc219dc0031581039e00180e68673000c2a641f5800607d219ac3b11e310c7e1d8856481f70ec407d43198006286a188c0030ead0c36001860c85cf0ec41dc42e38006260216dc003111d0b660018dce85af000c72042d38762358a165c3b10d9105961d88164855f000c15741b5876206d2163c00328f50aee00189da84170ec410542b5876224e2151c00305b508ce0018232853f000c51d42898006288a13bc003146909b60018a0c849f000c514424d800628e2125c003144d09161d8858c847f000c5104235800628ba118c003145508be0018a30844b000c26f4201800628b20fdc0b9008101e61968078830f426c196915882a3000c038888f02a224f20a2c57b08760d34262404180823dca084c8f71086124401d8595080608ec63584110ba6061a020c04102120a0c79a404184020c140a28f13041e3d8c02080950b2a3dfc36e82251efa23dc42488bf03f508960018683094a395c38c84ed087e1bda100c1451e26083c7b1800304023df42528e571efe14f4192830c84030514789820f008202542ca88f7109222fc7b18041012a3dfc36e832503f5076622581a180061382084c911028a010404a82010fe63c4c01d81a11efa12442af8109087e08944d241a18082025400182090ace3d8c21f844b1efe042c7ba4145845e3cd40a2820f065a3dfa0a2c1a1028a076407b41a1845e3cd42448e171ee505163318041045e07640a28f7d012a3cd42cb82210342092c3f688b91ee618641ec8f7683b310fc7b9822f1e6a083c2b68f7e828b07640018683171e0512117c22f04620d747bb848b1ee508c62538041012a0a0c7b181d91efe1b745cd408f8ada10fc047422f85ae3df20ecc029000614440ec404188aa0102115c687011d01063438041051e3d8a020c28706d23cd47b985a3008225f467087f1109603dc2449230844b0e5c7bb4221823a0362109c40324ba18fa0d0c1a11ee908062cb85211d1a3c4a0fdccd71ef1044608883a483a70a34021413981ce04e20d2c13d197d04e63048e41197e17bc0d281392901058e0b18043252904765c58b7303a6047404f41d383a6) (q (ReplayFast.packedGroup 6 0x518c74684d313721fa409f91e923de03acb188df9289a46ac2108423242e13ac19187b080d3004400280630992134c09f82d50749018e1238011001e1a0c3438053000a122403484c909a627b2016c02d00c60f9c1f2830500a6001424486870d06385c8cf4063805a0f9c00886830d0e014c8b4803b012a018c88c82f70722228c8f487e92c4a467a031c0110d061a1c0299169012a0c6c01683e7048e001424480b905ee045419b82ef233e003c16a943913ae55fa016c3e70d0e1a0c0298ef9002245a401d80050912010c06780d1001e0b547cd83a104b200b407381e3012a01b488c941b035e077c031406d863600cc05282490fd247a48f788a311ce11c41c8839501da4b64539881102ee07e2029c03b000a122433185f500a648a2031c0d1019e22442bd8241099203fa029c663000a1224008803b0b3a014c91c88bb0fe63564190868720ad014e2fa859d2472587445d87f31ab200f201dc68700761a0c031919e8077001424486870cc600ec24e8053032217dc45d95ff0fe635647f74053a05e001424486870f26442a01dc687048e00142538ff50076465a016c5f10bfa5342008c011094e0012008c00509121a1c341866300da00b48cf8fef232e17d4aff8010805b01b401682830077001424486870d06198c029803b0e3a3cc485f402d800a1224141802c80f30a0c861406d89320012031c911000900b614682d5005900463da90b2800b00440518004805b1a1c34186631ff23c6c7e0961d0bee17d420a8fce80231a1c3318221005a018c0368ddb00f20ecc08b83110022290208bc06d1bb61a1c01680790766018c3318221000a54fc25d810725560c64520410781420da41dd83c9133204e41c680cb819202e203cc06d000a0da45ba80a100f229e41c585ad07922d0a03ccb7505aa198c065822080db0014022828300c600b4331822106d21a1c03683b30022469c505839302723e6401386d300f101b6002804514f20a0c031866304420da4343806d00f60d6a036cf871e7a1c3470b4063851a0012016c005051a00b43438683233e1a1c34180050506014e3c990c2805b1a1c3418663044200b400889d6805b1a0c34386630442275c3418687000a05fc0148eef0986376c0f580450aa1001634386830cc6018c00781070442014c00291691f363fe41f3919f13ae00d403685cd0876526427e81ab237215fc2a091bb20d6146c0be8325076900160298663020e0884031800f005a1a1c1d9945b000a2902029c68700c61a0c029802d020e198c11080bb02fe0f644eb40538d0e00b403181070cc6088408b800f07661244a2d8f87231e00bc02984052336415c013817d064a04ac1da81490a361eec6c585632215045e05d86832aa9044e53d85f914d9041e0898513020d044e266802d02260012083c063001e133401686870d0655540bf845d01ce14441b3879111c2155413288932abe069a031c4570086376c01686870d0605fca9f84bf027e060c021807104fa041c953845b016204d40939446805b054c007802d0f6a0b545ba8b2f00c6080421f82590d0e1a0c33195dd1726275c8d385f90c9617d4b0e849280c72dd416a802d00c6043653c80cb965e2e5c7cb820080c70b543da802d00c6022632986870d06198c4eb8019234e081c505874f06421314585860f04c1018e016843f03a2003a016c7b5005a1a1c03480631f8226e47f740698d0e1a0c8cf89b92185018e5ba82d5023a00b426686870cc6018c85995ff165e2e4c10083af0bea05ba031d1bf0d061a1ca2a86630abe105c79e8847185a22e4843860f0c3242fa016cddb005232345fe81632bf50016331806304421ed46ed8043037e1a1c3419455234e275c00c83b3036e00b48e28a0b0fe20c84342806902fa0012034d4ed1f31018e3da86871bb6010c14982d50d0610fc03483b300c63e6a034c689099a0b8c4c587b507ce095c9009269023230042c1806906b2062c19b83490129018ea2a83b3025e46ac8b480531ca20f4201ec03d0522023a01ec08f007a3f5c76689bd019e045a01ec0cb011e076404491c922ae45442fa803d21362d3c8aa827d1d1a018caff880121a61fa410d85b50fea47bc43d888b242e04349918e5a819700f404781d9019643ec04491570bee06047eb909b169e4554227914f0b660436202803904fa3a3486987e900b605e48f487f50ac6098c3458aab02460d0c6af40cb83b2426c04781811fae00e45a791550cee183c86982b10b6a3ad402d810c807b023c0ec80cb00790436227914e819706047eb911d0112455c8aa80cb0fd23ec41099153102a102434d81251da60e4494590fa8197022410c9156807b023c0ec909b169e45440658fd709ea43ec08691c5007a0002086cfd70fd23b34047804323d2239c15882a281970764044915722a217d4203911d21362d3c8aa82371cbe00e48e4809b04321fa43f887ed23de1eb445c887b0242032c6b492390c4e039437d821b021a199c332888b0f6208542d986970fcd0866ace909a842716d413e90d28113129404441d9850a023a0a0c32d000104862478436811f023c13a8f6e8113022472b408f811e05041438120828309cc047cf331eca023c38e8f10811f00040478f331eca3dc4a57856d091610fc7b4945b04560062047cf331ee2003c7b2808f000104867a18f6d0b6a) (ReplayFast.packedGroup 6 0x1fa201bc00527de036200ec63f108e22e442687af108647a42488599003a507ca109471020a4b2a017c611048900b603781748053070c1b690c6804f111c04a40198776032a007c3a10b09002e2fb9426800b009c16a866300320884269800b16ee2cac1278b7d16ea08a400790510622001444c92150a7a2e0a007c24f04521ec40b68867113226ec90a85331705002e33180190442144c331801904420ebc269802705aa00a4050800b174209dc59a8b97000a20ec007853d0f22365c0668bb503261c0c5b5400f875e0ffc5e583f70ede2ecc1dd80c91769001633187b5000a1a0c0b6886d26d2485c9a89319091e12343e390b4801700b401382d5005e203c005823f046a4b6412c9635001d002e017816d004e0b540059050805f1dec1d793a480171dec1d7802d004e0b5400580c1013e0da40078259005e123c246855b112649bc01b81a725b20d9a01bc66300321ed400286830da6157445987f31c3242d2017c02d06d2003c12c802705aa1a24343827102260dc48ff8df70cd1002e014802d0cc6006411084d3004e0b540028b93165e29e4325800b0aba22c43d6802f03da124c1b48259001d00be01791ff1b764d42014c663003208841d784d3004e0b540148039007600dc0b6905101861444646403b837e2e844bf8b3513062e5c02a8a810c9602a403b87b124de219c96c934d26a24c644b685fd014a065c16f4039837e0ebc01382d51fce05b444c883b1c36155c16a80271fce1ec49378663003208842698ddb005a1ed400286870d062e8459a8b9700aa020c96c89631e3a118445b95f8806f22642ab402d8cc6006422b8220805309dc13692ab267e002c1dd829f0192093200cc02705aa001421f801900e20a340e9827d07620e8c0508029005a3f9c3d8816d10ce226428a821d17422cd409d963b29762e9a016c23f046a09dc3bd83eb045e52ec287824d05b6569a00cc02705aa00b400c823f046a00dc007825925b2204444d92d104ed00de1b482d7003300b416a803700320da45fa4019804e10fc343800f2bba006401382d5006e2cc4072802d007229b419f816d11324b4459a40398a2a0b5401b802d166e069c1b98379164e2c940b180a1166a4aac99f83bf16720b945944037805a009c01b8039059a2e8201cc037005a00e41b4803a8073009c01b8039174a01ec53d8005088a00b4113800f04b2010c5ab8045173e143c5d0815f013d01165d2876f06721aec35e815d1106221c4078823107e0ae41a883fd1c360a5416e83bb0a020dea021c16301424cfc5d04039806e009c03d8a7b067200b421f819900722e8c01d836902be0de40078b4504b22e849f192ab11260eec0dd926f030a0dfa01dc027013e2e8201bc02d044e001401d8445263221c44338813107e224c96c92d104b2003c1b4891d07ee1dbc01b403b8c96009c19c802d044e0b547f3849302da096441d800f06d24964b1e83f7006f00b4083853d176900b601382d5000a00a65bb8b2b049e2df4114802d1fce05b444c8028805b093c11484452632219c4498029a42a2e0c6f581991701009e16a84cd023a009c014802d17062cac1278b7d0332038c5c087310a7a0c42016c027006e2ed4016809280730f9c16a8689008a08b40b18961001e05843968c00806f00dc0168027014214f414f403791b200b405081d30ef6009c26682d50a7a2ce4071809f06d20b3405a93ab01762582016c029004e0b543da81bf055e00b43bd92ab013e156c1dd8629077e0da444c816d006e030c7298341164900de14f828905ca092a016c277004e2ed4266811d0332056c0df802d07760b84ab5402d899206fc02a82af244100a62648b9709922dd40138b9d2c6a00dc16a84cd09920474016802916ea1ed433c800f01123bac19486cf085a0be201bc2d5099a132408e802d00521ed40228163001e50e4044402d821a2dd2013c4cd023a132416a802716ea043401384c916ea133401b8045005900de013802909922dd4266811d05aa1ed400780890652058c016c0a1267e2e5a014c4c902a5009e38c84cd023a132434382d50cf200a4013828d03a609f405980eb1bb600b4acd8189031a05441b28753006e12fc0588e9f00b100de2ba84c4804f00dc0078029099a04742648687004e376c01c4027805200dc00782d502c650e40134039805a0744520403780521c64266811d09921a1c022838b1bb600b405c83e51335009e0148173099a047434387b5000a1a0c8d389d7004e0bac5058ed5100a2904248836e8053133408e86870d060ec401b83bb05d600dc16a84cd07621c6408e86870d121a0c25d80390052118c1c983692bb6044201cc1390a3206e41868e5911c201ec9368a72806f133408e82d501ce00dc595824f16fa2ac453a40378ede4aac1fe8277166a2a0441e80e30f6e0cfa016c0a100aa4cfc188401187ca07ea002c00509a6001426480370cc6088401680110d0e00e400795dd007500e601680050d0e0a142538fc0806f00b402986870022003c142907b027e03ac85c805b0b76101402180a11bce0b5401c800509121a0c33183a5201a421c01b81cb28aa0202029d5dd04fa198c110802d0d0e00ee3da91a6807300b434386830f6a430a016c063002200b4034804301420abc038803b0d06014c34391190bfa3fe404d8039046e0014244957b233e)))) (q (q (ReplayFast.packedGroup 6 0x307453540a596ea248453c40398fd21fd40528d56804f009c009800d048e0c2a013c27b051e009c104957b002600340658007048e081c18788e31b4e03542748a030d520c5c24490130406105a013c01304120a3c00680cb000e091c1e280d509d2280c18b855f1f4900360068027048e0a3c03d4029874602ba013c00d0052009c009403186d200f2014c053001a00a41c58381071a0ac40bd80a3038e091c1828369197e182428180170a462df441c82f0804f009ca3280d0804f001c123812d02e2009c0204029801a091c03d400d9daa00a421f9465001900a608b800d801a0a3c006832f002602c41238007040e00a413d8039065a00c48744039865e004c13d80b1005240641238007040e00c602880a5053900a60038f27065a3e2a006c02905d20032014c275001a115412383bd000e081c06b8251001a10fc01480c5089600c412383bd04a21fac8f087f10f421fa4427915722b23f5c8a79555091e101401c80a72b21031606280d7848e070c0a095ac818b00341238007040e00a41de91c50fd647843f788bf0fd210fc11b844b0062455c8ac8fd7229e051c07d8331080a1f2c2d986a1121100c63f788bf0fe21e84062905701c2463a014c43f000e023c7c58f870216112c7c0400d848e00340e180d7000200a41968115030d003613a803b0912091c0038207077a09443f8884b0d5612241238007040e0ef412887ed11721fa48f78499008a12b412383bd000e044c08c800d1fae00c48a84113800e468c8ab90591f1205f4402919c818b0a0406a80c506610036089818f001a04ac676919482333c540188f8281970cb418a403d81ce02ba003c28d007a01c406580070386004a01ec28d048e01ec76a828d0079045e0668792807b001c06b801300e2091c0e18029000200f419681158e3a3f8a068c2470e75001e1468006815f13dc051400788ae00ec13e8007048e0d0406c80450732079c0368425015d001e00380e7014613dc06888e0800f001c13e82470682011429d887f0731044e7d5803120a502d68cf80b51fdd01ae2f6828704fe0a441a584e500d60fe2061d0b50186430a088c8af0c11043605182d7197e564c814815902862df2063c5e90bce1b9c00981a30416031c1ee897c81bb028c0738e5909ed02de04088e0807f1dac30f803e816b49fc88540098a220022059d52b14e9002622b8009089602d404780a101ce014c65f82b10166037418282d70c12028c28380b71226005c5a840b796b20b5c30480a30e322d6c5d38b7d00b609bc0f881ad1072525c1a7406180c202da06ec0a3038e0284009813d0a0e2d6474980b7a7ce2df2059c0b3002604f400040b591c23964059c27300a633047a8810c80131c14029826905820ac4044808108ae115476680a104ea10fc05980090a2205ec4708c8d000212a405b813d040902ce13a8489016623844da93ed09321afc06e40b384ea515438c86cd016632fc47480b51389013619790c5201a0134849410d8a72010a083c08f22aa435c14b915a820b0b2c2e740ab82ce05341528334808f011c055800e81ff136c192820e812f0a9c04b40f787aa004a077c3d30025038e14280870116116c0da94dd01c500a601490a1028245b2076c539007503ae199801280cb01940f440e3866e0c1c00940dd8c2216ac12240d9867a0c2c00940978422004a004c00914f10196032809681a714e46ed40bf8cbe03f4228407b92fa01de1a0801280130024051403f92ca233447892f880132a04029826d007e08a403b8a870c3e0024ade8a670e8218ec320928f14f603f42e88489150e29d4539809f07960da436e8013150a26d4ae185351b1601ea03bc53d007f00fc03b861f150e14cc53f403f814209b4967889510ca1f4c05b8ee1091200ec21f8777033a073c65583bb00ee187c4918a87123e29b40648a85017e117401f8494817f122413680b70076010c11491f5083a10c40e68a7c807f185c30e819d259e224c444889711be1ddc245803f0832087c29288430dfe4b0c3f388410656174c251407784da02dc967889510ca125c22e826d016e3b84244803b00862c8c5364017a4ca1adc1f692cf112a230444b88df103e1f24449877706ea384ca7c92bb068e533c349812900ee175c6ab87fd0ff61a1445f881702961ab417682ff2c05004e59f8b4701a629bc0518289151a0294592809f299a1b141b4936503fa004c72780190a7a309405f83bb0eee079405d80170a6a0ea48ea9263168a2c8c5a040d385122d1c13a8e4f013e02941dd8b2501a6006405c88af04ba4d8a069c369045a145422c853b039222ba068c45704fa146414694ba819b122401d40cb88ae023a061c0db20f90306838908701b6420a05ad09b096e455a059c84d108e1fcc45c80b328e245a429090a08167198487f40b181ba415a04cc8ed00a500be02980ab019e02641f083e505ce0e9c17a81a3005d02a686c9157052e4572053c691053102961588052800b14ec01d4003800a000a051c00501b1026e00280ee813300140534093800a0afa044c0050591020e002835281030014167407b800a0d7a037c00504cd01b6002834c80d3001419d4063800a04ca02dc0050a3d016600282ba80ab00140694053800a0a8a022c0050341010e00282248077001407b400b8132002a01cc2370b66164429087c728ea) (ReplayFast.packedGroup 6 0x2c27f851301ce3964008807d0d62182416b90290d4a01d40d48b7c80230c1472c8f3b0c120b5c81486a522da456488184ef002e010a007c001060a002c02983dd052606cc1c88511000e014c13283e901460ac4182800b27ea427c85090810b22199411d85f72052044414d909b0882174c40484030fc9000628880130022014c00582730666095405582530776000405d800f11c205ec28381f5002f028c0e384c70c1200e40728b7725562e82007c0130022094c00082c7001609cc0298255001e011c0568f3b005e010a000c0130022002c1398053029e0ccc12a80ab07d20ac41dd851301ce23840bd800102ae32fc304844b002e0f4c0194017814640a41dd83e101420e4401f8137011e028c08383630152329c3328103038218542208017056e260c40d40118a22002c1498013087e00641e9805301020fa404480f504d213fc06c8065045a077405b91bf0021006600582930026014c04083e100de06cc27f80191bb616ac06c83ad05ea1274145401980a613fc005829304d206cc0448081237e0fa41f08013087e03641d6801105ea021423588e08023001c84f90a12102428c7dc8001213604240fb400b851a0044005800480230a0c0038029003a00b4182801100320bea008c00700520074064800b005a0c14008401d803a002c0184029801603b4027401195fe42940209455006a004200ec00b06d21454014401184f60142005c28d002200b418285130a0e2fb4288828304f6002ca2a8207003a067c0678053056a112c05181c7017610fc1828369017e0b5c65f86090072037c0f980e503ae01845cf8ba100a20cac4c6403985ae126c1cb8b7c803b00b4182827b05062fb41a1820728aa10fc2258007008600e4256801d05563cbc83b948f1a79002e008853b001500e60038f3920f242e406d90ac8017001c01685130a220a0c008844b191a002c01c8fbf03fe14d46c580488017001c01683050a26144413d828317da0d0c008805f28aa06fc0218c8d06023efc25f853503c2362c1aa80c1001613bc49340498a7a01a43aa840c806f028c93b809f006d0076003907b055642e2008c27b003a0a0c0168305040e515421f804901a60042028c007012a015c8524049860a120c1f2401d8506014416e844b005a0c14024827b087e144c5f6823306aa0d5c00e85c3063e01561618052803b0da400e81a50141014602885290059007600391bf1e3e3ffc807900d1f424024800801d06110146003844b005a0c14141945500a250ec8df827b087e2fb41a1835700be495c38c85390016010c23484bd1f7e0512028c283005a0c14024851300a20f944fc805307b60b0c16282a104661c2c03f82b5087101468df843f000e0c1449384e9078a191c028863f0e32210c1ef91e91c9901460038051124d004600380b90022025402a90a480bf001c0618f3e80af010402ad07504061062028c4e9078a191c2489558809f495c016c28d005a004c1c6838b07020a0c1b4804d81ce028c0e386090a0632fc154852326ea2df2016c013071a0da41c5803d00260e34016805304f6004c1e9844b00673d4402a402d805a2664018402d9d9a001c2258283237e5154016843f1332298413d8369006601e47e190a91e7e403c83e8eb3218e42ec87690b51cfe10040fb9493020609e2019c007237e5154530803300a6028415887c1009e01340288f0d1f8a355c34780f280a3001c3fb84911e3e0a5c805404f800e3ef485287f72011013600384030026084416e8041041e41d401c8fbb2b0208e402781da8067001c7e0900d218a025407890b2805b3b5400380130506266421f832f06d209ec1c0802d237e4e0c1dd844b00a6028c1f480a102f632fc30481570562071c0aa8061026e0144201804d083219942e9884300ae00cc29c809c80af001c05183e120520e4430a844102d2206c11c907280a3001c79b9077215a42cc7de811b2b02101405e402d800e01e47e18f3f1bda00b2026c0070506013479e400b800e46fc79b9077201242b48598fbd216e42c408d90832b0208e4202800a805b403c8638073005a42d201cc007214a42a42488fba80670f5403640278366014a006c0a30bb22e049558062800f001c123800d01b1001e0138305000e561c02b8027060a385c003c209000e01447c48033004e0c14123828f04f651548cf90e700720942028c02700a2003410840519daa009c00680510421015e21f80cc80a3001c147805700a23e1c38e8f1a80a30a3c0138305014a014470b8489092200ec7fd843f0ad90146013828f014a09ec1828247000e081cab087e9102a1674104800d1fde439402f913100a20e440948c39232e014c94582b10169029682b871d1f5d015e058827b004e0c141238007040e55843f591e10fde22fc2ce8209001a02942c78463019a0f6421f80570c3e51944d48f8a814b009c05880a704f60c141238007040e55843f8884b0fd220541c5899d0776091c0038207001a3d6c7c58f450d26176c2da80a51b3a12647c140b1814e09ec01383bb060a091c00382072ac21fc442587e90fea0e2c1c6836900a60ac46ab80b1088e29ac2b683848163205400690e9219a176c65f860924ca162c5be40a784f6009c1828247000e081cab087f110961fa43fa838b071a08241b480530562029c7938f0b0272157a053cd572032)) (q (ReplayFast.packedGroup 5 0x66050805d1ca9005600980ab0001004e288801304e60a14000801f0032005200fc08f05ae15c4ac940198bca0a1436287a706c2014c086810f00560c7407f4013802609d400c4013800202ac13a80130033003c03d4015816600cc13540138002008c03d80d90bca011401d80170a720434044807300be02ca000c00100170824001c28f0015000600f8003002a0094009801904ea0a1c0008cbf0c12039c04b850305ba02a47098b7d103a20d402d401988960062009c015002609fc382401384ea009400f80150006000414980810025009600f80b7002a000c470844b00321c1200fc5110029006600c82730082010c014803900fa0a1c00f80a700ae0414012402d80ea3d041fc8067005e4bba00ac0150043014401e4015804206f400a905d1b2e142400a80a301ce156444b8881005a00d601a841d010900b699f802c806b2d4435d8b78803b01940224015803a0a1c0de80b1003209cc05186c52c5e139404e802f1b8a01a416e80eb03fa005414a839b05ee028422f839d25562d8a00ec01d004306f4086401d803a09fc0108f9305b20664022803b073214ec052402184fe01acb17802f00da011200ec00300420a4c0ca803e8007115c13e8071014600745b9823114ee088c001801b100620e43e49307171252ec1898b52804306f40108f93021900865c58b7317224cfc0508093004236d200ec291050a00d400e800300a3238403a8518806b000c05185d9049a2e0404181c700c604c48ea92ab039600b600280a0800706f40868291037a02c405191e31baa09f4142807100ee03641dd802d01de000c18182d91b2e160c3bb8d7325560ab40328b76800702c436284e5006a3714029820d055a000c022402d81460294028802d05b2090c6cb40b585263bac01f409b80ce001e2218006809b1d6c04d4013809a004a029c1b100a502c6a828012815b014c18280c681570c1406e40a98552004a053c16b002502961e08012813f014c08f8012813b040400940938326004a046c1ef00a5005600a805281130c14a0440858126014a03ec1a300a50096012805280cf019c0294079860a27e203aca8900a501ce9da805280d32fcc02940659e76014a030c6c100a5017e18281d480af0a94029405199f2004a003c0072139013e0b28052809302340094047860a50ea021c0f900a501060b38012807f001c8d3403980a60bcc0094035aa0e014a019c305299900c69b18052805f0bbc009402d85a2014a014c25500250076003909e8033094c009401781fa014a008c65f00a5003e22b80018016000428980098a7a0022000c511001e014c000830507ba0f940df82730776) (q (ReplayFast.packedGroup 4 0x1d3c94d80090022011400380990096011a002c0010a2600240058275000200440098273000a0e8c00680af27ea00c4953825d008e0072006c00b24ae3724006401380120044000800b001e1d3c051829300260204037804f27ea0e8c27b4013804e026a007c00b00020244146827d0116021c0c68189008a019400b807f042e01e4071400b80161154005827f05220a1c2e880a30002266400983a30142003c0de8327015e005449e855925d6224c3a0863b00ee209c1f483bb01ee4aac5a88b63073e066c046823c802b2664018802d009a027a009c00b052200044cc929501d20212007c00b050e09fc14885d1000226641d18009015e01dc1d180a307c2003c49e92eb0c760294030400f805e4a9a005c0010a2603b400480010016142c00280a3074602bc49e8559112e227c440883f006a02849558e1b1dce2eb2005c001133200240058273050a004402492a7005e03ac17b800d801a0252005c009002200044cc800b0a1602d2005c00f019a002a008c01b2b25002e000818913320154005869d01c614e44aa400f84fa0072005c0010312021c045805508b61a7416980e280131454000c00b001209fc1438001001e1c14010400f81b202b4376838f00220162004c0010026005413a800f04ea07140049029003214ec01b938d0c11) (ReplayFast.packedGroup 0 0x13a80030002144c0058005050e01ec06c8001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34897 : (runProg 6 (evenMask 217) (s34897,get4 s34897 0) p34897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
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
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h96 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z7038 u74 74),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4700,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R Z5532 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2731 113),Z6246,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3719,Z7190,(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1919,(R Z5741 u96 96),Z1919,Z1919⟩,⟨(R u88 Z2900 88),(R Z6494 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z353,Z3902,Z7432,Z353⟩,⟨Z1286,Z5106,Z1286,Z1286⟩,⟨(R u108 Z2225 108),Z5966,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3137 63),(R Z6706 u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4298 u22 22) u86 86) u112 112),Z7710,(R Z588 u44 44)⟩,⟨(R u84 Z1422 84),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2533 113),(R Z6104 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z6839 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R Z7070 u74 74),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R (R Z4784 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1771,(R Z5581 u112 112),Z1771,Z1771⟩,⟨Z2774,(R Z6290 u122 122),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z211 1),Z3765,Z7236,(R u1 Z211 1)⟩,⟨Z1063,Z4977,Z1063,Z1063⟩,⟨(R u110 Z1959 110),(R Z5784 u112 112),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2966,(R Z6537 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4058 u22 22) u86 86),(R Z7577 u122 122),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1302,(R Z5179 u112 112),Z1302,Z1302⟩,⟨Z2314,Z5999,Z2314,Z2314⟩,⟨Z3195,(R Z6735 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z631 15),Z4360,(R (R Z7767 u98 98) u122 122),(R u15 Z631 15)⟩,⟨Z1471,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z6135 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R Z6884 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7116 u74 74),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4815 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,(R Z5628 u112 112),Z1821,Z1821⟩,⟨(R u63 Z2814 63),Z6404,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z260,Z3823,Z7270,Z260⟩,⟨(R u88 Z1156 88),Z5024,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2009 104),Z5837,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z476,Z4152,(R Z7632 u122 122),Z476⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5330 u22 22) u86 86),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R (R u110 Z2398 110) u112 112),(R Z6032 u74 74),(R (R u110 Z2398 110) u112 112),(R (R u110 Z2398 110) u112 112)⟩,⟨(R u63 Z3238 63),(R Z6763 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z676,Z4448,Z676,Z676⟩,⟨Z1504,Z5423,Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z6176,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z6914,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R Z7142 u74 74),(R u65 Z117 65)⟩,⟨(R Z940 u20 20),(R Z4910 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1874,(R Z5709 u96 96),Z1874,Z1874⟩,⟨Z2855,(R Z6454 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z302 15),Z3861,(R Z7353 u98 98),(R u15 Z302 15)⟩,⟨Z1239,(R (R Z5076 u22 22) u86 86),Z1239,Z1239⟩,⟨(R (R u104 Z2081 104) u112 112),Z5903,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3093,Z6620,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4266 u22 22) u86 86),Z7664,(R u79 Z543 79)⟩,⟨Z1389,(R (R Z5351 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u49 Z2511 49),Z6067,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z6817 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u110 Z713 110),Z4589,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5486,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2671 u20 20),(R Z6210 u105 105),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3463,Z6980,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R (R Z7043 u74 74) u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z4728,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5537 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6254 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3733,(R Z7201 u122 122),(R u84 Z177 84)⟩,⟨(R u84 Z1010 84),Z4952,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R (R Z5747 u96 96) u112 112),Z1924,Z1924⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6502,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3938,(R Z7445 u98 98),(R (R Z376 u24 24) u40 40)⟩,⟨Z1290,Z5117,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5978,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3152 127),(R Z6711 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4304 u22 22) u86 86),(R Z7732 u122 122),(R u108 Z600 108)⟩,⟨(R u84 Z1429 84),(R (R Z5376 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2537 113),(R Z6112 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z6846 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7095 u74 74),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,Z5589,Z1787,Z1787⟩,⟨Z2781,Z6304,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3774,Z7246,(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),Z4988,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z1966 104),(R Z5803 u112 112),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2988 u42 42),(R (R Z6546 u98 98) u105 105),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4072,(R Z7587 u122 122),(R u1 Z414 1)⟩,⟨Z1306,(R (R Z5315 u22 22) u86 86),Z1306,Z1306⟩,⟨(R Z2319 u46 46),(R Z6008 u105 105),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3211 110),(R Z6739 u74 74),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z643,Z4384,(R Z7775 u122 122),Z643⟩,⟨Z1481,(R (R Z5405 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2574 113),(R (R Z6146 u74 74) u105 105),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3375,(R Z6890 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3637,(R Z7120 u74 74),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4845 u112 112),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5649 u112 112),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2824 63),Z6416,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3829,Z7299,(R Z270 u22 22)⟩,⟨(R u88 Z1162 88),(R Z5032 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2059 104),(R Z5859 u112 112),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3057 127),(R Z6580 u105 105),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4172,Z7640,(R Z483 u42 42)⟩,⟨Z1349,(R (R Z5337 u22 22) u86 86),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6038,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6773 u105 105),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z683,Z4464,Z683,Z683⟩,⟨Z1512,Z5441,Z1512,Z1512⟩,⟨(R u113 Z2634 113),Z6188,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,Z6921,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R (R Z7151 u74 74) u122 122),(R u65 Z128 65)⟩,⟨(R u84 Z950 84),Z4918,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1886,(R Z5716 u96 96),Z1886,Z1886⟩,⟨(R Z2880 u40 40),Z6460,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R (R Z7361 u98 98) u122 122),(R u15 Z315 15)⟩,⟨Z1254,(R (R Z5080 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2099,Z5942,Z2099,Z2099⟩,⟨Z3106,(R Z6627 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4270 u22 22) u86 86) u96 96),Z7685,(R u79 Z551 79)⟩,⟨Z1394,(R (R Z5355 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u49 Z2517 49),(R Z6078 u105 105),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),Z6821,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4607 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5505 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2688 84),Z6222,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3488,Z6989,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R (R Z7052 u74 74) u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4738,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1725,(R Z5541 u96 96),Z1725,Z1725⟩,⟨Z2750,Z6260,Z2750,Z2750⟩⟩,⟨⟨(R u84 Z187 84),Z3756,Z7218,(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4964,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1943,(R Z5751 u96 96),Z1943,Z1943⟩,⟨(R u49 Z2920 49),Z6522,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z3986 u22 22) u86 86),Z7465,(R u88 Z385 88)⟩,⟨Z1294,(R Z5142 u96 96),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5986,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3164 127),Z6719,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4310 u22 22) u86 86),(R Z7739 u98 98),(R u108 Z611 108)⟩,⟨Z1447,(R (R Z5381 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z6122 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z6854,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R Z7104 u74 74),(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R (R Z4793 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1796,(R (R Z5604 u96 96) u112 112),Z1796,Z1796⟩,⟨(R Z2801 u86 86),Z6314,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R (R Z7251 u98 98) u105 105),(R u65 Z233 65)⟩,⟨Z1129,(R Z5003 u96 96),Z1129,Z1129⟩,⟨Z1990,(R Z5812 u112 112),Z1990,Z1990⟩,⟨Z3018,(R Z6559 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4125 u22 22) u86 86),(R Z7594 u98 98),(R u1 Z426 1)⟩,⟨Z1316,(R (R Z5319 u22 22) u86 86),Z1316,Z1316⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6022,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3218,Z6751,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),Z4404,(R Z7805 u105 105),(R u79 Z648 79)⟩,⟨Z1494,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1494,Z1494⟩,⟨(R u49 Z2596 49),(R Z6160 u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z6899 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R (R Z7128 u74 74) u98 98),(R u1 Z91 1)⟩,⟨(R Z889 u22 22),(R Z4857 u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u108 Z1852 108),(R Z5661 u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z2837 127),Z6438,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z291,Z3842,Z7332,Z291⟩,⟨Z1181,(R Z5051 u112 112),Z1181,Z1181⟩,⟨(R u104 Z2066 104),Z5868,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3068,Z6595,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4254 u22 22) u86 86),(R Z7644 u98 98),(R u15 Z513 15)⟩,⟨Z1367,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6050,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z6784,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4539 u96 96) u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1526 u22 22),(R Z5456 u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2647,(R Z6195 u98 98),Z2647,Z2647⟩,⟨Z3451,(R Z6961 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z7173,Z141⟩,⟨Z969,(R (R Z4939 u22 22) u86 86),Z969,Z969⟩,⟨Z1894,(R Z5723 u96 96),Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6472 u105 105),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3878,Z7412,(R u79 Z331 79)⟩,⟨Z1264,(R (R Z5086 u22 22) u86 86),Z1264,Z1264⟩,⟨(R Z2108 u42 42),Z5955,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3116 108),(R Z6666 u105 105),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z562,(R (R Z4276 u22 22) u86 86),(R Z7689 u98 98),Z562⟩,⟨Z1400,(R (R Z5362 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6091,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z6828 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4617,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5512,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z6228,Z2700,Z2700⟩,⟨Z3495,(R (R Z7000 u98 98) u122 122),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R (R Z7058 u74 74) u98 98),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R (R Z4752 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1736 u42 42),(R Z5555 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2761,Z6282,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z200 1),Z3761,Z7227,(R u1 Z200 1)⟩,⟨Z1039,Z4970,Z1039,Z1039⟩,⟨(R u110 (R u104 Z1952 104) 110),Z5759,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u49 Z2930 49),(R Z6532 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z394 104),Z4000,Z7486,(R u104 Z394 104)⟩,⟨Z1298,Z5156,Z1298,Z1298⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5992 u98 98),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3177,Z6723,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),Z4336,(R (R Z7747 u98 98) u122 122),(R u15 Z620 15)⟩,⟨Z1464,(R (R Z5387 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R (R Z6130 u74 74) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z6871 u105 105),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R Z7108 u74 74) u98 98),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4797 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,Z5615,Z1814,Z1814⟩,⟨(R Z2805 u86 86),Z6342,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z244,Z3813,Z7262,Z244⟩,⟨(R Z1150 u24 24),(R Z5009 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2002 u40 40),(R Z5828 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3031 63),(R Z6564 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z462,Z4132,(R Z7604 u122 122),Z462⟩,⟨(R Z1336 u122 122),(R (R Z5326 u22 22) u86 86),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6027 u122 122),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3232 63),Z6755,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4428 u96 96),(R Z7840 u105 105),(R u79 Z659 79)⟩,⟨Z1499,(R (R Z5416 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2609 49),(R (R Z6168 u74 74) u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3399,Z6905,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R (R Z7135 u74 74) u98 98),(R u1 Z103 1)⟩,⟨Z917,(R Z4894 u112 112),Z917,Z917⟩,⟨(R u104 Z1863 104),Z5675,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2847 127),(R Z6448 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z297 u86 86),Z3849,Z7341,(R Z297 u86 86)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5056,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z5883 u74 74),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z3080,(R Z6600 u122 122),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4259 u22 22) u86 86),(R (R Z7651 u98 98) u122 122),(R u15 Z524 15)⟩,⟨Z1382,(R (R Z5346 u22 22) u86 86),Z1382,Z1382⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6062 u98 98),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3256 127),Z6807,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u110 Z706 110),Z4572,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1545,(R Z5463 u96 96),Z1545,Z1545⟩,⟨Z2664,Z6200,Z2664,Z2664⟩,⟨Z3456,Z6973,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z156,Z3703,Z7179,Z156⟩,⟨(R u84 Z1000 84),(R (R Z4943 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1901,(R Z5730 u96 96),Z1901,Z1901⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6488,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7423,(R u79 Z343 79)⟩,⟨Z1274,(R Z5098 u112 112),Z1274,Z1274⟩,⟨(R Z2212 u44 44),(R Z5960 u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),Z6701,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z576,(R (R Z4290 u22 22) u86 86),(R (R Z7696 u98 98) u122 122),Z576⟩,⟨Z1407,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1407,Z1407⟩,⟨(R u113 Z2529 113),(R Z6098 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R Z6833 u105 105),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4648,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),(R Z5521 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2712 49),Z6234,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3501,Z7034,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R Z7040 u74 74),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4708,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5533 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),Z6248,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3721,(R Z7192 u98 98),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4949 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1920,(R Z5742 u96 96),Z1920,Z1920⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6495 u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z354,(R (R Z3911 u22 22) u86 86),(R Z7433 u122 122),Z354⟩,⟨Z1287,(R Z5111 u112 112),Z1287,Z1287⟩,⟨Z2235,Z5967,Z2235,Z2235⟩,⟨(R u63 Z3139 63),(R Z6707 u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4299 u22 22) u86 86) u112 112),(R Z7720 u105 105),(R Z589 u44 44)⟩,⟨Z1423,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1423,Z1423⟩,⟨(R u113 Z2534 113),(R Z6106 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6840 u98 98),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7072 u74 74) u98 98),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R (R Z4785 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1772,(R Z5583 u112 112),Z1772,Z1772⟩,⟨(R Z2775 u22 22),(R Z6292 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3769,(R Z7237 u122 122),(R u1 Z212 1)⟩,⟨Z1064,(R Z4980 u96 96),Z1064,Z1064⟩,⟨Z1960,(R Z5785 u112 112),Z1960,Z1960⟩,⟨Z2976,(R Z6538 u98 98),Z2976,Z2976⟩⟩,⟨⟨Z406,(R (R Z4059 u22 22) u86 86),(R Z7578 u98 98),Z406⟩,⟨Z1303,(R Z5189 u112 112),Z1303,Z1303⟩,⟨(R Z2316 u46 46),Z6000,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3198 u46 46),(R Z6736 u74 74),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z632 15),Z4368,(R (R Z7768 u98 98) u122 122),(R u15 Z632 15)⟩,⟨Z1478,(R (R Z5395 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R Z6136 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z6885 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R Z7117 u74 74) u122 122),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4825,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,(R Z5639 u112 112),Z1822,Z1822⟩,⟨(R u63 Z2815 63),Z6406,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z262,Z3826,Z7290,Z262⟩,⟨(R u88 Z1158 88),(R Z5025 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2010 104),(R Z5853 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),Z6572,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z480,Z4153,(R Z7633 u98 98),Z480⟩,⟨Z1341,(R (R Z5331 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨(R u63 Z3241 63),Z6767,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z677,Z4452,Z677,Z677⟩,⟨Z1506,(R Z5427 u112 112),Z1506,Z1506⟩,⟨(R u113 Z2624 113),Z6182,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z6915,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R (R Z7144 u74 74) u122 122),(R u65 Z118 65)⟩,⟨(R Z941 u20 20),Z4911,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,(R Z5712 u96 96),Z1879,Z1879⟩,⟨Z2859,(R Z6455 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3863,(R Z7354 u98 98),(R u15 Z308 15)⟩,⟨Z1242,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1242,Z1242⟩,⟨(R (R u104 Z2082 104) u112 112),Z5906,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R Z3094 u44 44),Z6622,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4267 u22 22) u86 86),Z7665,(R u79 Z544 79)⟩,⟨Z1390,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z6068,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6818,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u110 Z717 110),Z4592,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1551 u86 86),(R Z5495 u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2672 u20 20),(R Z6211 u105 105),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3464,(R Z6981 u122 122),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3536,(R Z7044 u74 74),(R u1 Z10 1)⟩,⟨(R u79 Z750 79),Z4733,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5538 u96 96) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6255 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3735,Z7215,(R u84 Z181 84)⟩,⟨(R u84 Z1012 84),Z4953,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1930,(R (R Z5748 u96 96) u112 112),Z1930,Z1930⟩,⟨Z2912,Z6503,Z2912,Z2912⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3950,(R Z7450 u98 98),(R (R Z377 u24 24) u40 40)⟩,⟨Z1291,Z5128,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5981,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3154 127),(R Z6713 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4306 u22 22) u86 86),(R Z7733 u98 98),(R u108 Z601 108)⟩,⟨(R u84 Z1434 84),(R (R (R Z5378 u22 22) u86 86) u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2538 113),(R Z6118 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R (R Z6847 u98 98) u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7096 u74 74),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R (R Z4789 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1788,(R Z5598 u96 96),Z1788,Z1788⟩,⟨Z2787,Z6306,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R Z7247 u122 122),(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),Z4989,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u110 Z1970 110),Z5805,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z2989 u42 42),(R (R Z6547 u98 98) u105 105),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4080 u96 96),(R Z7588 u98 98),(R u1 Z415 1)⟩,⟨Z1307,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1307,Z1307⟩,⟨(R u110 Z2329 110),Z6018,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3212,(R Z6745 u74 74),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z645 79),Z4388,Z7794,(R u79 Z645 79)⟩,⟨Z1482,(R (R Z5406 u22 22) u86 86),Z1482,Z1482⟩,⟨(R (R Z2593 u98 98) u122 122),(R (R Z6147 u74 74) u105 105),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3376,(R (R Z6891 u74 74) u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7125 u74 74),Z88⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4850 u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5650,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u63 Z2826 63),Z6418,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3830,Z7321,(R Z272 u22 22)⟩,⟨(R u88 Z1165 88),Z5035,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2060 104),(R Z5863 u112 112),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3061 127),Z6590,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4176 u112 112),Z7641,(R Z484 u42 42)⟩,⟨Z1355,(R (R Z5338 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6039,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6778 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨Z1513,Z5442,Z1513,Z1513⟩,⟨(R u113 Z2635 113),Z6190,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R Z6931 u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,(R Z7170 u74 74),(R u65 Z129 65)⟩,⟨(R u84 Z951 84),Z4920,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1891,(R Z5717 u96 96),Z1891,Z1891⟩,⟨(R Z2881 u24 24),Z6462,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3873,Z7367,(R u15 Z318 15)⟩,⟨Z1259,(R (R Z5082 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2102,Z5943,Z2102,Z2102⟩,⟨(R u108 Z3107 108),(R Z6662 u105 105),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4271 u22 22) u86 86) u96 96),(R Z7686 u122 122),(R u79 Z555 79)⟩,⟨Z1395,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1395,Z1395⟩,⟨(R u49 Z2518 49),(R Z6079 u105 105),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z6823 u105 105),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4608 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5509,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2691 84),Z6224,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3489,Z6990,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R Z7055 u74 74),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4740 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1733 u42 42),Z5545,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2753,Z6264,Z2753,Z2753⟩⟩,⟨⟨Z189,Z3758,Z7224,Z189⟩,⟨(R u84 Z1020 84),Z4966,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5756,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u49 Z2921 49),Z6524,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z3988 u22 22) u86 86),Z7466,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,(R (R Z5144 u96 96) u112 112),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5988,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3165 127),Z6720,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4312 u22 22) u86 86),(R (R Z7740 u98 98) u122 122),(R Z612 u74 74)⟩,⟨Z1452,(R (R Z5382 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R Z6124 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z6855 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7105 u74 74),(R u1 Z38 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z4794 u22 22) u86 86),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1798,(R Z5605 u96 96),Z1798,Z1798⟩,⟨(R Z2802 u86 86),Z6318,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R Z7254 u98 98),(R u65 Z237 65)⟩,⟨Z1141,(R Z5004 u96 96),Z1141,Z1141⟩,⟨Z1993,(R Z5813 u112 112),Z1993,Z1993⟩,⟨(R u63 Z3019 63),(R Z6560 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4126 u22 22) u86 86),(R Z7595 u98 98),(R u65 Z446 65)⟩,⟨Z1319,(R (R Z5321 u22 22) u86 86),Z1319,Z1319⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6023,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u110 Z3219 110),Z6752,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4408 u112 112),Z7815,(R u79 Z656 79)⟩,⟨Z1495,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1495,Z1495⟩,⟨(R u49 Z2597 49),(R Z6162 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R (R Z6900 u74 74) u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R (R Z7129 u74 74) u98 98),(R u1 Z92 1)⟩,⟨(R u84 Z904 84),(R Z4872 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1853 108),(R Z5662 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2840 127),Z6440,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3843,(R Z7333 u98 98),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5052 u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2068 104),(R Z5869 u112 112),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4255 u22 22) u86 86),(R (R Z7646 u98 98) u105 105),(R u15 Z517 15)⟩,⟨Z1369,(R (R Z5342 u22 22) u86 86),Z1369,Z1369⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6054,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3253 127),Z6785,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4548 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1532,(R (R Z5460 u96 96) u112 112),Z1532,Z1532⟩,⟨Z2652,(R Z6196 u98 98),Z2652,Z2652⟩,⟨Z3452,(R Z6970 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3697,Z7175,Z146⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4940 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1896,(R Z5724 u96 96),Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),Z6482,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R Z7413 u98 98),(R u79 Z335 79)⟩,⟨Z1265,(R (R Z5087 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,⟨(R u108 Z3117 108),(R Z6667 u105 105),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z565,(R (R Z4280 u22 22) u86 86),(R (R Z7691 u98 98) u105 105),Z565⟩,⟨Z1401,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6092,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z6829 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4632,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5517 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2701 49),(R Z6230 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3496,Z7006,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R Z7066 u74 74),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4754,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1737 u42 42),Z5556,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2764,Z6284,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3762,(R Z7228 u98 98),(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),Z4971,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z1953 104),(R Z5764 u112 112),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2932 49),(R Z6534 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4020,Z7567,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1299,(R Z5161 u112 112),Z1299,Z1299⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨Z3182,Z6728,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),Z4340,(R (R Z7756 u98 98) u105 105),(R u15 Z621 15)⟩,⟨Z1465,(R (R Z5388 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R (R Z6131 u74 74) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z6881,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7109 u74 74),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4798 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,(R Z5621 u112 112),Z1815,Z1815⟩,⟨Z2806,(R Z6346 u122 122),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3817,Z7263,Z247⟩,⟨(R Z1151 u24 24),(R Z5010 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2004 104),(R Z5832 u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3036 63),(R (R Z6566 u98 98) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z470,Z4136,(R Z7611 u122 122),Z470⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5327 u22 22) u86 86),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z6028 u122 122),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3234 63),(R Z6758 u105 105),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4432,(R Z7852 u122 122),(R u79 Z660 79)⟩,⟨Z1500,(R (R Z5417 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2610 49),Z6170,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z6906,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R (R (R Z7136 u74 74) u98 98) u122 122),(R u1 Z104 1)⟩,⟨Z934,(R Z4900 u112 112),Z934,Z934⟩,⟨(R u108 Z1864 108),(R Z5703 u112 112),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2849 127),Z6450,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z298 u86 86),Z3854,(R Z7343 u98 98),(R Z298 u86 86)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5073 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R u104 Z2078 104) u112 112),Z5886,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨Z3082,(R Z6607 u105 105),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4260 u22 22) u86 86),Z7657,(R u15 Z525 15)⟩,⟨Z1383,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1383,Z1383⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6063 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R Z6808 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4573 u112 112),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5464,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2668,Z6202,Z2668,Z2668⟩,⟨Z3458,Z6974,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3704,Z7185,Z159⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4944 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1911,(R Z5731 u96 96),Z1911,Z1911⟩,⟨(R u104 Z2897 104),(R Z6490 u122 122),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R Z7424 u98 98),(R u79 Z344 79)⟩,⟨Z1282,Z5102,Z1282,Z1282⟩,⟨(R Z2214 u44 44),Z5962,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),Z6702,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z577,(R (R Z4292 u22 22) u86 86),Z7702,Z577⟩,⟨Z1410,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1410,Z1410⟩,⟨(R u113 Z2530 113),(R Z6099 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z6836,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,Z5522,Z1629,Z1629⟩,⟨(R u49 Z2717 49),Z6236,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3503,(R Z7035 u122 122),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R Z7041 u74 74),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4712 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5534 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),Z6250,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3722,Z7194,(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4950 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1922,(R Z5745 u96 96),Z1922,Z1922⟩,⟨(R u88 Z2903 88),Z6499,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z364,Z3918,Z7436,Z364⟩,⟨Z1288,Z5112,Z1288,Z1288⟩,⟨(R Z2241 u105 105),Z5968,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u63 Z3140 63),(R Z6708 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4300 u22 22) u86 86) u112 112),Z7730,(R Z590 u44 44)⟩,⟨Z1424,(R (R Z5373 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u113 Z2535 113),(R Z6108 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z6842 u98 98) u105 105),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R Z7074 u74 74),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),(R (R Z4786 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1783,(R Z5587 u96 96),Z1783,Z1783⟩,⟨(R Z2776 u22 22),Z6298,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R Z7238 u98 98),(R u1 Z213 1)⟩,⟨Z1065,Z4981,Z1065,Z1065⟩,⟨(R u110 (R u104 Z1964 104) 110),(R Z5792 u112 112),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨Z2978,(R Z6539 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4060 u22 22) u86 86),Z7585,(R u1 Z408 1)⟩,⟨Z1304,(R (R Z5313 u22 22) u86 86),Z1304,Z1304⟩,⟨(R Z2317 u46 46),(R Z6006 u105 105),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3200 u46 46),(R Z6737 u74 74),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z633 15),Z4372,(R Z7770 u105 105),(R u15 Z633 15)⟩,⟨Z1479,(R (R Z5396 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u113 Z2568 113),(R Z6139 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,(R Z6888 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7118 u74 74) u98 98),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4827 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,(R Z5647 u112 112),Z1828,Z1828⟩,⟨(R u63 Z2820 63),(R Z6410 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3827,(R Z7291 u122 122),(R Z268 u22 22)⟩,⟨(R u88 Z1159 88),Z5027,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2029,(R Z5857 u112 112),Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R Z6578 u105 105),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4160,Z7634,(R Z481 u42 42)⟩,⟨Z1343,(R (R Z5332 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6035,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6769 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z679,(R Z4456 u112 112),Z679,Z679⟩,⟨Z1507,Z5430,Z1507,Z1507⟩,⟨(R u113 Z2632 113),Z6184,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z6916 u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R Z7149 u74 74),(R u65 Z126 65)⟩,⟨(R u84 Z948 84),Z4912,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1880,(R (R Z5713 u96 96) u112 112),Z1880,Z1880⟩,⟨Z2860,(R Z6456 u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R Z7359 u98 98),(R u15 Z309 15)⟩,⟨Z1247,(R (R Z5078 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2095,(R Z5915 u98 98),Z2095,Z2095⟩,⟨(R Z3096 u44 44),Z6623,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4268 u22 22) u86 86),(R Z7666 u122 122),(R u79 Z545 79)⟩,⟨Z1392,(R (R Z5353 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z6070,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z6819 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4600,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5503 u112 112),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2673 u20 20),(R Z6212 u105 105),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3465,(R Z6982 u98 98),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,(R Z7050 u74 74),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R (R Z4735 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5539 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6256 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3739,Z7216,(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4955 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1931,(R (R Z5749 u96 96) u112 112),Z1931,Z1931⟩,⟨(R u49 Z2914 49),(R Z6510 u105 105),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3954,Z7453,(R (R Z378 u24 24) u40 40)⟩,⟨Z1292,(R Z5138 u96 96),Z1292,Z1292⟩,⟨(R u108 Z2277 108),Z5982,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3162 127),Z6714,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4307 u22 22) u86 86),(R (R Z7735 u98 98) u105 105),(R u108 Z609 108)⟩,⟨(R u84 Z1435 84),(R (R Z5379 u22 22) u86 86),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2540 113),(R Z6120 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,Z6848,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7097 u74 74) u98 98),Z35⟩,⟨(R u79 Z785 79),(R (R Z4790 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1789,(R Z5599 u96 96),Z1789,Z1789⟩,⟨Z2790,(R Z6310 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R Z7248 u98 98),(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),Z4993,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1977,(R Z5807 u112 112),Z1977,Z1977⟩,⟨(R Z2990 u42 42),(R (R Z6548 u98 98) u105 105),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z423 1),Z4085,(R Z7589 u98 98),(R u1 Z423 1)⟩,⟨Z1308,(R (R Z5317 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u110 Z2330 110),Z6019,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u110 Z3213 110),(R (R Z6747 u74 74) u122 122),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z646 79),Z4392,(R Z7795 u122 122),(R u79 Z646 79)⟩,⟨Z1490,(R (R Z5407 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2594,(R (R Z6148 u74 74) u105 105),Z2594,Z2594⟩,⟨Z3378,(R Z6893 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7126 u74 74),(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4851 u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1850 104),(R Z5653 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2829,(R Z6426 u105 105),Z2829,Z2829⟩⟩,⟨⟨Z277,Z3831,(R Z7322 u98 98),Z277⟩,⟨Z1168,(R Z5043 u112 112),Z1168,Z1168⟩,⟨(R u104 Z2062 104),(R Z5864 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3062 127),Z6592,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4180,(R Z7642 u122 122),(R Z485 u42 42)⟩,⟨Z1364,(R (R Z5339 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6040,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z6781,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,Z4504,Z692,Z692⟩,⟨Z1516,(R Z5454 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z6192,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3439,Z6938,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R (R Z7171 u74 74) u122 122),(R u65 Z130 65)⟩,⟨(R u84 Z952 84),(R (R Z4937 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1892,(R (R Z5721 u96 96) u112 112),Z1892,Z1892⟩,⟨(R (R Z2882 u24 24) u40 40),Z6464,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7368,(R u15 Z320 15)⟩,⟨Z1260,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1260,Z1260⟩,⟨(R Z2104 u42 42),(R Z5951 u122 122),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u108 Z3114 108),(R Z6663 u105 105),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z7687 u122 122),(R u79 Z556 79)⟩,⟨Z1397,(R (R Z5360 u22 22) u86 86),Z1397,Z1397⟩,⟨(R u49 Z2520 49),(R Z6080 u105 105),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3267 63),Z6826,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4612,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5510 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2693 84),Z6225,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3491,(R Z6992 u98 98),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z7056 u74 74),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4747 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1734 u42 42),(R Z5547 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2755,(R Z6270 u105 105),Z2755,Z2755⟩⟩,⟨⟨Z194,Z3759,Z7225,Z194⟩,⟨Z1023,(R Z4968 u96 96),Z1023,Z1023⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5757 u112 112),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u49 Z2926 49),Z6526,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3992,(R Z7467 u122 122),(R u88 Z391 88)⟩,⟨Z1296,(R Z5145 u96 96),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5990 u98 98),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6721 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4316,(R (R Z7742 u98 98) u105 105),Z618⟩,⟨Z1455,(R (R Z5384 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u49 Z2544 49),(R Z6126 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z6860,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7106 u74 74) u122 122),(R u1 Z39 1)⟩,⟨Z811,(R (R (R Z4795 u22 22) u86 86) u112 112),Z811,Z811⟩,⟨Z1812,(R Z5606 u96 96),Z1812,Z1812⟩,⟨(R Z2803 u86 86),Z6338,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3810,(R Z7255 u98 98),(R u65 Z238 65)⟩,⟨Z1142,(R Z5006 u96 96),Z1142,Z1142⟩,⟨(R Z1999 u40 40),Z5816,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3024 63),(R Z6562 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4127 u22 22) u86 86),(R (R Z7596 u98 98) u122 122),(R u65 Z449 65)⟩,⟨Z1325,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1325,Z1325⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6024,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u110 Z3223 110),Z6753,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z657 79),Z4412,(R Z7816 u122 122),(R u79 Z657 79)⟩,⟨Z1496,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1496,Z1496⟩,⟨(R u49 Z2598 49),(R Z6164 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z6901,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R (R (R Z7131 u74 74) u98 98) u105 105),(R u1 Z100 1)⟩,⟨(R u84 Z905 84),(R Z4879 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5668 u112 112),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u127 Z2841 127),Z6442,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z295,Z3847,Z7334,Z295⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5053 u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2069 104),Z5879,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3073,(R Z6598 u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4256 u22 22) u86 86),(R Z7649 u98 98),(R u15 Z518 15)⟩,⟨Z1370,(R (R Z5343 u22 22) u86 86),Z1370,Z1370⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6056,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3254 127),Z6790,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4553,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1533,(R Z5461 u96 96),Z1533,Z1533⟩,⟨Z2655,Z6198,Z2655,Z2655⟩,⟨Z3454,Z6971,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z150,Z3699,Z7177,Z150⟩,⟨(R u84 Z998 84),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,(R (R Z5728 u96 96) u112 112),Z1897,Z1897⟩,⟨Z2886,Z6484,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7415,(R u79 Z340 79)⟩,⟨Z1268,Z5088,Z1268,Z1268⟩,⟨Z2203,(R Z5958 u74 74),Z2203,Z2203⟩,⟨(R Z3119 u122 122),(R (R Z6670 u105 105) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z567,(R (R Z4282 u22 22) u86 86),(R Z7694 u98 98),Z567⟩,⟨Z1404,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6094,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z6830,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4636 u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5518,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6231 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z7013,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R (R Z7067 u74 74) u122 122),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4756,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R Z5562 u112 112),Z1765,Z1765⟩,⟨Z2765,Z6286,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z206 1),Z3763,Z7229,(R u1 Z206 1)⟩,⟨(R Z1046 u22 22),(R Z4975 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z1954 104),(R Z5775 u112 112),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2953 113),(R Z6535 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4048,(R Z7568 u98 98),(R u104 Z397 104)⟩,⟨Z1300,Z5163,Z1300,Z1300⟩,⟨Z2312,Z5996,Z2312,Z2312⟩,⟨Z3188,Z6729,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),Z4352,(R (R Z7757 u98 98) u105 105),(R u15 Z622 15)⟩,⟨Z1468,(R (R Z5389 u22 22) u86 86),Z1468,Z1468⟩,⟨(R u49 Z2548 49),(R (R Z6132 u74 74) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,(R Z6882 u122 122),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7110 u74 74),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4802 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,Z5623,Z1817,Z1817⟩,⟨(R u63 Z2808 63),(R Z6347 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z249,Z3820,(R Z7264 u122 122),Z249⟩,⟨(R Z1153 u24 24),(R Z5017 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2006 104),(R Z5833 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3037 63),(R (R Z6567 u98 98) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,Z4140,Z7630,Z471⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5328 u22 22) u86 86),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6030 u74 74),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3235 63),Z6761,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,Z4436,Z669,Z669⟩,⟨Z1501,Z5419,Z1501,Z1501⟩,⟨(R u113 Z2621 113),Z6172,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3413,(R Z6907 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7137 u74 74),(R u65 Z115 65)⟩,⟨Z935,(R (R Z4905 u22 22) u86 86),Z935,Z935⟩,⟨Z1871,(R Z5704 u112 112),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6452,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z299 u86 86),Z3858,Z7345,(R Z299 u86 86)⟩,⟨Z1235,(R (R Z5074 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u104 Z2079 104),Z5887,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3086,Z6618,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4262 u22 22) u86 86),Z7658,(R u15 Z531 15)⟩,⟨Z1387,(R (R Z5349 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u49 Z2509 49),(R Z6064 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z6815,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,(R Z4576 u112 112),Z711,Z711⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5469 u112 112),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2669 u20 20),Z6203,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R Z6976 u105 105),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3706,Z7186,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4946 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1912,(R (R Z5739 u96 96) u112 112),Z1912,Z1912⟩,⟨(R u88 Z2898 88),(R Z6491 u122 122),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3884,Z7426,(R u79 Z346 79)⟩,⟨Z1283,(R Z5104 u96 96),Z1283,Z1283⟩,⟨(R u108 Z2223 108),Z5963,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),Z6703,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,(R (R Z4296 u22 22) u86 86),Z7703,Z579⟩,⟨Z1413,(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R Z6100 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z6837,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4693 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1630 u24 24),(R Z5528 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z6242,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,(R Z7036 u122 122),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R Z7042 u74 74),(R u1 Z6 1)⟩,⟨(R u79 Z748 79),(R Z4720 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5536 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6252,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3724,Z7199,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4951 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1923,(R Z5746 u96 96),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6500,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3922,(R Z7444 u98 98),(R Z375 u40 40)⟩,⟨Z1289,(R Z5116 u96 96),Z1289,Z1289⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5970,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3151 127),(R Z6710 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4302 u22 22) u86 86),(R Z7731 u122 122),(R Z591 u44 44)⟩,⟨(R u84 Z1428 84),(R (R Z5374 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2536 113),(R Z6110 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z6845 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R Z7081 u74 74) u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R (R Z4787 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1786,Z5588,Z1786,Z1786⟩,⟨(R Z2778 u22 22),Z6302,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,Z7245,(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),(R Z4987 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z5795,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R Z2986 u42 42),(R Z6540 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z4068,Z7586,(R u1 Z411 1)⟩,⟨Z1305,(R (R Z5314 u22 22) u86 86),Z1305,Z1305⟩,⟨(R Z2318 u46 46),(R Z6007 u105 105),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3201 u46 46),(R (R Z6738 u74 74) u98 98),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4380 u96 96),Z7773,(R u15 Z634 15)⟩,⟨Z1480,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2571 113),(R Z6140 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3373,(R Z6889 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7119 u74 74),(R u65 Z67 65)⟩,⟨Z864,Z4836,Z864,Z864⟩,⟨Z1834,(R Z5648 u112 112),Z1834,Z1834⟩,⟨(R u63 Z2821 63),Z6414,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z269,Z3828,(R Z7292 u122 122),Z269⟩,⟨(R u88 Z1161 88),Z5028,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2057 104),(R Z5858 u112 112),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u127 Z3056 127),(R Z6579 u105 105),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4168,Z7635,(R Z482 u42 42)⟩,⟨Z1344,(R (R (R Z5336 u22 22) u86 86) u112 112),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6036,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z6770,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z682,Z4460,Z682,Z682⟩,⟨Z1510,(R Z5432 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z6186,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,Z6920,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R Z7150 u74 74),(R u65 Z127 65)⟩,⟨(R u84 Z949 84),(R Z4917 u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1885,(R Z5715 u96 96),Z1885,Z1885⟩,⟨Z2870,Z6458,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z314 15),Z3866,(R Z7360 u98 98),(R u15 Z314 15)⟩,⟨Z1248,(R (R Z5079 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2096,Z5918,Z2096,Z2096⟩,⟨(R u108 Z3105 108),(R Z6626 u122 122),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4269 u22 22) u86 86) u96 96),(R Z7676 u105 105),(R u79 Z550 79)⟩,⟨Z1393,(R (R Z5354 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u49 Z2516 49),Z6071,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3264,Z6820,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R Z4605 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1553,(R Z5504 u112 112),Z1553,Z1553⟩,⟨(R u84 Z2682 84),Z6221,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3467,Z6984,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R Z7051 u74 74),(R u1 Z15 1)⟩,⟨(R u79 Z752 79),Z4737,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1724,(R Z5540 u96 96),Z1724,Z1724⟩,⟨(R u113 Z2745 113),Z6258,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3741,(R Z7217 u98 98),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4962 u112 112),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1934,(R Z5750 u96 96),Z1934,Z1934⟩,⟨(R u49 Z2917 49),(R Z6512 u105 105),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3980,Z7458,(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,(R Z5140 u96 96),Z1293,Z1293⟩,⟨(R u108 Z2278 108),Z5984,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3163 127),Z6718,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4308 u22 22) u86 86),(R Z7738 u98 98),(R u108 Z610 108)⟩,⟨(R Z1443 u96 96),(R (R Z5380 u22 22) u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2541,(R Z6121 u74 74),Z2541,Z2541⟩,⟨Z3324,(R Z6850 u105 105),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7098 u74 74),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R Z4791 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1791,(R Z5602 u96 96),Z1791,Z1791⟩,⟨Z2796,(R Z6311 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R Z7249 u98 98),(R u65 Z232 65)⟩,⟨Z1075,(R Z5002 u96 96),Z1075,Z1075⟩,⟨Z1989,(R Z5811 u112 112),Z1989,Z1989⟩,⟨(R Z2991 u42 42),(R Z6558 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z4116,(R (R Z7591 u98 98) u105 105),(R u1 Z424 1)⟩,⟨Z1315,(R (R Z5318 u22 22) u86 86),Z1315,Z1315⟩,⟨(R Z2347 u105 105),Z6020,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u110 Z3217 110),Z6748,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z647 79),Z4400,(R Z7796 u122 122),(R u79 Z647 79)⟩,⟨Z1492,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1492,Z1492⟩,⟨(R u49 Z2595 49),(R Z6158 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z6898 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R (R Z7127 u74 74) u122 122),(R u1 Z90 1)⟩,⟨(R Z888 u20 20),(R (R Z4855 u96 96) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1851 104),(R Z5660 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2834 127),(R Z6428 u105 105),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z282,Z3832,(R Z7331 u122 122),Z282⟩,⟨Z1171,Z5050,Z1171,Z1171⟩,⟨(R u104 Z2063 104),(R Z5865 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3063 127),Z6594,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4185,(R Z7643 u98 98),Z512⟩,⟨Z1366,(R (R Z5340 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6043,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6783 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4537 u96 96) u112 112),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1519,(R Z5455 u96 96),Z1519,Z1519⟩,⟨Z2645,(R Z6194 u98 98),Z2645,Z2645⟩,⟨Z3445,Z6943,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R (R Z7172 u74 74) u122 122),Z139⟩,⟨Z960,(R (R Z4938 u22 22) u86 86),Z960,Z960⟩,⟨Z1893,(R Z5722 u96 96),Z1893,Z1893⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6470 u105 105),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R Z7385 u105 105),(R u79 Z328 79)⟩,⟨Z1262,(R (R Z5085 u22 22) u86 86),Z1262,Z1262⟩,⟨(R Z2107 u42 42),Z5954,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3115,(R Z6664 u105 105),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4274 u22 22) u86 86),(R Z7688 u98 98),(R u79 Z557 79)⟩,⟨Z1398,(R (R Z5361 u22 22) u86 86),Z1398,Z1398⟩,⟨(R u49 Z2524 49),Z6090,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z6827,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4613,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5511,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2694,Z6226,Z2694,Z2694⟩,⟨Z3493,(R Z6998 u98 98),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z7057 u74 74),(R u65 Z21 65)⟩,⟨Z758,Z4749,Z758,Z758⟩,⟨Z1735,Z5550,Z1735,Z1735⟩,⟨Z2756,(R Z6272 u105 105),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z199 1),Z3760,(R Z7226 u122 122),(R u1 Z199 1)⟩,⟨Z1038,Z4969,Z1038,Z1038⟩,⟨(R (R Z1948 u40 40) u46 46),Z5758,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u49 Z2927 49),(R Z6530 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3996,(R Z7476 u105 105),(R u104 Z392 104)⟩,⟨Z1297,(R Z5153 u112 112),Z1297,Z1297⟩,⟨(R u108 Z2288 108),(R Z5991 u98 98),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3175,Z6722,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),Z4320,(R Z7745 u98 98),(R u15 Z619 15)⟩,⟨Z1456,(R (R (R Z5386 u22 22) u86 86) u112 112),Z1456,Z1456⟩,⟨(R u49 Z2545 49),(R Z6128 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,Z6861,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7107 u74 74),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4796 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1813,(R Z5607 u96 96),Z1813,Z1813⟩,⟨(R Z2804 u86 86),Z6340,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3811,(R (R Z7256 u98 98) u122 122),(R u65 Z239 65)⟩,⟨Z1148,(R (R Z5008 u96 96) u112 112),Z1148,Z1148⟩,⟨(R Z2001 u40 40),(R Z5824 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R Z6563 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z460,(R (R Z4128 u22 22) u86 86),Z7602,Z460⟩,⟨(R Z1335 u74 74),(R (R Z5325 u22 22) u86 86),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u110 Z2384 110),(R Z6026 u122 122),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R Z3225 u122 122),(R Z6754 u98 98),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4420,(R Z7817 u122 122),(R u79 Z658 79)⟩,⟨Z1497,(R (R Z5415 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2607 49),(R (R Z6166 u74 74) u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3397,Z6904,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R (R Z7134 u74 74) u98 98),(R u1 Z101 1)⟩,⟨(R Z915 u86 86),(R Z4890 u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5671,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u127 Z2846 127),(R Z6446 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z296 u86 86),Z3848,Z7340,(R Z296 u86 86)⟩,⟨(R u88 Z1218 88),Z5054,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2072 104),(R Z5882 u74 74),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3075,(R Z6599 u122 122),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4258 u22 22) u86 86),(R Z7650 u98 98),(R u15 Z519 15)⟩,⟨Z1371,(R (R Z5344 u22 22) u86 86),Z1371,Z1371⟩,⟨(R (R Z2477 u44 44) u46 46),Z6058,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3255 127),Z6806,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z4556,Z705,Z705⟩,⟨Z1536,(R Z5462 u96 96),Z1536,Z1536⟩,⟨Z2658,Z6199,Z2658,Z2658⟩,⟨Z3455,(R Z6972 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z152,Z3701,(R Z7178 u98 98),Z152⟩,⟨(R u84 Z999 84),(R (R Z4942 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1900,(R Z5729 u96 96),Z1900,Z1900⟩,⟨(R u88 Z2892 88),Z6486,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R Z7422 u122 122),(R u79 Z341 79)⟩,⟨Z1273,(R Z5091 u96 96),Z1273,Z1273⟩,⟨Z2204,(R Z5959 u74 74),Z2204,Z2204⟩,⟨Z3124,(R (R Z6672 u105 105) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z573,(R (R Z4284 u22 22) u86 86),(R Z7695 u98 98),Z573⟩,⟨Z1406,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1406,Z1406⟩,⟨(R u113 Z2528 113),Z6095,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6831,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4640,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1627 u24 24),Z5519,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6232 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,(R Z7015 u122 122),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7069 u74 74),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4767,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1770,(R Z5577 u112 112),Z1770,Z1770⟩,⟨Z2767,Z6288,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z207 1),Z3764,Z7235,(R u1 Z207 1)⟩,⟨(R Z1048 u22 22),Z4976,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 Z1958 110),(R Z5779 u112 112),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u113 Z2956 113),(R Z6536 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4057 u22 22) u86 86),Z7575,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1301,Z5171,Z1301,Z1301⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨Z3192,(R Z6731 u74 74),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z630 15),(R Z4356 u112 112),(R Z7766 u98 98),(R u15 Z630 15)⟩,⟨Z1470,(R (R Z5391 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R Z6134 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R Z6883 u122 122),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7115 u74 74),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4813,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1818,Z5624,Z1818,Z1818⟩,⟨(R u63 Z2811 63),Z6402,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z256,Z3821,Z7269,Z256⟩,⟨(R Z1154 u24 24),Z5019,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2007 104),(R Z5834 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),(R (R Z6568 u98 98) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z473,Z4144,(R Z7631 u122 122),Z473⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R (R Z5329 u22 22) u86 86) u96 96),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u110 Z2394 110),(R Z6031 u74 74),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u63 Z3237 63),Z6762,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,Z4440,Z671,Z671⟩,⟨Z1503,(R Z5420 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z6174,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3415,Z6909,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R (R Z7139 u74 74) u105 105),(R u65 Z116 65)⟩,⟨Z937,Z4907,Z937,Z937⟩,⟨Z1873,(R Z5708 u96 96),Z1873,Z1873⟩,⟨(R u127 Z2852 127),(R Z6453 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3860,Z7350,Z300⟩,⟨Z1236,(R (R Z5075 u22 22) u86 86),Z1236,Z1236⟩,⟨(R (R u104 Z2080 104) u112 112),Z5890,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R Z3092 u44 44),Z6619,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4264 u22 22) u86 86),(R Z7659 u122 122),(R u79 Z539 79)⟩,⟨Z1388,(R (R Z5350 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u49 Z2510 49),Z6066,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6816,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4581,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1549 u96 96),(R Z5477 u112 112),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R Z2670 u20 20),Z6204,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,Z6979,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,Z3716,Z7189,Z163⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4947 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1918,(R Z5740 u96 96),Z1918,Z1918⟩,⟨(R u104 Z2899 104),(R Z6492 u122 122),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z349,Z3885,Z7431,Z349⟩,⟨Z1285,Z5105,Z1285,Z1285⟩,⟨(R u108 Z2224 108),Z5964,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3136 63),Z6704,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4297 u22 22) u86 86) u112 112),Z7709,(R Z587 u44 44)⟩,⟨(R Z1415 u20 20),(R (R (R Z5370 u22 22) u86 86) u96 96),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2532 113),(R Z6102 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z6838 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4696 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1631 u24 24),Z5531,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,(R Z7037 u74 74),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34897 ok34897)
